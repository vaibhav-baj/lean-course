/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Kevin Buzzard
-/
-- Modified by Utku Okur, 2026
import Mathlib.Tactic -- imports all the Lean tactics
set_option linter.all false  -- comment out this line to see Mathlib's style warnings

/-!

# Logic in Lean, example sheet 5 : "iff" (`↔`)

We learn about how to manipulate `P ↔ Q` in Lean.

## Tactics

You'll need to know about the tactics from the previous sheets,
and also the following two new tactics:

* `rfl`
* `rw`

-/

/-========================================================================================= -/
variable (P Q R S : Prop)

example : P ↔ P := by
  sorry
  --Method-1
  example : P ↔ P := by
    apply Iff.intro
    · intro hP
      exact hP
    · intro hP
      exact hP
/-========================================================================================= -/
example : (P ↔ Q) → (Q ↔ P) := by
  sorry
  --Method-1
  example (P Q : Prop) : (P ↔ Q) → (Q ↔ P) := by
    intro hPQ
    constructor
    intro hQ
    rw [← hPQ] at hQ
    exact hQ
    intro hP
    rw [hPQ] at hP
    exact hP
/-========================================================================================= -/
example (P Q : Prop) : (P ↔ Q) ↔ (Q ↔ P) := by
  constructor
  · intro hPQ
    rw [hPQ]
  · intro hQP
    rw [hQP]
/-========================================================================================= -/
example : (P ↔ Q) → (Q ↔ R) → (P ↔ R) := by
  sorry
  --Method-1
  example : (P ↔ Q) → (Q ↔ R) → (P ↔ R) := by
    intro hPQ hQR
    apply Iff.intro   --Iff.intro builds a proof of a goal whose type is an equivalence, ↔
    · intro hP
      have hQ : Q := (Iff.mp hPQ) hP
      have hR : R := (Iff.mp hQR) hQ
      exact hR
    · intro hR
      have hQ : Q := (Iff.mpr hQR) hR --uses the equivalence Q ↔ R to rewrite the type of hR
      have hP : P := (Iff.mpr hPQ) hQ --uses the equivalence P ↔ Q to rewrite the type of hQ
      exact hP
  -- The pattern `rw` then `assumption` is common enough that it can be abbreviated to `rwa`
  --Method-2
 example (P Q R : Prop) : (P ↔ Q) → (Q ↔ R) → (P ↔ R) := by
  intro hPQ hQR
  constructor
  · intro hP
    rw [hPQ] at hP --uses the equivalence P ↔ Q to rewrite the type of hP
    rw [hQR] at hP
    assumption
  · intro hR
    rw [← hQR] at hR --uses the equivalence Q ↔ R to rewrite the type of hR
    rw [← hPQ] at hR
    assumption
/-========================================================================================= -/
example : P ∧ Q ↔ Q ∧ P := by
  sorry
  --Method-1
  example : P ∧ Q ↔ Q ∧ P := by
    apply Iff.intro
    · intro hPQ
      have hP : P := hPQ.left
      have hQ : Q := hPQ.right
      exact And.intro hQ hP
    · intro hQP
      have hQ : Q := hQP.left
      have hP : P := hQP.right
      exact And.intro hP hQ
/-========================================================================================= -/
example : (P ∧ Q) ∧ R ↔ P ∧ Q ∧ R := by
  sorry
  --Method-1
  example : (P ∧ Q) ∧ R ↔ P ∧ Q ∧ R := by
    apply Iff.intro
    · intro hPQR
      have hPQ : P ∧ Q := hPQR.left --Destructure an existing hypothesis according to its constructor
      have hR : R := hPQR.right
      have hP : P := hPQ.left
      have hQ : Q := hPQ.right
      exact And.intro hP (And.intro hQ hR)
    · intro hPQR
      have hP : P := hPQR.left
      have hQR : Q ∧ R := hPQR.right
      have hQ : Q := hQR.left
      have hR : R := hQR.right
      exact And.intro (And.intro hP hQ) hR


/-========================================================================================= -/
example : P ↔ P ∧ True := by
  sorry
  --Method-1
  example : P ↔ P ∧ True := by
    apply Iff.intro
    · intro hP
      exact And.intro hP True.intro
    · intro hPT
      have hP : P := hPT.left
      exact hP
/-========================================================================================= -/
example : False ↔ P ∧ False := by
  sorry
  --Method-1
  example : False ↔ P ∧ False := by
    apply Iff.intro
    · intro hF
      exact And.intro (by contradiction) hF
    · intro hPF
      have hF : False := hPF.right
      exact hF
/-========================================================================================= -/
example : (P ↔ Q) → (R ↔ S) → (P ∧ R ↔ Q ∧ S) := by
  sorry
  --Method-1
  example : (P ↔ Q) → (R ↔ S) → (P ∧ R ↔ Q ∧ S) := by
    intro hPQ hRS
    apply Iff.intro
    · intro hPR
      have hP : P := hPR.left
      have hR : R := hPR.right
      have hQ : Q := (Iff.mp hPQ) hP
      have hS : S := (Iff.mp hRS) hR
      exact And.intro hQ hS
    · intro hQS
      have hQ : Q := hQS.left
      have hS : S := hQS.right
      have hP : P := (Iff.mpr hPQ) hQ
      have hR : R := (Iff.mpr hRS) hS
      exact And.intro hP hR
/-========================================================================================= -/
example : ¬(P ↔ ¬P) := by
  sorry
  --Method-1
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro hPnp
  have hNP : ¬ P := by
    intro hP
    exact (Iff.mp hPnp hP) hP   --Iff.mp hPnp : P → ¬ P
  have hP : P := Iff.mpr hPnp hNP --Iff.mpr hPnp : ¬ P → P
  exact hNP hP
