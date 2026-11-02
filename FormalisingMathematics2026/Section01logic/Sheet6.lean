/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Kevin Buzzard
-/
-- Modified by Utku Okur, 2026
import Mathlib.Tactic -- imports all the Lean tactics
set_option linter.all false  -- comment out this line to see Mathlib's style warnings


/-!

# Logic in Lean, example sheet 6 : "or" (`∨`)

We learn about how to manipulate `P ∨ Q` in Lean.

## Tactics

You'll need to know about the tactics from the previous sheets,
and also the following tactics

* `left` and `right`
* `cases` (new functionality)

-/


-- Throughout this sheet, `P`, `Q`, `R` and `S` will denote propositions.
variable (P Q R S : Prop)

example : P → P ∨ Q := by
  intro hP
  left
  exact hP
/-======================================================================-/
example : Q → P ∨ Q := by
  sorry
  --Method-1
  example : Q → P ∨ Q := by
    intro hQ
    right
    exact hQ
/-======================================================================-/
-- Here are a few ways to break down a disjunction
example : P ∨ Q → (P → R) → (Q → R) → R := by
  intro hPoQ
  cases hPoQ with
  | inl h => sorry
  | inr h => sorry
  --Method-1
  example : P ∨ Q → (P → R) → (Q → R) → R := by
    intro hPoQ hPR hQR
    cases hPoQ with
    | inl hP =>
      have hR : R := hPR hP
      exact hR
    | inr hQ =>
      have hR : R := hQR hQ
      exact hR
/-======================================================================-/
example : P ∨ Q → (P → R) → (Q → R) → R := by
  intro hPoQ
  obtain h | h := hPoQ
  · sorry
  · sorry
    --Method-1
  example : P ∨ Q → (P → R) → (Q → R) → R := by
    intro hPoQ hPR hQR
    obtain hP | hQ := hPoQ
    · have hR : R := hPR hP
      exact hR
    · have hR : R := hQR hQ
      exact hR
/-======================================================================-/
example : P ∨ Q → (P → R) → (Q → R) → R := by
  rintro (h | h)
  · sorry
  · sorry
    --Method-1
  example : P ∨ Q → (P → R) → (Q → R) → R := by
    rintro (hP | hQ) hPR hQR
    · have hR : R := hPR hP
      exact hR
    · have hR : R := hQR hQ
      exact hR
/-======================================================================-/
-- symmetry of `or`
example : P ∨ Q → Q ∨ P := by
  sorry
  --Method-1
  example : P ∨ Q → Q ∨ P := by
    intro hPoQ
    cases hPoQ with
    | inl hP =>
      right
      exact hP
    | inr hQ =>
      left
      exact hQ
/-======================================================================-/
-- associativity of `or`
example : (P ∨ Q) ∨ R ↔ P ∨ Q ∨ R := by
  sorry
  --Method-1
example (P Q R : Prop) : (P ∨ Q) ∨ R ↔ P ∨ Q ∨ R := by
  constructor
  · rintro ((hP | hQ) | hR)
    · exact Or.inl hP
    · exact Or.inr (Or.inl hQ)
    · exact Or.inr (Or.inr hR)
  · rintro (hP | (hQ | hR))
    · exact Or.inl (Or.inl hP)
    · exact Or.inl (Or.inr hQ)
    · exact Or.inr hR
  --Method-2
  example : (P ∨ Q) ∨ R ↔ P ∨ Q ∨ R := by
    apply Iff.intro
    · intro hPoQR
      cases hPoQR with
      | inl hPQ =>
        cases hPQ with
        | inl hP =>
          left
          exact hP
        | inr hQ =>
          right
          left
          exact hQ
      | inr hR =>
        right
        right
        exact hR
    · intro hPQR
      cases hPQR with
      | inl hP =>
        left
        left
        exact hP
      | inr hQR =>
        cases hQR with
        | inl hQ =>
          left
          right
          exact hQ
        | inr hR =>
          right
          exact hR
/-======================================================================-/
example : (P → R) → (Q → S) → P ∨ Q → R ∨ S := by
  sorry
  --Method-1
  example : (P → R) → (Q → S) → P ∨ Q → R ∨ S := by
    intro hPR hQS hPoQ
    cases hPoQ with
    | inl hP =>
      have hR : R := hPR hP
      left
      exact hR
    | inr hQ =>
      have hS : S := hQS hQ
      right
      exact hS
/-======================================================================-/
example : (P → Q) → P ∨ R → Q ∨ R := by
  sorry
  --Method-1
  example : (P → Q) → P ∨ R → Q ∨ R := by
    intro hPQ hPoR
    cases hPoR with
    | inl hP =>
      have hQ : Q := hPQ hP
      left
      exact hQ
    | inr hR =>
      right
      exact hR
/-======================================================================-/
example : (P ↔ R) → (Q ↔ S) → (P ∨ Q ↔ R ∨ S) := by
  sorry
  --Method-1
  example : (P ↔ R) → (Q ↔ S) → (P ∨ Q ↔ R ∨ S) := by
    intro hPR hQS
    apply Iff.intro
    · intro hPoQ
      cases hPoQ with
      | inl hP =>
        have hR : R := (Iff.mp hPR) hP
        left
        exact hR
      | inr hQ =>
        have hS : S := (Iff.mp hQS) hQ
        right
        exact hS
    · intro hRoS
      cases hRoS with
      | inl hR =>
        have hP : P := (Iff.mpr hPR) hR
        left
        exact hP
      | inr hS =>
        have hQ : Q := (Iff.mpr hQS) hS
        right
        exact hQ
/-======================================================================-/
-- de Morgan's laws
example : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q := by
  sorry
  --Method-1
  example : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q := by
    apply Iff.intro --Iff.intro constructs an ↔
    · intro hNPoQ
      have hNP : ¬ P := by
        intro hP
        have hPoQ : P ∨ Q := Or.inl hP
        exact hNPoQ hPoQ
      have hNQ : ¬ Q := by
        intro hQ
        have hPoQ : P ∨ Q := Or.inr hQ
        exact hNPoQ hPoQ
      exact And.intro hNP hNQ
    · intro hNPNQ
      cases hNPNQ with
      | intro hNP hNQ =>
        intro hPoQ
        cases hPoQ with
        | inl hP =>
          exact hNP hP
        | inr hQ =>
          exact hNQ hQ
/-======================================================================-/
example : ¬(P ∧ Q) ↔ ¬P ∨ ¬Q := by
  sorry
  --Method-1
  example : ¬(P ∧ Q) ↔ ¬P ∨ ¬Q := by
    apply Iff.intro
    · intro hNPQ
      by_cases hP : P
      · have hNQ : ¬ Q := by
          intro hQ
          have hPQ : P ∧ Q := And.intro hP hQ
          exact hNPQ hPQ
        right
        exact hNQ
      · left
        exact hP
    · intro hNPNQ
      cases hNPNQ with
      | inl hNP =>
        intro hPQ
        have hP : P := hPQ.left
        exact hNP hP
      | inr hNQ =>
        intro hPQ
        have hQ : Q := hPQ.right
        exact hNQ hQ
