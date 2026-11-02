/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Kevin Buzzard
-/
-- Modified by Utku Okur, 2026
import Mathlib.Tactic -- imports all the Lean tactics
set_option linter.all false  -- comment out this line to see Mathlib's style warnings

/-!

# Logic in Lean, example sheet 2 : `True` and `False`

We learn about the `True` and `False` propositions.

## Tactics you will need

To solve the levels on this sheet you will need to know all previous
tactics, plus the following two new ones. Check out their explanations
in the course book. Or just try them out and hover over them to see
if you can understand what's going on.

* `trivial`
* `exfalso`

-/


-- Throughout this sheet, `P`, `Q` and `R` will denote propositions.
variable (P Q R : Prop)

example : True := by
  trivial

example : True → True := by
  intro h
  trivial

example : False → True := by
  intro h
  cases h

example : False → False := by
  intro h
  exact h

example : (True → False) → False := by
  intro h1
  apply h1
  trivial

example : False → P := by
  intro h
  exfalso
  exact h
/-======================================================================================-/
example : True → False → True → False → True → False := by
  sorry
  --Method-1
example (P Q : Prop) : True → False → True → False → True → False := by
  intro h1 h2 h3 h4 h5
  exact h2
  --Method-2
example (P Q : Prop) : True → False → True → False → True → False := by
  intro h1 h2 h3 h4 h5
  exfalso --Change the current goal into False
  exact h2
  --Method-3
example (P Q : Prop) : True → False → True → False → True → False := by
  intro h1 h2 h3 h4 h5
  exfalso
  apply h2
  --Method-4
example : True → False → True → False → True → False := by
  intro _ hFalse _ _ _
  exact hFalse
/-======================================================================================-/
example : P → (P → False) → False := by
  sorry
  --Method-1
example (P : Prop) : P → (P → False) → False := by
  intro hP hPF
  exact hPF hP
  --Method-2
example (P : Prop) : P → (P → False) → False := by
  intro hP hPF
  exfalso
  exact hPF hP
/-======================================================================================-/
example : (P → False) → P → Q := by
  sorry
  --Method-1
example (P Q : Prop) : (P → False) → P → Q := by
  intro hPF hP
  exfalso
  exact hPF hP
  --Method-2
example (P Q : Prop) : (P → False) → P → Q := by
  intro hPF hP
  exfalso
  apply hPF
  exact hP
/-======================================================================================-/
example : (True → False) → P := by
  intro h1
  have h3 : False := by
    apply h1
    trivial
  exfalso
  exact h3
