/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Kevin Buzzard
-/
-- Modified by Utku Okur, 2026
import Mathlib.Tactic -- import all the tactics
set_option linter.all false  -- comment out this line to see Mathlib's style warnings

/-!

# Logic in Lean, example sheet 3 : "not" (`¬`)

We learn about how to manipulate `¬ P` in Lean.

# The definition of `¬ P`

In Lean, `¬ P` is *defined* to mean `P → False`. So `¬ P` and `P → false`
are *definitionally equal*. Check out the explanation of definitional
equality in the "equality" section of Part 1 of the course notes:
https://b-mehta.github.io/formalising-mathematics-notes/

## Tactics

You'll need to know about the tactics from the previous sheets,
and the following tactics may also be useful:

* `change`
* `by_contra`
* `by_cases`

-/

-- Throughout this sheet, `P`, `Q` and `R` will denote propositions.
variable (P Q R : Prop)
/-===================================================================================-/
example : ¬True → False := by
  sorry
  ---Method-1
  example : ¬True → False := by
    intro h
    have h1 : True := trivial
    exact h h1
/-===================================================================================-/
example : False → ¬True := by
  sorry
  --Method-1
example : False → ¬ True := by
  intro hFalse _
  exact hFalse
/-===================================================================================-//-===================================================================================-/
example : ¬False → True := by
  sorry
  --Method-1
example : ¬ False → True := by
  intro _
  trivial
/-===================================================================================-/
example : True → ¬False := by
  sorry
  --Method-1
example : True → ¬ False := by
  intro _
  intro hFalse
  exact hFalse
/-===================================================================================-/
example : False → ¬P := by
  sorry
  --Method-1
example : False → ¬P := by
  intro hFalse _
  exact hFalse
/-===================================================================================-/
example : P → ¬P → False := by
  sorry
  --Method-1
  example : P → ¬P → False := by
    intro hP hNP
    exact hNP hP
/-===================================================================================-/
example : P → ¬¬P := by
  sorry
  --Method-1
  example : P → ¬¬P := by
    intro hP hNP
    exact hNP hP
/-===================================================================================-/
example : (P → Q) → ¬Q → ¬P := by
  sorry
  --Method-1
  example : (P → Q) → ¬Q → ¬P := by
    intro hPQ hNQ hP
    have hQ : Q := hPQ hP
    exact hNQ hQ
    --Method-2
  example (P Q : Prop) : (P → Q) → ¬ Q → ¬ P := by
   intro hPQ hNQ
   change P → False --change does not prove anything; it only rewrites the goal into a clearer form
   intro hP
   exact hNQ (hPQ hP)
/-===================================================================================-/
example : ¬¬False → False := by
  sorry
  --Method-1
example : ¬¬False → False := by
  intro hNNF
  apply hNNF
  intro hF
  exact hF
/-===================================================================================-/
example : ¬¬P → P := by
  sorry
  --Method-1
example (P : Prop) : ¬¬P → P := by
  intro hNNP
  by_contra hNP --when proving a proposition directly is difficult,
                --but assuming its negation leads to a contradiction
  exact hNNP hNP
/-===================================================================================-/
example : (¬Q → ¬P) → P → Q := by
  sorry
  --Method-1
example : (¬Q → ¬P) → P → Q := by
  intro hNPQ hP
  by_contra hNQ
  have hNP : ¬P := hNPQ hNQ
  exact hNP hP
