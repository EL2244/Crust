import KeyMoves.Witness.Premises

/-! # The honest coordinator of a set-up, on one table

* `led_silent`: beside a silent line the run ends in a record at the three good places.
* `led_liar`: a false part brings disclosure and replay, which identify the giver.
* `led_again`: the second run, without this line, ends in a record.

These are single courses. They show that each branch of the claims on names in a set-up occurs. -/
namespace KeyMoves.Witness
open Finset Function Common

namespace Beside
abbrev D := design [1]
abbrev K := com 0 0 4
/-- An adversary that makes no act and sends nothing. -/
def silent : Cheats T₀ Unit :=
  { acts := fun _ _ => .ret (), late := fun _ _ => false, keys := fun _ _ => none, disputes := fun _ _ => none, coins := fun _ _ _ => none
    tags := fun _ _ _ => false, complaint := fun _ _ => none, halves := fun _ _ => none, parts := fun _ _ _ => none, entries := fun _ _ => none
    signs := fun _ _ => false, deals := fun _ _ => none, seals := fun _ _ => none, checks := fun _ _ => none, vector := fun _ _ => none, early := fun _ _ => none }
/-- The leaves of the first run among all four lines. -/
def leaf (i l : Role) : Leaf T₀ := let ct : Ct T₀ := ⟨l.index, if i = old 1 then .own 0 else .kept i.index K l.index 0⟩
  let h := halves D ct.secret (.setup K .whole K.all) (i.index, 0) i l ct; ⟨i, l, l.index, ct, h.1, h.2⟩
/-- Line 1 follows all steps, but it sends strings of its own in its parts. -/
def liar : Cheats T₀ Unit := let r := Talk.replay D (.setup K .whole K.all) ⟨[], [], [1, 2, 3, 4].map fun j => (old j, j, 0), leaf, fun _ => 0⟩ (.setup K .whole K.all) (old 1)
  { silent with
    keys := fun _ i => some ((1, 0), leaf i), disputes := fun _ _ => some [], tags := fun _ _ _ => true, halves := fun _ i => some fun l => (leaf i l).half
    parts := fun _ g x => some ⟨r.stream D x g x, ((D.forest K .whole K.all).part K.all g x).map fun _ => .own 9⟩, entries := fun _ _ => some fun _ => 0 }
/-- The code of the coordinator, after the good lines have entered. -/
def led {α : Type} (c : Led T₀ Unit α) : Option (α × Unit × State T₀ × (ℕ → F × F)) :=
  ((enterAll D K).ends (model.beside [1]) table).bind fun r => tabVal table (c ((), r.2))
end Beside
open Beside

/-- The premise holds, line 1 counts as silent, and the good places admit one name. No good line is late in this course. -/
theorem led_silent : (∃ r ∈ led (pure ()), Ready D r.2.2.1 K .whole {2, 3, 4} K.all) ∧ ∃ r ∈ led (lead D (picks D) silent K .whole {2, 3, 4} K.all),
    r.1.1 = [(old 1, false)] ∧ ∃ z ∈ r.1.2, z.1 = {2, 3, 4} ∧ Recorded r.2.2.1 K .whole {2, 3, 4} z := by decide +kernel
/-- The three good places disclose, line 1 is identified, and no record stands. This is one kind of lie. -/
theorem led_liar : ∃ r ∈ led (lead D (picks D) liar K .whole {2, 3, 4} K.all),
    r.1.1 = [(old 1, true)] ∧ r.1.2 = none ∧ r.2.2.1.past.opened.length = 3 := by decide +kernel
/-- After two runs a record stands. This does not show that two runs always serve. -/
theorem led_again : ∃ r ∈ led (leadOn D (picks D) liar K .whole {2, 3, 4} 2 K.all), ∃ z ∈ r.1, z.1 = {2, 3, 4} ∧ Recorded r.2.2.1 K .whole {2, 3, 4} z := by
  decide +kernel

end KeyMoves.Witness
