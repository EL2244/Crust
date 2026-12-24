import Refine.MoulinHelped.Proof.Wire.Cuts
open MoulinHelped
/-! # The own listed values read back -/
noncomputable section
namespace Refine.Helped
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {H : Here G}

theorem back_of_quiet (h : H.lists = false) : H.ReadsBack X := fun _ _ _ _ _ c => by simp [h] at c
/-- The own symbol of a spread vector never travels. -/
theorem back_of_spread (h : H.spread = true) (hk : H.l.task.slots = 0) : H.ReadsBack X := fun x common _ _ _ _ => by
  simp only [Here.landingAt, h, if_true]
  exact handed_own (l' := H.linkAt X x common) hk false
/-- An entry that is cut to its form reads back. -/
theorem back_of_cut (ok : RoundOk H.l) (h : H.spread = false) {f : MoulinHelped.Field G} (hf : f ∈ H.l.fields) (hl : isListed f) (hn : f ≠ .nonces)
    (hs : H.l.party ∈ f.senders H.l.task)
    (hc : H.l.last.entry H.l.party = MoulinMajority.cut (Form.span (f.entry H.l.task H.l.party)) (H.l.last.entry H.l.party)) : H.ReadsBack X := fun x common _ hx e _ => by
  simp only [Here.landingAt, h, Bool.false_eq_true, if_false]
  rw [list_eq ok hx (l' := H.linkAt X x common) rfl _ _ _ hf hl hs, show x.bytes H.l.party = _ from e _ (listed_eq ok hx hf hl hs), hc,
    ← Byte.unpack_pack]
  cases f <;> first | rfl | cases hl | exact absurd rfl hn
/-- A party that lists nothing has the entry 0. -/
theorem back_of_silent (ok : RoundOk H.l) (h : H.spread = false) (hs : ∀ f ∈ H.l.fields, isListed f → H.l.party ∉ f.senders H.l.task)
    (hc : H.l.last.entry H.l.party = 0) : H.ReadsBack X := fun x common _ hx _ _ => by
  simp only [Here.landingAt, h, Bool.false_eq_true, if_false]
  rw [list_zero ok hx _ _ _ hs, hc]
end Refine.Helped
