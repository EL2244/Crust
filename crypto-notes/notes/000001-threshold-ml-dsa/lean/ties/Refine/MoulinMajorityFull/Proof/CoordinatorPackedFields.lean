import Refine.MoulinMajorityFull.Proof.CheckFields
import Refine.MoulinMajorityFull.Proof.WireRounds
import Rust.MoulinMajorityFull.Funs.PackedCheck
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} (t : MoulinMajority.Task G) (n : ℕ) (kept : Bool)

theorem first_coins_is : packed.check.first_coins ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val [.list [(false, 8), (false, 8), (true, 16)]] ⦄ := by
  unfold packed.check.first_coins
  step*
  subst_vars
  simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, alloc.slice.Slice.into_vec, Array.make, alloc.vec.Vec.val]
theorem coin_is : packed.check.coin ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val [.list [(false, 8)]] ⦄ := by
  unfold packed.check.coin
  step*
  subst_vars
  simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, alloc.slice.Slice.into_vec, Array.make, alloc.vec.Vec.val]
theorem summed_is (count : Usize) (h : 8 * count.val ≤ Usize.max) :
    packed.check.summed count ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val [.sum t.partyList [(false, 8 * count.val)]] ⦄ := by
  unfold packed.check.summed
  step as ⟨i, hi⟩; step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩; step as ⟨c', hc⟩
  refine spec_bind (Check.into_one c') fun y hy => ?_
  rw [spec_ok, hy, hc]
  exact .cons ⟨rfl, fun _ => ⟨by simp, by simp [h7]⟩, h1, hi ▸ h4, h5⟩ .nil
theorem gate_is (z : t.slots ≠ 0) : packed.check.gate ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val
    [.echo "gate" t.partyList (Packed.holders t true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]] ⦄ := by
  unfold packed.check.gate
  step as ⟨p, hp⟩; step as ⟨q, hq⟩; step as ⟨v, hv⟩; step as ⟨v1, hv1⟩; step as ⟨y, hy⟩
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩; step as ⟨v2, hv2⟩; step as ⟨y1, hy1⟩
  refine spec_bind (field_with_other_entry_spec c _ (.inr (.inl ⟨c.name, ?_⟩))) fun c' hc => ?_
  · have : c.kind = 2#u32 := by apply UScalar.eq_of_val_eq; exact h1
    rw [routeOf, this]; rfl
  refine spec_bind (Check.into_one c') fun y2 hy2 => ?_
  rw [spec_ok, hy2, hc]
  refine .cons ⟨by rw [h6]; rfl, fun _ => ⟨by simp [h6, routeFrom], by simp [h7, routeTo]⟩, h1, by rw [h2]; rfl, ?_, ?_,
    by rw [h7]; exact targetParties_old z, fun _ => h8⟩ .nil
  · rw [h4, hy]; exact .cons hv (.cons hp (.cons hv1 (.cons hp (.cons hq .nil))))
  · rw [hy1]; exact .cons hv2 (.cons hp .nil)
end Refine.MoulinMajorityFull.Packed
