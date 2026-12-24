import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.Landed
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
variable {G : Setup} (t : MoulinMajority.Task G) (n : ℕ) (kept : Bool)

theorem into_one {α : Type} (a : α) : Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [a] : Array α 1#usize)) ⦃ y =>
    (alloc.slice.Slice.into_vec y).val = [a] ⦄ := by simp [Aeneas.Std.lift]; rfl
theorem coins_spec (first : Bool) : check.coins first ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val
    [.list (if first then [(false, 8), (true, 16)] else [(false, 8)])] ⦄ := by
  unfold check.coins
  step as ⟨v, hv⟩
  refine spec_bind (into_one v) fun y hy => ?_
  refine spec_bind (Pₘ := fun e => VecsAre e (if first then [(false, 8), (true, 16)] else [(false, 8)])) ?_ fun e he => ?_
  · cases first
    · simp only [Bool.false_eq_true, if_false, spec_ok, VecsAre, hy]; exact .cons hv .nil
    · simp only [if_true]
      step as ⟨w, hw⟩
      refine spec_mono (alloc.vec.Vec.push_spec _ w (by rw [hy]; scalar_tac)) fun e he => ?_
      rw [VecsAre, he, hy]; exact .cons hv (.cons hw .nil)
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩; step as ⟨c', hc⟩
  refine spec_bind (into_one c') fun y hy => ?_
  rw [spec_ok, hy, hc]
  exact .cons ⟨rfl, fun _ => ⟨by simp, by simp [h7, routeTo]⟩, h1, h4 ▸ he, h5.trans h4.symm⟩ .nil
theorem summed_spec (k : Usize) (hk : k.val ≤ 2 ^ 26) :
    check.summed k ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val [.sum t.dealers [(false, 8 * k.val)]] ⦄ := by
  unfold check.summed
  step as ⟨i, hi⟩; step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  refine spec_bind (into_one c) fun y hy => ?_
  rw [spec_ok, hy]
  exact .cons ⟨by rw [h6]; rfl, fun _ => ⟨by simp [h6], by simp [h7]⟩, h1, hi ▸ h4, h5⟩ .nil
theorem gate_spec (hk : t.slots = 0) : check.gate ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val
    [.echo "gate" t.partyList t.partyList [(false, 8), (true, 16)] [(false, 24), (false, 8)]] ⦄ := by
  unfold check.gate
  step as ⟨p, hp⟩; step as ⟨q, hq⟩; step as ⟨v, hv⟩; step as ⟨y, hy⟩
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩; step as ⟨y1, hy1⟩
  refine spec_bind (field_with_other_entry_spec c _ (.inr (.inl ⟨c.name, ?_⟩))) fun c' hc => ?_
  · have : c.kind = 2#u32 := by apply UScalar.eq_of_val_eq; exact h1
    rw [routeOf, this]; rfl
  refine spec_bind (into_one c') fun y2 hy2 => ?_
  rw [spec_ok, hy2, hc]
  refine .cons ⟨by rw [h6]; rfl, fun _ => ⟨by simp [h6, routeFrom], by simp [h7, routeTo]⟩, h1, by rw [h2]; rfl, ?_, ?_,
    by rw [h7, targetParties_zero hk]; rfl, fun _ => h8⟩ .nil
  · rw [h4, hy]; exact .cons hp (.cons hq (.cons hv (.cons hp .nil)))
  · rw [hy1]; exact .cons hp (.cons hq .nil)
variable {t n kept}
theorem summed_of {d : link.received.Received} {m : ℕ} {common private' : Bytes} {r : Broadcast G}
    (h : LandedIs d t n kept [.sum t.dealers [(false, m)]] common private') (hc : CommonFits t [.sum t.dealers [(false, m)]] common)
    (e : r.sum = MoulinMajority.unpack [(false, m)] common) : Summed d m r := by
  refine spec_mono (landed_values_p_spec h hc 0#usize (by simp) (m := m) rfl) fun v hv => ?_
  have : bytesOf (·.common t) [Field.sum t.dealers [(false, m)]] (0#usize).val common = common := by
    have : formsSize [([(false, m)], 0)] = common.length := hc
    show (common.drop 0).take (formsSize [([(false, m)], 0)]) = common
    rw [this]; simp
  rw [e, ← this]; exact holdsP_tab.1 hv
end Refine.MoulinMajorityFull.Check
