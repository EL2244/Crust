import Refine.MoulinMajorityFull.Proof.CheckFields
import Refine.MoulinMajorityFull.Proof.PackedCheckLaws
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

theorem first_coins_thin : packed.check.first_coins ⦃ fs => FieldsThin fs ⦄ := by
  unfold packed.check.first_coins
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  step as ⟨v2, hv2⟩
  step as ⟨ys, hys⟩
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨c', hc⟩
  refine spec_bind (Check.into_one c') fun y hy => ?_
  rw [spec_ok]
  intro f hf
  rw [hy] at hf
  obtain rfl := List.mem_singleton.1 hf
  subst hys hc
  refine ⟨?_, ?_, ?_⟩
  · rw [h4]; simp only [alloc.slice.Slice.into_vec, Array.to_slice]; change ([v, v1, v2] : List wire.Vector).length ≤ 5; simp
  · rw [h5]; simp only [alloc.slice.Slice.into_vec, Array.to_slice]; change ([v, v1, v2] : List wire.Vector).length ≤ 4; simp
  · show c.to ≠ _; rw [h7]; simp only [routeTo]; intro h; cases h
theorem coin_thin : packed.check.coin ⦃ fs => FieldsThin fs ⦄ := by
  unfold packed.check.coin
  step as ⟨v, hv⟩
  step as ⟨ys, hys⟩
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨c', hc⟩
  refine spec_bind (Check.into_one c') fun y hy => ?_
  rw [spec_ok]
  intro f hf
  rw [hy] at hf
  obtain rfl := List.mem_singleton.1 hf
  subst hys hc
  refine ⟨?_, ?_, ?_⟩
  · rw [h4]; simp only [alloc.slice.Slice.into_vec, Array.to_slice]; change ([v] : List wire.Vector).length ≤ 5; simp
  · rw [h5]; simp only [alloc.slice.Slice.into_vec, Array.to_slice]; change ([v] : List wire.Vector).length ≤ 4; simp
  · show c.to ≠ _; rw [h7]; simp only [routeTo]; intro h; cases h

theorem summed_thin (k : Usize) (hk : k.val ≤ 2 ^ 26) : packed.check.summed k ⦃ fs => FieldsThin fs ⦄ := by
  unfold packed.check.summed
  step as ⟨i, hi⟩
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨c', hc⟩
  refine spec_bind (Check.into_one c') fun y hy => ?_
  rw [spec_ok]
  intro f hf
  rw [hy] at hf
  obtain rfl := List.mem_singleton.1 hf
  subst hc
  refine ⟨?_, ?_, ?_⟩
  · have := h4.length_eq; show c.entry.val.length ≤ 5; rw [this]; simp
  · have := h4.length_eq; show c.other_entry.val.length ≤ 4; rw [h5, this]; simp
  · show c.to ≠ _; rw [h7]; intro h; cases h
theorem gate_thin : packed.check.gate ⦃ fs => FieldsThin fs ⦄ := by
  unfold packed.check.gate
  step as ⟨p, hp⟩
  step as ⟨q, hq⟩
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  step as ⟨ys, hys⟩
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩
  step as ⟨v2, hv2⟩
  step as ⟨ys1, hys1⟩
  refine spec_bind (field_with_other_entry_spec c _ (.inr (.inl ⟨c.name, ?_⟩))) fun c' hc => ?_
  · have : c.kind = 2#u32 := by apply UScalar.eq_of_val_eq; exact h1
    rw [routeOf, this]; rfl
  refine spec_bind (Check.into_one c') fun y2 hy2 => ?_
  rw [spec_ok]
  intro f hf
  rw [hy2] at hf
  obtain rfl := List.mem_singleton.1 hf
  subst hys hys1
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · show c.entry.val.length ≤ 5; rw [h4]; simp only [alloc.slice.Slice.into_vec, Array.to_slice]
    change ([v, p, v1, p, q] : List wire.Vector).length ≤ 5; simp
  · simp only [alloc.slice.Slice.into_vec, Array.to_slice]; change ([v2, p] : List wire.Vector).length ≤ 4; simp
  · show c.to ≠ _; rw [h7]; intro h; cases h
end Refine.MoulinMajorityFull.Packed
