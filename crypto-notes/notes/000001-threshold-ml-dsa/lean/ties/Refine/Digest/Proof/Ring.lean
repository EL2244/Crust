import Refine.Digest.Proof.Layers

/-! # The transform computes values at the roots -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

theorem root_eq (i : Fin 256) : root i = Transform.root ψ i := by
  rw [root, Fips204.bitRev8_eq i i.isLt]; rfl

@[step] theorem ntt_spec (a : Words256) (ha : Reduced a) : ring.ntt a ⦃ r => IsTransform r (poly a) ⦄ :=
  spec_mono (ntt_layers a ha) fun _ h => ⟨h.1, fun i => by
    rw [poly_apply, h.2, Transform.blockEval_all, root_eq]; rfl⟩

@[step] theorem intt_spec (a : Words256) (f : RP) (ha : IsTransform a f) :
    ring.intt a ⦃ r => Reduced r ∧ poly r = f ⦄ := by
  unfold ring.intt
  apply spec_bind (intt_layers a ha.1)
  rintro b ⟨b0, b1⟩
  refine spec_mono (scale_values b b0) fun r ⟨r0, r1⟩ => ⟨r0, ?_⟩
  refine Transform.eq_of_values ψ_pow (half := 34600801726465) (by decide +kernel) fun i => ?_
  have inv : ((68931284689441 : ℕ) : ZMod P) * 256 = 1 := by decide +kernel
  have hb := b1 i
  rw [Transform.blockEval_all, ← poly_apply, ha.2, root_eq] at hb
  simp only [poly_apply, r1 _ (Fin.is_lt _), mul_assoc, ← mul_sum, hb]
  rw [← mul_assoc, inv, one_mul]

@[step] theorem transform_spec (a : Words256) (ha : Reduced a) :
    ring.transform a ⦃ r => IsTransform r (poly a) ⦄ := ntt_spec a ha

@[step] theorem add_product_spec (s a b : Words256) (f g h : RP) (hs : IsTransform s f) (ha : IsTransform a g)
    (hb : IsTransform b h) : ring.add_product s a b ⦃ r => IsTransform r (f + g * h) ⦄ := by
  refine spec_mono (add_product_values s a b hs.1 ha.1 hb.1) fun r ⟨r0, r1⟩ => ⟨r0, fun i => ?_⟩
  have hx : root i ^ 256 = -1 := root_eq i ▸ Transform.root_pow ψ_pow i
  rw [poly_apply, r1 i i.isLt, ← poly_apply, ← poly_apply, ← poly_apply, hs.2, ha.2, hb.2, ← Transform.eval_mul hx]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => (add_mul _ _ _).symm

theorem IsTransform.sub {r s a : Words256} {f g : RP} (hs : IsTransform s f) (ha : IsTransform a g)
    (hr : Reduced r) (h : poly r = poly s - poly a) : IsTransform r (f - g) := by
  refine ⟨hr, fun i => ?_⟩
  simp [h, hs.2 i, ha.2 i, sub_mul, sum_sub_distrib]

theorem reduced_zero : Reduced (Array.repeat 256#usize 0#u64) := by
  intro x hx
  simp only [Array.repeat_val, List.mem_replicate] at hx
  simp [hx.2, P_val]

theorem poly_zero : poly (Array.repeat 256#usize 0#u64) = 0 := by
  ext u
  have := u.isLt
  simp only [poly, Poly.of_apply, Array.repeat_val]
  rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact this), List.getElem_replicate]
  simp

theorem isTransform_zero : IsTransform (Array.repeat 256#usize 0#u64) 0 :=
  ⟨reduced_zero, fun i => by simp [poly_zero]⟩

end Refine.Digest
