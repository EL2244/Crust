import Refine.Nilas.Proof.Vector.Words
import Refine.Mldsa.Proof.Ntt
/-! # The image A x₁ + x₂ -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry

theorem flat_vq (v : List Words) (n : ℕ) : Fips204.flat (Refine.Mldsa.vq v n) = modQ n v := by
  funext i
  simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, modQ, nat, Fin.getElem_fin, Vector.getElem_ofFn,
    Fin.coe_divNat, Fin.coe_modNat]

theorem clear_words (p : Words) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) p ⦃ _ => True ⦄ :=
  zeroize_array _ (fun x => by simp [zeroize.Zeroize.Blanket.zeroize]) p

@[step] theorem image_spec (m : mldsa.ring.Matrix) (A : Mat) (x₁ : IntsL) (x₂ : IntsK) (hm : IsMat m A)
    (h₁ : Small q 5 x₁.val) (h₂ : Small q 6 x₂.val) :
    vector.image m x₁ x₂ ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = image A (intVec 5 x₁.val, intVec 6 x₂.val) ⦄ := by
  obtain ⟨B, hB, hA⟩ := hm
  rw [Refine.Flurry.small_iff] at h₁ h₂
  unfold vector.image vector.image_loop0 vector.image_loop1
  rw [K_val, L_val]
  refine spec_bind (fill_loop _ (fun i w => Within q 1 [w] ∧ modQ 1 [w] = modq (intVec 1 [x₁.val[i]!])) _ _ _
    (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' s _ hi e _ _
    have hi' : i.val < 5 := by simpa using hi
    simp only [vector.image_loop0.body, e, bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step with lifted_spec p (ep ▸ h₁ _ hi') as ⟨w, w1, w2⟩
    step as ⟨t, et⟩
    exact ⟨w, w1, by rw [w2, ep], by rw [et]⟩
  · intro it it' s e
    simp [vector.image_loop0.body, e]
  have ev : modQ 5 v.val = modq (intVec 5 x₁.val) := polyOf_ext fun k => by
    rw [polyOf_modQ, polyOf_modq, polyOf_intVec]; exact (hv.1 k (by simp) k.isLt).2
  step as ⟨s, es⟩
  have es' : s.val = v.val := by rw [es]; simp
  step as ⟨s1, back, es1, eb⟩
  have l1 : s1.val.length = 6 := by rw [es1]; simp
  step with Refine.Mldsa.times_spec m B s s1 hB
    ⟨by rw [es']; simp, fun i hi => by rw [es']; exact within_one.1 (hv.1 i (by simp) hi).1⟩ (by rw [l1]) as ⟨s2, r1, r2, r3⟩
  have eo : (back s2).val = s2.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [r3.1, l1]; rfl)
  have ea : modQ 6 s2.val = A.app (modq (intVec 5 x₁.val)) := by
    rw [← flat_vq, r2, Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, flat_vq, es', ev]
    funext c
    refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j c.modNat) (funext fun k => ?_)
    rw [hA]
    simp only [Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
  refine spec_bind (fill_loop _ (fun i w => Within q 1 [w] ∧
    modQ 1 [w] = modQ 1 [s2.val[i]!] + modq (intVec 1 [x₂.val[i]!])) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e _ h2
    have hi' : i.val < 6 := by simpa using hi
    simp only [vector.image_loop1.body, e, bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step with lifted_spec p (ep ▸ h₂ _ hi') as ⟨w, w1, w2⟩
    step as ⟨a, back', ea', eb'⟩
    have ea'' : a = s2.val[i.val]! := by rw [ea', ← eo, ← h2 _ (.inr le_rfl), getElem!_pos]
    step with add_assign_spec a w (ea'' ▸ within_one.2 (r1.2 _ hi')) w1 as ⟨z, z1, z2⟩
    refine spec_bind (clear_words w) fun _ _ => (spec_ok _).2 ?_
    exact ⟨z, z1, by rw [z2, w2, ea'', ep], by rw [eb']⟩
  · intro it it' x e
    simp [vector.image_loop1.body, e]
  refine spec_bind (zeroize_array _ clear_words v) fun _ _ => (spec_ok _).2 ?_
  refine ⟨within_iff.2 fun j hj => (hr.1 j (by simp) (by simpa using hj)).1, polyOf_ext fun k => ?_⟩
  rw [image, ← ea, polyOf_add, polyOf_modQ, polyOf_modQ, polyOf_modq, polyOf_intVec]
  exact (hr.1 k (by simp) k.isLt).2

end Refine.Nilas
