import Graupel.Proof.NoiseRingEmb
import Graupel.Proof.NoiseRuleSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Function Polynomial Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)
open Graupel (prim_mul)

theorem kept_emb (t : Spot) : Kept (emb t) ↔ t.1 = 0 ∨ t.1 = 1 := by
  rw [Kept, emb5]
  exact or_congr ⟨fun h => root_inj (n := 4) (b := 0) (by simpa using h), fun h => by simp [h]⟩
    ⟨fun h => root_inj (n := 4) (b := 1) (by simpa using h), fun h => by simp [h]⟩
theorem card_held : Card := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_, fun σ => ?_⟩
  · rw [← Fintype.card_of_bijective emb_bijective]; simp
  · rw [card_eq_sum_ones, sum_emb]
    simp only [kept_emb]
    simp [Fin.sum_univ_four]
  · rw [points_eq, card_image_of_injective _ point_injective]; simp
  · obtain ⟨i, -, rfl⟩ := mem_image.1 (points_eq ▸ hz)
    rw [card_eq_sum_ones]
    exact (above_point (fun _ => 1) i).trans (by simp)
  · obtain ⟨t, rfl⟩ := emb_bijective.2 σ
    rw [card_eq_sum_ones, sum_row]; simp

theorem gen_prim_R : IsPrimitiveRoot gen 197120 := IsPrimitiveRoot.coe_submonoidClass_iff.1 gen_prim
theorem exists_auto {y x z u : RingSk} (hy : IsPrimitiveRoot y 5) (hx : IsPrimitiveRoot x 512) (hz : IsPrimitiveRoot z 7)
    (hu : IsPrimitiveRoot u 11) : ∃ h : Auto, h RingSk.zeta5 = y ∧ h (RingSk.ofOk RingOk.X) = x ∧ h (RingSk.ofOk zeta7) = z ∧ h (RingSk.ofOk zeta11) = u := by
  obtain ⟨φ, all⟩ := exists_hom hy hx hz hu
  obtain ⟨i, -, hi⟩ := (prim_map φ (by norm_num) gen_prim_R).eq_pow_of_pow_eq_one gen_prim_R.pow_eq_one
  have onto : Surjective φ := fun y => by
    obtain ⟨f, rfl⟩ := power.exists_eq_aeval' y
    exact ⟨aeval (gen ^ i) f, (aeval_algHom_apply φ.toIntAlgHom _ f).symm.trans
      (congrArg (aeval · f) ((map_pow φ ..).trans (hi.trans power_gen.symm)))⟩
  exact ⟨.ofBijective φ ⟨OrzechProperty.injective_of_surjective_endomorphism φ.toIntAlgHom.toLinearMap onto, onto⟩, all⟩
theorem tp_inverse : five tp = -9 * RingSk.zeta5 ^ 4 + 16 * (RingSk.zeta5 ^ 4) ^ 2 + -9 * (RingSk.zeta5 ^ 4) ^ 4 + 16 * (RingSk.zeta5 ^ 4) ^ 3 := by
  simp only [five_eq, ← pow_mul, pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one (4 * _)]
  simp [tp]; ring
theorem autos_held : Autos := fun m odd => by
  obtain ⟨h, e5, eX, e7, e11⟩ := exists_auto (zeta5_prim.pow_of_coprime (2 ^ m.2.1) (Nat.Coprime.pow_left _ (by norm_num)))
    (upX_prim.pow_of_coprime m.1 (coprimeX odd)) (up7_prim.pow_of_coprime (3 ^ m.2.2.1) (Nat.Coprime.pow_left _ (by norm_num)))
    (up11_prim.pow_of_coprime (2 ^ m.2.2.2) (Nat.Coprime.pow_left _ (by norm_num)))
  have all (v : Parts) : h (RingSk.element v) = RingSk.image m v := by
    have := map_value (h : RingSk →+* RingSk) RingSk.zeta5 (RingSk.ofOk RingOk.X) (RingSk.ofOk zeta7) (RingSk.ofOk zeta11) v
    simp only [RingHom.coe_coe, e5, eX, e7, e11] at this
    exact this
  have named : ∃ σ : Auto, ∀ v, σ (RingSk.element v) = RingSk.image m v := ⟨h, all⟩
  have same : auto m = h := RingEquiv.ext fun y => by
    obtain ⟨v, rfl⟩ := elt_surjective y
    rw [auto, dif_pos named, named.choose_spec, all]
  rw [same]
  refine ⟨all, eX, e5, e7, e11, fun ⟨k, hk⟩ => ?_⟩
  have two : 2 ^ m.2.1 % 5 = 1 ∨ 2 ^ m.2.1 % 5 = 4 := by
    rw [hk, ← two_mul, pow_mul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; generalize (2 ^ 2) ^ k = n at ih ⊢; omega
  rw [pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one] at e5
  have value : h Rows.tp = -9 * h RingSk.zeta5 + 16 * h RingSk.zeta5 ^ 2 + -9 * h RingSk.zeta5 ^ 4 + 16 * h RingSk.zeta5 ^ 3 := by
    simp [Rows.tp, five_eq, tp, map_ofNat]
  rcases two with e | e
  · rw [value, e5, e, pow_one, Rows.tp, five_eq]; simp [tp]
  · rw [value, e5, e, Rows.tp, tp_inverse]
theorem abelian_held : Abelian := by
  refine ⟨fun h k => ?_, fun σ => ?_⟩
  · have power (h : Auto) := gen_prim_R.eq_pow_of_pow_eq_one (ξ := h gen) (by rw [← map_pow, gen_prim_R.pow_eq_one, map_one])
    obtain ⟨i, -, hi⟩ := power h
    obtain ⟨j, -, hj⟩ := power k
    refine (RingEquiv.coe_ringHom_inj_iff _ _).2 (hom_ext_gen ?_)
    change h (k gen) = k (h gen)
    rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, mul_comm]
  · obtain ⟨t, rfl⟩ := emb_bijective.2 σ
    obtain ⟨h, e5, eX, e7, e11⟩ := exists_auto (zeta5_prim.pow_of_coprime _ (coprime5 t.1))
      (upX_prim.pow_of_coprime _ (coprimeX (odd_two_mul_add_one t.2.2.val))) (up7_prim.pow_of_coprime _ (coprime7 t.2.1.1))
      (up11_prim.pow_of_coprime _ (coprime11 t.2.1.2))
    have read (y : RingSk) : after RingSk.val.toRingHom h y = (h y : ℂ) := rfl
    refine ⟨h, hom_ext ?_ ?_ ?_ ?_⟩
    · rw [read, emb5, e5]; rfl
    · rw [read, embX, eX, SubmonoidClass.coe_pow, coe_up]; rfl
    · rw [read, emb7, e7, SubmonoidClass.coe_pow, coe_up]; rfl
    · rw [read, emb11, e11, SubmonoidClass.coe_pow, coe_up]; rfl
end Graupel.Proof.Noise
