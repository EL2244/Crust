import Graupel.Proof.BindBasis
import Graupel.Statement.Circuit.PrimeFactor
noncomputable section
namespace Graupel.Proof.Rows
open Classical Finset Function Polynomial
open Graupel.RingOk (X zeta7 zeta11)
open Graupel (prim_mul)

theorem up_injective : Injective RingSk.ofOk := Subalgebra.inclusion_injective _
theorem zeta5_prim : IsPrimitiveRoot RingSk.zeta5 5 := IsPrimitiveRoot.coe_submonoidClass_iff.1 (unitRoot_prim (by norm_num))
theorem gen2_pow : RingOk.gen ^ 39424 = 1 := (IsPrimitiveRoot.coe_submonoidClass_iff.1 RingOk.gen_prim).pow_eq_one
def gen : RingSk := RingSk.ofOk RingOk.gen * RingSk.zeta5
theorem coe_up (y : RingOk) : ((RingSk.ofOk y : RingSk) : ℂ) = y :=
  Subalgebra.coe_inclusion (show RingOk ≤ RingSk from Algebra.adjoin_mono (Set.subset_insert ..)) y
theorem gen_prim : IsPrimitiveRoot (gen : ℂ) 197120 := by
  rw [gen, MulMemClass.coe_mul, coe_up, show 197120 = 39424 * 5 by norm_num]
  exact prim_mul RingOk.gen_prim (IsPrimitiveRoot.coe_submonoidClass_iff.2 zeta5_prim) (by norm_num)
theorem two_pow {B : Type} [CommRing B] {x y : B} (hx : x ^ 39424 = 1) (hy : y ^ 5 = 1) :
    (x * y) ^ 39425 = x ∧ (x * y) ^ 157696 = y := by
  simp only [mul_pow]
  rw [pow_mod_of_pow_eq_one hx 39425, pow_mod_of_pow_eq_one hy 39425, pow_mod_of_pow_eq_one hx 157696, pow_mod_of_pow_eq_one hy 157696]
  norm_num
theorem gen_pow : gen ^ 39425 = RingSk.ofOk RingOk.gen ∧ gen ^ 157696 = RingSk.zeta5 :=
  two_pow (by rw [← map_pow, gen2_pow, map_one]) zeta5_prim.pow_eq_one
theorem adjoin_gen : Algebra.adjoin ℤ {(gen : ℂ)} = RingSk := by
  refine le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.2 gen.2)) (Algebra.adjoin_le ?_)
  have h : ∀ e : ℕ, ((gen ^ e : RingSk) : ℂ) ∈ Algebra.adjoin ℤ {(gen : ℂ)} := fun e =>
    Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) e
  have k (e : ℕ) : ((RingOk.gen ^ e : RingOk) : ℂ) ∈ Algebra.adjoin ℤ {(gen : ℂ)} := by
    have := h (39425 * e); rwa [pow_mul, gen_pow.1, ← map_pow, coe_up] at this
  rintro _ (rfl | rfl | rfl | rfl)
  · have := h 157696; rwa [gen_pow.2] at this
  · have := k 10241; rwa [RingOk.gen_pow.1] at this
  · have := k 11264; rwa [RingOk.gen_pow.2.1] at this
  · have := k 17920; rwa [RingOk.gen_pow.2.2] at this
def power : PowerBasis ℤ RingSk :=
  (Algebra.adjoin.powerBasis' (gen_prim.isIntegral (by norm_num))).map (Subalgebra.equivOfEq _ _ adjoin_gen)
theorem power_gen : power.gen = gen := by
  rw [power, PowerBasis.map_gen, Algebra.adjoin.powerBasis'_gen]; rfl
theorem minpoly_gen : minpoly ℤ power.gen = cyclotomic 197120 ℤ := by
  rw [power_gen, cyclotomic_eq_minpoly gen_prim (by norm_num)]
  exact (minpoly.algHom_eq RingSk.val Subtype.val_injective gen).symm
theorem rank_eq : Module.finrank ℤ RingSk = 61440 := by
  rw [power.finrank, ← power.natDegree_minpoly, minpoly_gen, natDegree_cyclotomic, show 197120 = 39424 * 5 by norm_num,
    Nat.totient_mul (by norm_num), RingOk.totient_eq, Nat.totient_prime (by norm_num)]
theorem exists_hom {B : Type} [CommRing B] [IsDomain B] [NeZero ((39424 : ℕ) : B)] [NeZero ((197120 : ℕ) : B)] {y x z u : B}
    (hy : IsPrimitiveRoot y 5) (hx : IsPrimitiveRoot x 512) (hz : IsPrimitiveRoot z 7) (hu : IsPrimitiveRoot u 11) :
    ∃ φ : RingSk →+* B, φ RingSk.zeta5 = y ∧ φ (RingSk.ofOk RingOk.X) = x ∧ φ (RingSk.ofOk zeta7) = z ∧ φ (RingSk.ofOk zeta11) = u := by
  have root : aeval (x * z * u * y) (minpoly ℤ power.gen) = 0 := by
    rw [minpoly_gen, aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact prim_mul (prim_three hx hz hu) hy (by norm_num)
  let φ := (power.lift _ root).toRingHom
  have g : φ gen = x * z * u * y := power_gen ▸ power.lift_gen _ root
  have two := two_pow (prim_three hx hz hu).pow_eq_one hy.pow_eq_one
  have three := three_pow hx.pow_eq_one hz.pow_eq_one hu.pow_eq_one
  have k (e : ℕ) : φ (RingSk.ofOk (RingOk.gen ^ e)) = (x * z * u) ^ e := by rw [map_pow, ← gen_pow.1, map_pow, map_pow, g, two.1]
  exact ⟨φ, by rw [← gen_pow.2, map_pow, g, two.2], by rw [← RingOk.gen_pow.1, k, three.1],
    by rw [← RingOk.gen_pow.2.1, k, three.2.1], by rw [← RingOk.gen_pow.2.2, k, three.2.2]⟩
theorem map_value {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (y x z u : B) (v : Parts) :
    φ (partsValue y x z u v) = partsValue (φ y) (φ x) (φ z) (φ u) v := by
  simp only [partsValue, map_sum, map_zsmul, map_mul, map_pow]

theorem five_eq (t : Zeta5) : five t = t 0 * RingSk.zeta5 + t 1 * RingSk.zeta5 ^ 2 + t 2 * RingSk.zeta5 ^ 4 + t 3 * RingSk.zeta5 ^ 3 := by
  rw [five, Fin.sum_univ_four, pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one (2 ^ (3 : Fin 4).val)]
  simp
theorem phi5 : 1 + RingSk.zeta5 + RingSk.zeta5 ^ 2 + RingSk.zeta5 ^ 3 + RingSk.zeta5 ^ 4 = 0 := by
  simpa [sum_range_succ] using zeta5_prim.geom_sum_eq_zero (by norm_num)
theorem times5_eq (x y : Zeta5) : let o := x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 3 * y 1
    zeta5Mul x y = ![x 1 * y 2 + x 2 * y 1 + x 3 * y 3 - o, x 0 * y 0 + x 2 * y 3 + x 3 * y 2 - o,
      x 0 * y 3 + x 1 * y 1 + x 3 * y 0 - o, x 0 * y 1 + x 1 * y 0 + x 2 * y 2 - o] := by
  funext i; fin_cases i <;> simp [zeta5Mul, Fin.sum_univ_four]
theorem five_times5 (x y : Zeta5) : five (zeta5Mul x y) = five x * five y := by
  simp only [five_eq, times5_eq, Matrix.cons_val]
  push_cast
  linear_combination (-((x 1 * y 2 + x 2 * y 1 + x 3 * y 3 : RingSk) * RingSk.zeta5 + (x 2 * y 3 + x 3 * y 2) * RingSk.zeta5 ^ 2 + x 2 * y 2 * RingSk.zeta5 ^ 3 +
    (x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 3 * y 1))) * zeta5_prim.pow_eq_one -
    (x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 3 * y 1 : RingSk) * phi5
theorem five_neg_one : five (-1) = 1 := by
  rw [five_eq]; simp only [Pi.neg_apply, Pi.one_apply]; push_cast; linear_combination -phi5
theorem elt_parts (v : Parts) : RingSk.element v = ∑ a, RingSk.zeta5 ^ 2 ^ a.val * RingSk.ofOk (RingOk.element (v a)) := by
  simp only [RingSk.element, partsValue, RingOk.element, RingOk.basis, map_sum, map_zsmul, map_mul, map_pow, mul_sum, mul_smul_comm]
theorem elt_blocks (v : Parts) : RingSk.element v = ∑ k, five (v · k) * RingSk.ofOk (RingOk.basis k) := by
  simp only [RingSk.element, partsValue, five, RingOk.basis, map_mul, map_pow, sum_mul, smul_mul_assoc]
  exact sum_comm
theorem elt_times (t : Zeta5) (v : Parts) : RingSk.element (partsMul t v) = five t * RingSk.element v := by
  simp only [elt_blocks, mul_sum, ← mul_assoc, ← five_times5]; rfl
theorem elt_outer (t : Zeta5) (y : Coefficients) : RingSk.element (fun a => t a • y) = five t * RingSk.ofOk (RingOk.element y) := by
  rw [elt_parts, five, sum_mul]
  exact sum_congr rfl fun _ _ => by rw [RingOk.element_smul, map_mul, map_intCast, zsmul_eq_mul]; ring

theorem elt_add (v v' : Parts) : RingSk.element (v + v') = RingSk.element v + RingSk.element v' := by
  simp only [elt_parts, Pi.add_apply, Bind.elt_add, map_add, mul_add, sum_add_distrib]
theorem elt_smul (c : ℤ) (v : Parts) : RingSk.element (c • v) = c * RingSk.element v := by
  rw [elt_parts, elt_parts, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply, RingOk.element_smul, map_mul, map_intCast]; ring
def eltL : Parts →ₗ[ℤ] RingSk := IsLinearMap.mk' RingSk.element ⟨elt_add, fun c v => by rw [elt_smul, zsmul_eq_mul]⟩
theorem eltL_apply (v : Parts) : eltL v = RingSk.element v := IsLinearMap.mk'_apply _ v
theorem elt_sub (v v' : Parts) : RingSk.element (v - v') = RingSk.element v - RingSk.element v' := by simp only [← eltL_apply, map_sub]
theorem elt_zero : RingSk.element 0 = 0 := by rw [← eltL_apply, map_zero]
theorem elt_surjective : Surjective RingSk.element := by
  have z (e : ℕ) : ∃ t, five t = RingSk.zeta5 ^ e := by
    induction e with
    | zero => exact ⟨-1, five_neg_one⟩
    | succ e ih => obtain ⟨t, h⟩ := ih; exact ⟨zeta5Mul t ![1, 0, 0, 0], by rw [five_times5, h, pow_succ, five_eq]; simp⟩
  refine (LinearMap.range_eq_top (f := eltL)).1 (top_le_iff.1 ?_)
  rw [← power.basis.span_eq, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  obtain ⟨t, ht⟩ := z e
  obtain ⟨y, hy⟩ := RingOk.element_bijective.2 (RingOk.gen ^ e.val)
  exact ⟨fun a => t a • y, by rw [power.basis_eq_pow, power_gen, gen, mul_pow, ← map_pow, ← hy, ← ht, mul_comm]; exact elt_outer ..⟩
theorem elt_bijective : Bijective RingSk.element := by
  have e : Parts ≃ₗ[ℤ] RingSk := .ofFinrankEq _ _ (by rw [rank_eq, Module.finrank_pi_fintype]; simp)
  exact ⟨OrzechProperty.injective_of_surjective_of_injective e.toLinearMap eltL e.injective elt_surjective, elt_surjective⟩
theorem cut_zero_iff (Q : ℕ) (y : RingSk) : RingSk.reduce Q y = 0 ↔ (Q : RingSk) ∣ y := Ideal.Quotient.eq_zero_iff_dvd ..
theorem dvd_elt (Q : ℕ) (v : Parts) : (Q : RingSk) ∣ RingSk.element v ↔ ∀ a k, (Q : ℤ) ∣ v a k := by
  refine ⟨fun ⟨y, hy⟩ a k => ?_, fun h => ?_⟩
  · obtain ⟨u, rfl⟩ := elt_surjective y
    have : v = (Q : ℤ) • u := elt_bijective.1 (by rw [elt_smul, hy]; simp)
    exact ⟨u a k, by rw [this]; simp⟩
  · choose u hu using h
    exact ⟨RingSk.element u, by rw [show v = (Q : ℤ) • u from funext fun a => funext fun k => by simp [hu a k], elt_smul]; simp⟩
theorem cut_elt_iff (Q : ℕ) (v v' : Parts) : RingSk.reduce Q (RingSk.element v) = RingSk.reduce Q (RingSk.element v') ↔ ∀ a k, v a k ≡ v' a k [ZMOD Q] := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, cut_zero_iff, ← elt_sub, dvd_elt]
  exact forall₂_congr fun a k => Int.modEq_iff_dvd.symm
end Graupel.Proof.Rows
