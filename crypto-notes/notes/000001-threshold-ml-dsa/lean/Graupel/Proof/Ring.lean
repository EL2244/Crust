import Graupel.Statement.Rings
/-! # Graupel: the rings are finite modulo a modulus, and coefficients modulo Q name the elements of RQ

`RingOk` is `ℤ[ζ]` for the primitive root `ζ = X ζ₇ ζ₁₁` of order 39,424, so it is free of rank φ(39424) = 15,360, and
the products `X^i ζ₇^(3^a) ζ₁₁^(2^b)` span it. Hence they are a basis, each element of `RQ` has exactly one vector of
coefficients modulo `Q`, and `RQ` is finite. `RingSk` is finite over ℤ since its generators are integral, so its quotients
by a nonzero modulus are finite too. -/
noncomputable section
namespace Graupel
open Classical Finset Polynomial Module
open RingOk (X zeta7 zeta11 basis)

theorem unitRoot_prim {m : ℕ} (h : m ≠ 0) : IsPrimitiveRoot (unitRoot m) m := Complex.isPrimitiveRoot_exp m h
section
variable {B : Type} [CommRing B]
theorem prim_mul {x y : B} {a b : ℕ} (hx : IsPrimitiveRoot x a) (hy : IsPrimitiveRoot y b) (h : a.Coprime b) :
    IsPrimitiveRoot (x * y) (a * b) := by
  have := (Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [← hx.eq_orderOf, ← hy.eq_orderOf])
  rw [← hx.eq_orderOf, ← hy.eq_orderOf] at this
  exact this ▸ IsPrimitiveRoot.orderOf _
theorem prim_three {x y z : B} (hx : IsPrimitiveRoot x 512) (hy : IsPrimitiveRoot y 7) (hz : IsPrimitiveRoot z 11) :
    IsPrimitiveRoot (x * y * z) 39424 := prim_mul (prim_mul hx hy (by norm_num)) hz (by norm_num)
theorem pow_mod_of_pow_eq_one {x : B} {m : ℕ} (h : x ^ m = 1) (e : ℕ) : x ^ e = x ^ (e % m) := by
  conv_lhs => rw [← Nat.div_add_mod e m, pow_add, pow_mul, h, one_pow, one_mul]
/-- Each of the three roots is a power of their product. -/
theorem three_pow {x y z : B} (hx : x ^ 512 = 1) (hy : y ^ 7 = 1) (hz : z ^ 11 = 1) :
    (x * y * z) ^ 10241 = x ∧ (x * y * z) ^ 11264 = y ∧ (x * y * z) ^ 17920 = z := by
  simp only [mul_pow]
  rw [pow_mod_of_pow_eq_one hx 10241, pow_mod_of_pow_eq_one hy 10241, pow_mod_of_pow_eq_one hz 10241,
    pow_mod_of_pow_eq_one hx 11264, pow_mod_of_pow_eq_one hy 11264, pow_mod_of_pow_eq_one hz 11264,
    pow_mod_of_pow_eq_one hx 17920, pow_mod_of_pow_eq_one hy 17920, pow_mod_of_pow_eq_one hz 17920]
  norm_num
end

namespace RingOk
theorem X_prim : IsPrimitiveRoot X 512 := IsPrimitiveRoot.coe_submonoidClass_iff.1 (unitRoot_prim (by norm_num))
theorem zeta7_prim : IsPrimitiveRoot zeta7 7 := IsPrimitiveRoot.coe_submonoidClass_iff.1 (unitRoot_prim (by norm_num))
theorem zeta11_prim : IsPrimitiveRoot zeta11 11 := IsPrimitiveRoot.coe_submonoidClass_iff.1 (unitRoot_prim (by norm_num))
/-- The generator X ζ₇ ζ₁₁, a primitive root of order 39,424. -/
def gen : RingOk := X * zeta7 * zeta11
theorem gen_prim : IsPrimitiveRoot (gen : ℂ) 39424 :=
  prim_three (unitRoot_prim (by norm_num)) (unitRoot_prim (by norm_num)) (unitRoot_prim (by norm_num))
theorem gen_pow : gen ^ 10241 = X ∧ gen ^ 11264 = zeta7 ∧ gen ^ 17920 = zeta11 :=
  three_pow X_prim.pow_eq_one zeta7_prim.pow_eq_one zeta11_prim.pow_eq_one
theorem adjoin_gen : Algebra.adjoin ℤ {(gen : ℂ)} = RingOk := by
  refine le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.2 gen.2)) (Algebra.adjoin_le ?_)
  have h : ∀ e : ℕ, ((gen ^ e : RingOk) : ℂ) ∈ Algebra.adjoin ℤ {(gen : ℂ)} := fun e =>
    Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) e
  rintro _ (rfl | rfl | rfl)
  · have := h 10241; rwa [gen_pow.1] at this
  · have := h 11264; rwa [gen_pow.2.1] at this
  · have := h 17920; rwa [gen_pow.2.2] at this
/-- The powers of the generator. -/
def power : PowerBasis ℤ RingOk :=
  (Algebra.adjoin.powerBasis' (gen_prim.isIntegral (by norm_num))).map (Subalgebra.equivOfEq _ _ adjoin_gen)
theorem power_gen : power.gen = gen := by
  rw [power, PowerBasis.map_gen, Algebra.adjoin.powerBasis'_gen]; rfl
theorem minpoly_gen : minpoly ℤ power.gen = cyclotomic 39424 ℤ := by
  rw [power_gen, cyclotomic_eq_minpoly gen_prim (by norm_num)]
  exact (minpoly.algHom_eq RingOk.val Subtype.val_injective gen).symm
theorem totient_eq : Nat.totient 39424 = 15360 := by
  rw [show 39424 = 2 ^ 9 * (7 * 11) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime_pow Nat.prime_two (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem power_dim : power.dim = 15360 := by
  rw [← power.natDegree_minpoly, minpoly_gen, natDegree_cyclotomic, totient_eq]

/-- The place of `X^i ζ₇^(3^a) ζ₁₁^(2^b)` in the basis. -/
def place : (Fin 6 × Fin 10) × Fin 256 ≃ Fin 15360 := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
theorem place_val (a : Fin 6) (b : Fin 10) (i : Fin 256) : (place ((a, b), i)).val = i + 256 * (b + 10 * a) := rfl
theorem basis_place (a : Fin 6) (b : Fin 10) (i : Fin 256) :
    basis (place ((a, b), i)) = X ^ i.val * zeta7 ^ 3 ^ a.val * zeta11 ^ 2 ^ b.val := by
  have := a.isLt; have := b.isLt; have := i.isLt
  rw [basis, place_val, show (i.val + 256 * (b.val + 10 * a.val)) % 256 = i by omega,
    show (i.val + 256 * (b.val + 10 * a.val)) / 2560 = a by omega,
    show (i.val + 256 * (b.val + 10 * a.val)) / 256 % 10 = b by omega]
theorem X_half : X ^ 256 = -1 := (X_prim.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
theorem X_mem (e : ℕ) : X ^ e ∈ Submodule.span ℤ (Set.range fun i : Fin 256 => X ^ i.val) := by
  have : X ^ e = ((-1 : ℤ) ^ (e / 256)) • X ^ (e % 256) := by
    conv_lhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul, X_half]
    simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e % 256, Nat.mod_lt _ (by norm_num)⟩, rfl⟩)
theorem zeta_mem {z : RingOk} {p g n : ℕ} (hz : IsPrimitiveRoot z p) (hp : 1 < p)
    (h : ∀ c ∈ range p, c ≠ 0 → ∃ k : Fin n, g ^ k.val % p = c) (e : ℕ) :
    z ^ e ∈ Submodule.span ℤ (Set.range fun k : Fin n => z ^ g ^ k.val) := by
  have key : ∀ c ∈ range p, c ≠ 0 → z ^ c ∈ Submodule.span ℤ (Set.range fun k : Fin n => z ^ g ^ k.val) := fun c hc h0 => by
    obtain ⟨k, rfl⟩ := h c hc h0
    rw [← pow_mod_of_pow_eq_one hz.pow_eq_one]
    exact Submodule.subset_span ⟨k, rfl⟩
  rw [pow_mod_of_pow_eq_one hz.pow_eq_one]
  by_cases h0 : e % p = 0
  · have hs := hz.geom_sum_eq_zero hp
    rw [← add_sum_erase _ _ (mem_range.2 (by omega : 0 < p))] at hs
    rw [h0, eq_neg_of_add_eq_zero_left hs]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun c hc => key c (mem_of_mem_erase hc) (ne_of_mem_erase hc))
  · exact key _ (mem_range.2 (Nat.mod_lt _ (by omega))) h0
theorem span_basis : ⊤ ≤ Submodule.span ℤ (Set.range basis) := by
  rw [← power.basis.span_eq, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  rw [power.basis_eq_pow, power_gen, gen, mul_pow, mul_pow]
  have := Submodule.mul_mem_mul (Submodule.mul_mem_mul (X_mem e) (zeta_mem (g := 3) (n := 6) zeta7_prim (by norm_num)
    (by decide) e)) (zeta_mem (g := 2) (n := 10) zeta11_prim (by norm_num) (by decide) e)
  rw [Submodule.span_mul_span, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨a, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨place ((a, b), i), basis_place a b i⟩
/-- The basis of `RingOk` over ℤ, as a Mathlib basis. -/
def bas : Basis (Fin 15360) ℤ RingOk :=
  basisOfTopLeSpanOfCardEqFinrank basis span_basis (by rw [Fintype.card_fin, power.finrank, power_dim])
theorem bas_apply (k : Fin 15360) : bas k = basis k := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) k
/-- Integer coefficients and elements correspond one to one. -/
def elementL : Coefficients ≃ₗ[ℤ] RingOk := bas.equivFun.symm
theorem elementL_apply (v : Coefficients) : elementL v = element v := by
  simp only [elementL, Basis.equivFun_symm_apply, bas_apply, element]
theorem element_bijective : Function.Bijective element := by
  rw [← funext elementL_apply]; exact elementL.bijective
theorem element_sub (v w : Coefficients) : element (v - w) = element v - element w := by
  simp only [← elementL_apply, map_sub]
theorem element_smul (c : ℤ) (v : Coefficients) : element (c • v) = c * element v := by
  simp only [← elementL_apply, map_smul]; exact zsmul_eq_mul _ _
theorem element_mem_span (m : ℕ) (v : Coefficients) : element v ∈ Ideal.span {(m : RingOk)} ↔ ∀ k, (m : ℤ) ∣ v k := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ k => ?_, fun h => ?_⟩
  · obtain ⟨u, rfl⟩ := element_bijective.2 y
    have : v = (m : ℤ) • u := element_bijective.1 (by rw [element_smul, hy]; simp)
    exact ⟨u k, by rw [this]; simp⟩
  · choose u hu using h
    exact ⟨element u, by rw [show v = (m : ℤ) • u from funext fun k => by simp [hu k], element_smul]; simp⟩
instance instFinite : Module.Finite ℤ RingOk := .of_basis bas
end RingOk

open RingOk in
theorem ringElement_eq_iff (v w : Coefficients) : ringElement v = ringElement w ↔ ∀ k, (v k : ZMod Q) = w k := by
  rw [ringElement, ringElement, Ideal.Quotient.eq, ← element_sub, element_mem_span]
  exact forall_congr' fun k => by rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]; rfl
theorem ringElement_surjective : Function.Surjective ringElement :=
  Ideal.Quotient.mk_surjective.comp RingOk.element_bijective.2
theorem ofCoefficients_cast (v : Coefficients) : RQ.ofCoefficients (fun k => v k) = ringElement v :=
  (ringElement_eq_iff _ _).2 fun _ => ZMod.coe_valMinAbs _
/-- Each element of `RQ` has exactly one vector of coefficients modulo `Q`. -/
theorem ofCoefficients_bijective : Function.Bijective RQ.ofCoefficients :=
  ⟨fun c c' h => funext fun k => by simpa using (ringElement_eq_iff _ _).1 h k, fun x => by
    obtain ⟨v, rfl⟩ := ringElement_surjective x; exact ⟨_, ofCoefficients_cast v⟩⟩
/-- The linear map and the map on coefficients agree. -/
theorem coefficientElement_eq (c : Common.Vec 60 ZQ) : coefficientElement c = RQ.ofCoefficients c := by
  obtain ⟨v, rfl⟩ : ∃ v : Common.Vec 60 ℤ, c = fun k => (v k : ZQ) :=
    ⟨fun k => (c k).valMinAbs, funext fun _ => (ZMod.coe_valMinAbs _).symm⟩
  simp only [coefficientElement, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  refine Eq.trans ?_ (ofCoefficients_cast v).symm
  simp only [ringElement, RingOk.element, map_sum, map_zsmul]
/-- Coefficients modulo `Q` and elements of `RQ` correspond one to one. -/
def coefficientEquiv : (Fin 15360 → ZMod Q) ≃ RQ := Equiv.ofBijective _ ofCoefficients_bijective
instance instFintypeRQ : Fintype RQ := Fintype.ofEquiv _ coefficientEquiv
instance (priority := low) instFintypeRingOkMod (M : ℕ) [NeZero M] : Fintype (RingOk.Mod M) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using NeZero.ne M))

instance instFiniteRingSk : Module.Finite ℤ RingSk := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _) (by
  rintro _ (rfl | rfl | rfl | rfl) <;> exact (unitRoot_prim (by norm_num)).isIntegral (by norm_num))
instance instFintypeRingSkMod (M : ℕ) [NeZero M] : Fintype (RingSk.Mod M) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using NeZero.ne M))
/-- `realQ` is `Q`, read in ℝ. -/
theorem realQ_eq : realQ = (Q : ℝ) := by
  norm_num [realQ, Q, primes, Fin.prod_univ_succ]
end Graupel
