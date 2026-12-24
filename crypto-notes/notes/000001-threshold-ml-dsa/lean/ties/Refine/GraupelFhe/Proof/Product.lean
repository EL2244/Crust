import Refine.GraupelFhe.Proof.Centred
/-! # The model's external product, on elements of RingOk -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {ρ : Roots}

theorem primitive_of_neg {p : ℕ} [Fact p.Prime] (h11 : 11 < p) {ψ : ZMod p} (h : ψ ^ 256 = -1) : IsPrimitiveRoot ψ 512 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : orderOf ψ = 2 ^ (8 + 1) := orderOf_eq_prime_pow (fun c => by
    have h2 := two_unit h11
    rw [show 2 ^ 8 = 256 from rfl, h] at c
    rw [show (2 : ZMod p) = 0 by linear_combination -c, mul_zero] at h2
    exact zero_ne_one h2) (by rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, h]; ring)
  exact (show 2 ^ (8 + 1) = 512 from rfl) ▸ e ▸ IsPrimitiveRoot.orderOf ψ
/-- Each slot of an own order is a ring homomorphism on RingOk. -/
theorem Roots.At.hom {i L} (h : ρ.At i L) (s : ℕ) : ∃ ev : RingOk →+* ZMod (prime i), ∀ y, ev y = ρ.value i (digit y) s := by
  have : Fact (prime i).Prime := ⟨h.whole.prime⟩
  obtain ⟨ev, -, e⟩ := exists_ev (root_odd (primitive_of_neg h.whole.large h.whole.psi) (s % 256))
    ((h.whole.roots (7, ρ.z i) (by simp)).pow_of_coprime (3 ^ (s / 2560)) (Nat.Coprime.pow_left _ (by norm_num)))
    ((h.whole.roots (11, ρ.u i) (by simp)).pow_of_coprime (2 ^ (s / 256 % 10)) (Nat.Coprime.pow_left _ (by norm_num)))
  exact ⟨ev, e⟩

theorem digit_fin (y : RingOk) (k : Fin 15360) : digit y k = RingOk.bas.repr y k := dif_pos k.isLt
theorem dvd_min (M : ℕ) [NeZero M] (a b : ℤ) (h : (M : ℤ) ∣ a - b) : (M : ℤ) ∣ (a : ZMod M).valMinAbs - b := by
  rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
theorem dvd_of_mk (M : ℕ) (v w : Coefficients) (e : Ideal.Quotient.mk (Ideal.span {(M : RingOk)}) (RingOk.element v) =
    Ideal.Quotient.mk _ (RingOk.element w)) (k : Fin 15360) : (M : ℤ) ∣ v k - w k := by
  revert e
  rw [Ideal.Quotient.eq, ← RingOk.element_sub, RingOk.element_mem_span]
  exact fun e => e k
theorem dvd_of_element (v : Coefficients) (y : RingOk) (e : LockRing.element v = Ideal.Quotient.mk _ y) (k : Fin 15360) :
    (lockModulus : ℤ) ∣ v k - digit y k := by
  rw [digit_fin]
  exact dvd_of_mk lockModulus v (fun k => RingOk.bas.repr y k) (by rw [element_repr]; exact e) k
theorem centred_mk (y : RingOk) (k : Fin 15360) :
    (lockModulus : ℤ) ∣ LockRing.centred (Ideal.Quotient.mk _ y) k - digit y k := by
  unfold LockRing.centred
  exact dvd_min _ _ _ (dvd_of_element _ y
    (Function.invFun_eq ⟨fun k => RingOk.bas.repr y k, by rw [LockRing.element, element_repr]⟩) k)
theorem element_centred (y : LockRing) : LockRing.element (LockRing.centred y) = y := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LockRing.element, Ideal.Quotient.eq]
  conv => enter [2, 2]; rw [← element_repr y]
  rw [← RingOk.element_sub, RingOk.element_mem_span]
  exact fun k => by rw [Pi.sub_apply, ← digit_fin]; exact centred_mk y k
theorem special_dvd : (lockSpecial : ℤ) ∣ lockModulus := by decide +kernel
theorem q_dvd : (Q : ℤ) ∣ lockModulus := by decide +kernel
/-- The quotient by the special product, rounded, of the coefficients c. -/
def quotient (c : ℕ → ℤ) (k : ℕ) : ZQ := ((c k - (c k : ZMod lockSpecial).valMinAbs : ℤ) : ZQ) * (lockSpecial : ZQ)⁻¹
theorem divide_mk (y : RingOk) : divideSpecial (Ideal.Quotient.mk _ y) = fun k : Fin (60 * 256) => quotient (digit y) k := by
  funext k
  have h := centred_mk y k
  have e1 : (LockRing.centred (Ideal.Quotient.mk _ y) k : ZMod lockSpecial) = digit y k :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (special_dvd.trans h)).symm
  have e2 : (LockRing.centred (Ideal.Quotient.mk _ y) k : ZQ) = digit y k :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (q_dvd.trans h)).symm
  simp only [divideSpecial, lowSpecial, quotient, Int.cast_sub]
  exact congrArg (· * _) (by rw [← e1, ← e2])

/-- Digit g of a ciphertext: the two digits of c0, and then those of c1. -/
def digitElement (ct : Graupel.Ciphertext) (g : ℕ) : RingOk :=
  RingOk.element (gswDigit (coefficients (if g / 2 = 0 then ct.1 else ct.2)) (g % 2))
/-- Half h of lock row r. -/
def rowElement (T : Table) (r h : ℕ) : RingOk :=
  RingOk.element (LockRing.centred ((if h = 0 then T.bodiesOk else T.halvesOk).2.2.2 (Fin.ofNat 20 r)))
/-- One half of the product with lock secret k. -/
def halfProduct (T : Table) (ct : Graupel.Ciphertext) (k h : ℕ) : RQ :=
  coefficients.symm fun j => quotient (digit (∑ g ∈ range 4, digitElement ct g * rowElement T (4 * k + g) h)) j
theorem gather_eq (T : Table) (ct : Graupel.Ciphertext) (k : Fin 5) (h : ℕ) :
    gswGather (if h = 0 then T.bodiesOk else T.halvesOk).2.2.2 k (coefficients ct.1, coefficients ct.2) =
      Ideal.Quotient.mk _ (∑ g ∈ range 4, digitElement ct g * rowElement T (4 * k.val + g) h) := by
  rw [gswGather, map_sum, ← Fin.sum_univ_eq_sum_range fun g =>
    Ideal.Quotient.mk (Ideal.span {(lockModulus : RingOk)}) (digitElement ct g * rowElement T (4 * k.val + g) h)]
  refine sum_congr rfl fun g _ => ?_
  have e : Fin.ofNat 20 (4 * k.val + g.val) = ⟨4 * k.val + g.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [map_mul, rowElement, ← LockRing.element.eq_1, element_centred, e, digitElement, apply_ite coefficients,
    ← LockRing.element.eq_1]
theorem times_eq (T : Table) (ct : Graupel.Ciphertext) (k : Fin 5) :
    T.timesLockSecret k ct = (halfProduct T ct k 0, halfProduct T ct k 1) := by
  have h0 := gather_eq T ct k 0
  have h1 := gather_eq T ct k 1
  rw [if_pos rfl] at h0
  rw [if_neg one_ne_zero] at h1
  simp only [Table.timesLockSecret, gswProduct, h0, h1, divide_mk, halfProduct]

theorem special_eq : ∏ j ∈ range 2, from' 6 j = lockSpecial := by decide +kernel
theorem digit_eq : ∀ g < 2, ∏ j ∈ range 3, from' (3 * g) j = (digitPrimes g).prod := by decide +kernel
theorem digit_dvd : ∀ g < 2, ∀ i < 3, prime (3 * g + i) ∣ (digitPrimes g).prod := by decide +kernel
theorem special_unit : Nat.Coprime lockSpecial Q := by decide +kernel
theorem down_quotient {i : ℕ} (hi : i < 6) (c : ℕ → ℤ) (k : ℕ) : (((quotient c k).val : ℕ) : ZMod (prime i)) =
    (lockSpecial : ZMod (prime i))⁻¹ * ((c k : ZMod (prime i)) - ((c k : ZMod lockSpecial).valMinAbs : ℤ)) := by
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  have e : (lockSpecial : ZMod (prime i)) * down i hi (lockSpecial : ZQ)⁻¹ = 1 := by
    rw [← map_natCast (down i hi), ← map_mul, ZMod.coe_mul_inv_eq_one _ special_unit, map_one]
  rw [down_val hi, quotient, map_mul, map_intCast, eq_inv_of_mul_eq_one_right e, Int.cast_sub, mul_comm]

end Refine.GraupelFhe
