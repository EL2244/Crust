import Nunatak.Statement.Protocol
import Aggregate.Outer.Proof.Fields.Irreducible
/-!
# The field of the one-time tags on η

The crate computes in GF(2)[x]/(x^256 + x^10 + x^5 + x^2 + 1), where bit i of a number of 256 bits is the coefficient of
x^i. This file builds that field and the polynomial tag of the model on it: 24 blocks, each the 32 bytes of 64 values of η.
-/
noncomputable section
namespace Refine.Nunatak
open Polynomial _root_.Nunatak.Protocol Aggregate.Circuit

/-- x^256 + x^10 + x^5 + x^2 + 1. -/
def modulus : (ZMod 2)[X] := X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1
theorem modulus_monic : modulus.Monic := by unfold modulus; monicity!
theorem modulus_natDegree : modulus.natDegree = 256 := by unfold modulus; compute_degree!
theorem ev_modulus {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    ev x (2 ^ 256 + 1061) = x ^ 256 + x ^ 10 + x ^ 5 + x ^ 2 + 1 := by
  have : (2 ^ 256 + 1061 : ℕ) = 2 ^ 256 ^^^ 2 ^ 10 ^^^ 2 ^ 5 ^^^ 2 ^ 2 ^^^ 1 := by decide +kernel
  rw [this]; simp only [ev_xor, ev_two_pow, ev_one]
namespace Rabin
/-- The square over GF(2) of the low k bits of n: a zero after each bit. -/
def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => 4 * spread k (n / 2) + n % 2
/-- The bits from 256 on, times x^10 + x^5 + x^2 + 1, added to the low bits. -/
def fold (n : ℕ) : ℕ := clmul 11 (n / 2 ^ 256) 1061 (n % 2 ^ 256)
/-- k squarings in the field. -/
def squares : ℕ → ℕ → Option ℕ
  | 0, a => some a
  | k + 1, a => if a < 2 ^ 256 then squares k (fold (fold (spread 256 a))) else none
variable {R : Type*} [CommRing R] [CharP R 2] (x : R)
theorem ev_spread : ∀ k n, n < 2 ^ k → ev x (spread k n) = ev x n ^ 2
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    simp [spread]
  | k + 1, n, h => by
    have ih := ev_spread k (n / 2) (by rw [pow_succ] at h; omega)
    rw [spread]
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [e, add_zero, show 4 * spread k (n / 2) = 2 * (2 * spread k (n / 2)) by ring, ev_two_mul, ev_two_mul, ih]
      conv_rhs => rw [show n = 2 * (n / 2) by omega, ev_two_mul]
      ring
    · rw [e, show 4 * spread k (n / 2) = 2 * (2 * spread k (n / 2)) by ring, ev_two_mul_add_one, ev_two_mul, ih]
      conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, ev_two_mul_add_one, CharTwo.add_sq]
      ring
theorem ev_split (k n : ℕ) : ev x n = ev x (n % 2 ^ k) + ev x (n / 2 ^ k) * x ^ k := by
  have : n = n % 2 ^ k ^^^ (n / 2 ^ k) <<< k := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
    by_cases h : i < k
    · simp [h, Nat.not_le.2 h]
    · simp [h, Nat.not_lt.1 h]
  conv_lhs => rw [this, ev_xor, ev_shiftLeft, mul_comm]
variable (hx : ev x 1061 = x ^ 256)
include hx
theorem ev_fold (n : ℕ) : ev x (fold n) = ev x n := by
  rw [fold, ev_clmul x _ _ _ _ (by norm_num), hx, ← ev_split]
theorem ev_squares : ∀ k a r, squares k a = some r → ev x r = ev x a ^ 2 ^ k
  | 0, a, r, h => by cases h; simp
  | k + 1, a, r, h => by
    rw [squares] at h
    split_ifs at h with ha
    rw [ev_squares k _ r h, ev_fold x hx, ev_fold x hx, ev_spread x _ _ ha, ← pow_mul, pow_succ']
end Rabin
/-- The test of Rabin: x^(2^256) = x, and x^(2^128) - x has an inverse. -/
theorem modulus_irreducible : Irreducible modulus := by
  refine irreducible_of_rabin _ 256 2 [128] (ZMod.card 2) modulus_natDegree (by norm_num) (by decide +kernel) ?_
  intro L _ _ α hα
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  have hf : ev α (2 ^ 256 + 1061) = 0 := by
    refine (ev_modulus α).trans ?_
    unfold modulus at hα
    rwa [map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow, aeval_X, map_one] at hα
  have hx : ev α 1061 = α ^ 256 := by
    rw [show (2 ^ 256 + 1061 : ℕ) = 2 ^ 256 ^^^ 1061 by decide +kernel, ev_xor, ev_two_pow] at hf
    exact (CharTwo.add_eq_zero.1 hf).symm
  have half := Rabin.ev_squares α hx 128 2 15436663609851049224864496286451380189256295864868809571642708990398143895651 (by decide +kernel)
  have back := Rabin.ev_squares α hx 128 15436663609851049224864496286451380189256295864868809571642708990398143895651 2 (by decide +kernel)
  rw [ev_two] at half back
  refine ⟨by rw [show 256 = 128 + 128 from rfl, pow_add, pow_mul, ← half, ← back], fun m hm h => ?_⟩
  obtain rfl : m = 128 := by simpa using hm
  have inv := ev_mulm α _ 256 hf (15436663609851049224864496286451380189256295864868809571642708990398143895651 ^^^ 2)
    29768706438871434101518067085406475415216880333802163819005322367630306899209 (by decide +kernel)
  rw [show mulm _ _ _ _ = 1 by decide +kernel, ev_xor, half, ev_two, h, CharTwo.add_self_eq_zero, zero_mul, ev_one] at inv
  exact one_ne_zero inv
instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩
/-- The field with 2^256 elements. -/
abbrev GF := AdjoinRoot modulus
instance : Finite GF :=
  haveI : Module.Finite (ZMod 2) GF := (AdjoinRoot.powerBasis modulus_monic.ne_zero).finite
  Module.finite_of_finite (ZMod 2)
instance : Fintype GF := Fintype.ofFinite GF
theorem card_GF : Fintype.card GF = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card, card_adjoinRoot _ modulus_monic.ne_zero, modulus_natDegree, Nat.card_zmod]
instance : CharP GF 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) GF).injective 2

/-- The element whose coefficients are the low 256 bits of n. -/
def gfOf (n : ℕ) : GF := ∑ i ∈ Finset.range 256, if n.testBit i then AdjoinRoot.root modulus ^ i else 0
/-- The number of 256 bits that holds the coefficients of y. -/
def gfCode (y : GF) : ℕ :=
  ∑ i ∈ Finset.range 256, ((AdjoinRoot.modByMonicHom modulus_monic y).coeff i).val * 2 ^ i

theorem sum_bits (f : ℕ → ℕ) (hf : ∀ i, f i < 2) (n : ℕ) : ∑ i ∈ Finset.range n, f i * 2 ^ i < 2 ^ n ∧
    ∀ j < n, (∑ i ∈ Finset.range n, f i * 2 ^ i).testBit j = decide (f j = 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hf n
    rw [Finset.sum_range_succ]
    refine ⟨by have := ih.1; rw [pow_succ]; nlinarith [Nat.two_pow_pos n], fun j hj => ?_⟩
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ ih.1]
    split_ifs with h1
    · exact ih.2 j h1
    · obtain rfl : j = n := by omega
      rw [Nat.sub_self, Nat.testBit_zero, Nat.mod_eq_of_lt h]
theorem gfCode_lt (y : GF) : gfCode y < 2 ^ 256 := (sum_bits _ (fun _ => ZMod.val_lt _) 256).1
theorem gfOf_gfCode (y : GF) : gfOf (gfCode y) = y := by
  have hd : (AdjoinRoot.modByMonicHom modulus_monic y).natDegree < 256 := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.modByMonicHom_mk, ← modulus_natDegree]
    exact natDegree_modByMonic_lt f modulus_monic fun h => by simpa [h] using modulus_natDegree
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse modulus_monic y, ← AdjoinRoot.aeval_eq, aeval_eq_sum_range' hd]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [gfCode, (sum_bits _ (fun _ => ZMod.val_lt _) 256).2 i (Finset.mem_range.1 hi)]
  generalize (AdjoinRoot.modByMonicHom modulus_monic y).coeff i = c
  have : c = 0 ∨ c = 1 := by revert c; decide
  rcases this with rfl | rfl
  · simp
  · simp [ZMod.val_one]
theorem gfCode_gfOf {n : ℕ} (h : n < 2 ^ 256) : gfCode (gfOf n) = n := by
  let p : (ZMod 2)[X] := ∑ i ∈ Finset.range 256, if n.testBit i then X ^ i else 0
  have hp : gfOf n = AdjoinRoot.mk modulus p := by
    simp only [gfOf, p, map_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hc : ∀ j, p.coeff j = if j < 256 ∧ n.testBit j then 1 else 0 := fun j => by
    simp only [p, finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · by_cases h1 : n.testBit j
      · have : j < 256 := by
          by_contra h2
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h2)))
          simp [this] at h1
        simp [h1, this]
      · simp [h1]
    · intro i _ hi
      split_ifs
      · simp [coeff_X_pow, hi.symm]
      · simp
    · intro h2
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (not_lt.1 (by simpa using h2))))
      simp [this]
  have hd : p.degree < modulus.degree := by
    rw [degree_eq_natDegree modulus_monic.ne_zero, modulus_natDegree, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hc, if_neg (by omega)]
  rw [gfCode, hp, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff modulus_monic).2 hd]
  have hs := sum_bits (fun i => (p.coeff i).val) (fun _ => ZMod.val_lt _) 256
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 256
  · rw [hs.2 j hj, hc]
    by_cases h1 : n.testBit j <;> simp [h1, hj, ZMod.val_one]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs.1 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))]
theorem gfOf_inj {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : gfOf a = gfOf b) : a = b := by
  rw [← gfCode_gfOf ha, h, gfCode_gfOf hb]

theorem digits_lt {n m : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < m) : ∑ i, f i * m ^ i.val < m ^ n :=
  lt_of_eq_of_lt (finFunctionFinEquiv_apply fun i => ⟨f i, hf i⟩).symm (Fin.is_lt _)
theorem digits_inj {n m : ℕ} (f g : Fin n → ℕ) (hf : ∀ i, f i < m) (hg : ∀ i, g i < m)
    (h : ∑ i, f i * m ^ i.val = ∑ i, g i * m ^ i.val) : f = g := by
  have := finFunctionFinEquiv.injective (Fin.ext ((finFunctionFinEquiv_apply fun i => ⟨f i, hf i⟩).trans
    (h.trans (finFunctionFinEquiv_apply fun i => ⟨g i, hg i⟩).symm)))
  exact funext fun i => congrArg Fin.val (congrFun this i)

/-- Block j of η: values 64 j to 64 j + 63, four bits each, low end first. -/
def etaBlock (η : Eta) (j : Fin 24) : GF :=
  gfOf (∑ i : Fin 64, (η ⟨64 * j.val + i.val, by omega⟩).val * 16 ^ i.val)
theorem etaBlock_injective : Function.Injective etaBlock := fun η η' h => by
  have lt (η : Eta) (j : Fin 24) := lt_of_lt_of_eq
    (digits_lt (fun i : Fin 64 => (η ⟨64 * j.val + i.val, by omega⟩).val) fun _ => ZMod.val_lt _)
    (show 16 ^ 64 = 2 ^ 256 by norm_num)
  funext k
  have hk := gfOf_inj (lt η _) (lt η' _) (congrFun h ⟨k.val / 64, by omega⟩)
  have e := congrFun (digits_inj _ _ (fun _ => ZMod.val_lt _) (fun _ => ZMod.val_lt _) hk) ⟨k.val % 64, by omega⟩
  have : (⟨64 * (k.val / 64) + k.val % 64, by omega⟩ : Fin (6 * 256)) = k := Fin.ext (Nat.div_add_mod _ _)
  simp only [this] at e
  exact ZMod.val_injective _ e
/-- The polynomial tag of the design. -/
def etaMac : EtaMac := ⟨GF, 24, etaBlock, etaBlock_injective⟩

end Refine.Nunatak
