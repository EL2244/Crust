import Sylvanite.Spec.Math.Slot
import Sylvanite.Spec.Protocol
import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Proof.Math.Ntt
import Sylvanite.Spec.Lemmas.Math.Ring.Params
/-! Coefficients of negacyclic products, and the integer facts behind the lift of an element of F_p. -/
open Finset
namespace Sylvanite

namespace Neg
variable {A : Type} [CommRing A] {d : ℕ}

/-- The contribution of t i to coefficient j of t * a. -/
def ncTerm (d : ℕ) (t a : ℕ → A) (j i : ℕ) : A :=
  if i ≤ j then t i * a (j - i) else -(t i * a (j + d - i))

theorem ofSeq_seq [NeZero d] (a : Neg A d) : ofSeq d (seq a) = a := by
  conv_rhs => rw [← ofCoeff_coeff a]
  unfold ofSeq; congr 1; funext i; simp [seq]

theorem seq_coeff [NeZero d] (a : Neg A d) (i : Fin d) : seq a i = coeff a i := by simp [seq]

theorem ofSeq_congr {f g : ℕ → A} (h : ∀ i < d, f i = g i) : ofSeq d f = ofSeq d g := by
  unfold ofSeq; congr 1; funext i; exact h i i.2

theorem coeff_x_pow_add [NeZero d] (i k j : Fin d) :
    coeff (x A d ^ (i : ℕ) * x A d ^ (k : ℕ)) j =
      if (i : ℕ) ≤ j then (if (k : ℕ) = j - i then 1 else 0) else -(if (k : ℕ) = j + d - i then 1 else 0) := by
  have hi := i.2; have hk := k.2; have hj := j.2
  rw [← pow_add]
  by_cases h : (i : ℕ) + k < d
  · have := coeff_x_pow (A := A) (⟨i + k, h⟩ : Fin d) j
    simp only [Fin.ext_iff] at this
    rw [this]; split_ifs <;> first | omega | simp
  · have := coeff_x_pow (A := A) (⟨i + k - d, by omega⟩ : Fin d) j
    simp only [Fin.ext_iff] at this
    rw [show (i : ℕ) + k = d + (i + k - d) by omega, pow_add, x_pow, neg_one_mul, map_neg, Pi.neg_apply, this]
    split_ifs <;> first | omega | simp

theorem coeff_mul_ofSeq [NeZero d] (t a : ℕ → A) (j : Fin d) :
    coeff (ofSeq d t * ofSeq d a) j = ∑ i ∈ range d, ncTerm d t a j i := by
  have hj := j.2
  rw [← Fin.sum_univ_eq_sum_range (fun i => ncTerm d t a j i)]
  simp only [ofSeq, ofCoeff, LinearMap.coe_mk, AddHom.coe_mk, sum_mul_sum, smul_mul_smul_comm, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, coeff_x_pow_add, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2
  unfold ncTerm
  split_ifs with h
  · rw [sum_eq_single (⟨j - i, by omega⟩ : Fin d)] <;> simp +contextual [Fin.ext_iff]
  · rw [sum_eq_single (⟨j + d - i, by omega⟩ : Fin d)] <;> simp +contextual [Fin.ext_iff]

theorem mul_ofSeq [NeZero d] (t a : ℕ → A) :
    ofSeq d t * ofSeq d a = ofSeq d fun j => ∑ i ∈ range d, ncTerm d t a j i := by
  apply coeff.injective; funext j; rw [coeff_mul_ofSeq]; simp [ofSeq]

theorem l1_ofSeq [NeZero d] (t : ℕ → ℤ) : l1 (ofSeq d t) = ∑ i ∈ range d, |t i| := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => |t i|)]; simp [l1, ofSeq]

theorem l1_nonneg [NeZero d] (t : Neg ℤ d) : 0 ≤ l1 t := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_ncTerm_le {t a : ℕ → ℤ} {M : ℤ} (ha : ∀ k < d, |a k| ≤ M) {j i} (hj : j < d) (hi : i < d) :
    |ncTerm d t a j i| ≤ |t i| * M := by
  unfold ncTerm
  split_ifs <;> simp only [abs_neg, abs_mul] <;>
    exact mul_le_mul_of_nonneg_left (ha _ (by omega)) (abs_nonneg _)

theorem abs_coeff_mul_le_l1 [NeZero d] (t a : Neg ℤ d) {M : ℤ} (ha : ∀ k, |coeff a k| ≤ M) (j : Fin d) :
    |coeff (t * a) j| ≤ l1 t * M := by
  rw [← ofSeq_seq t, ← ofSeq_seq a, coeff_mul_ofSeq, l1_ofSeq, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => abs_ncTerm_le ?_ j.2 (mem_range.1 hi))
  intro k hk; simpa [seq, hk] using ha ⟨k, hk⟩

theorem evalAt_ofSeq {B : Type} [CommRing B] (y : B) (hy : y ^ d = -1) (f : ℕ → ℤ) :
    evalAt (Int.castRingHom B) y hy (ofSeq d f) = ∑ i ∈ range d, (f i : B) * y ^ i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (f i : B) * y ^ i)]
  simp [ofSeq, ofCoeff, evalAt, x]

end Neg

namespace Params
open _root_.Sylvanite.Neg
variable (P : Params)

theorem p_pos : (0 : ℤ) < P.p := by exact_mod_cast P.primep.1.pos

theorem pi_short' (μ : P.F) : P.pi (P.short μ) = μ := by simp [short, pi_t]

/-- (μ t'_j) mod p. -/
noncomputable def resid (μ : P.F) (j : Fin P.d) : ℤ := (μ.val * coeff P.t' j) % P.p

/-- The coset centre floor(2^128 ((μ t'_j) mod p) / p). -/
noncomputable def centre (μ : P.F) (j : Fin P.d) : ℤ := 2 ^ 128 * P.resid μ j / P.p

theorem resid_bounds (μ : P.F) (j) : 0 ≤ P.resid μ j ∧ P.resid μ j < P.p :=
  ⟨Int.emod_nonneg _ P.p_pos.ne', Int.emod_lt_of_pos _ P.p_pos⟩

theorem round_eq (n : ℤ) {p : ℤ} (hp : 0 < p) : round ((n : ℚ) / p) = n / p + 2 * (n % p) / p := by
  have hq : (0 : ℚ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg n hp.ne'
  have h1 := Int.emod_lt_of_pos n hp
  have h2 := Int.mul_ediv_add_emod n p
  have h3 := Int.mul_ediv_add_emod (2 * (n % p)) p
  have h4 := Int.emod_nonneg (2 * (n % p)) hp.ne'
  have h5 := Int.emod_lt_of_pos (2 * (n % p)) hp
  generalize 2 * (n % p) / p = b at *
  generalize 2 * (n % p) % p = v at *
  generalize n % p = u at *
  generalize n / p = m at *
  have hb : b = 0 ∨ b = 1 := by
    have : -1 < b := by nlinarith
    have : b < 2 := by nlinarith
    omega
  rw [_root_.round_eq, Int.floor_eq_iff, div_add' _ _ _ hq.ne', le_div_iff₀ hq, div_lt_iff₀ hq]
  have e2 : (n : ℚ) = p * m + u := by exact_mod_cast h2.symm
  have e3 : (p : ℚ) * b + v = 2 * u := by exact_mod_cast h3
  have e4 : (0 : ℚ) ≤ v := by exact_mod_cast h4
  have e5 : (v : ℚ) < p := by exact_mod_cast h5
  push_cast
  rcases hb with rfl | rfl <;> push_cast at * <;> constructor <;> nlinarith

/-- p (t k + short μ) = t e, where e / p = k + c - round c. -/
theorem p_mul_lift (μ : P.F) (k : P.Rd) :
    (P.p : ℤ) • (P.t * k + P.short μ) =
      P.t * ofCoeff fun j => P.p * (coeff k j - 2 * P.resid μ j / P.p) + P.resid μ j := by
  have e : (ofCoeff fun j => P.p * (coeff k j - 2 * P.resid μ j / P.p) + P.resid μ j : P.Rd) =
      (P.p : ℤ) • k + (μ.val : ℤ) • P.t' -
        (P.p : ℤ) • ofCoeff fun i => round ((μ.val * coeff P.t' i : ℚ) / P.p) := by
    apply coeff.injective; funext j
    have := round_eq (μ.val * coeff P.t' j) P.p_pos
    have h2 := Int.mul_ediv_add_emod (μ.val * coeff P.t' j) P.p
    simp only [Int.cast_mul, Int.cast_natCast] at this
    simp only [coeff_ofCoeff, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, this, resid]
    linear_combination h2
  rw [e, short]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  linear_combination (-(μ.val : P.Rd)) * P.htt

theorem two_resid (μ : P.F) (j) :
    -(P.p : ℤ) ≤ 2 * (P.resid μ j - P.p * (2 * P.resid μ j / P.p)) ∧
      2 * (P.resid μ j - P.p * (2 * P.resid μ j / P.p)) < P.p := by
  obtain ⟨h0, h1⟩ := P.resid_bounds μ j
  by_cases h : 2 * P.resid μ j < P.p
  · rw [Int.ediv_eq_zero_of_lt (by omega) h]; omega
  · have : 2 * P.resid μ j / P.p = 1 := by
      rw [Int.ediv_eq_iff_of_pos P.p_pos]; omega
    rw [this]; omega

/-- Coefficient bound for t k + short μ. -/
theorem abs_lift_le (μ : P.F) (k : P.Rd) {K : ℤ} (hk : ∀ j, |coeff k j| ≤ K) (j) :
    2 * |coeff (P.t * k + P.short μ) j| ≤ l1 P.t * (2 * K + 1) := by
  have hp := P.p_pos
  have h := congrArg (fun a => coeff ((2 : ℤ) • a) j) (P.p_mul_lift μ k)
  simp only [← mul_smul_comm] at h
  have b := abs_coeff_mul_le_l1 P.t ((2 : ℤ) • ofCoeff fun j =>
    P.p * (coeff k j - 2 * P.resid μ j / P.p) + P.resid μ j) (M := P.p * (2 * K + 1)) (fun i => by
      obtain ⟨a1, a2⟩ := P.two_resid μ i
      obtain ⟨a3, a4⟩ := abs_le.1 (hk i)
      simp only [map_smul, coeff_ofCoeff, Pi.smul_apply, smul_eq_mul]
      rw [abs_le]; constructor <;> nlinarith) j
  rw [← h] at b
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp, abs_two] at b
  exact le_of_mul_le_mul_left (by linarith) hp

/-- The 32-bit fixed-point form of k + c - round c. -/
noncomputable def fix (μ : P.F) (k : P.Rd) (j : Fin P.d) : ℤ :=
  (coeff k j - P.centre μ j / 2 ^ 96 / 2 ^ 31) * 2 ^ 32 + P.centre μ j / 2 ^ 96

theorem centre_div (μ : P.F) (j) (n : ℕ) (hn : n ≤ 128) :
    P.centre μ j / 2 ^ n = 2 ^ (128 - n) * P.resid μ j / P.p := by
  unfold centre
  rw [Int.ediv_ediv_of_nonneg P.p_pos.le, show (2 : ℤ) ^ 128 = 2 ^ n * 2 ^ (128 - n) by
    rw [← pow_add]; congr 1; omega, mul_assoc, mul_comm (P.p : ℤ), Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem round_fix (μ : P.F) (k : P.Rd) (ht : l1 P.t < 2 ^ 31) (j) :
    (coeff (P.t * ofCoeff (P.fix μ k)) j + 2 ^ 31) / 2 ^ 32 = coeff (P.t * k + P.short μ) j := by
  have hp := P.p_pos
  have h := congrArg (fun a => coeff ((2 ^ 32 : ℤ) • a - (P.p : ℤ) • (P.t * ofCoeff (P.fix μ k))) j)
    (P.p_mul_lift μ k)
  simp only [← mul_smul_comm, ← mul_sub] at h
  have b := abs_coeff_mul_le_l1 P.t ((2 ^ 32 : ℤ) • (ofCoeff fun j =>
    P.p * (coeff k j - 2 * P.resid μ j / P.p) + P.resid μ j) - (P.p : ℤ) • ofCoeff (P.fix μ k))
    (M := P.p) (fun i => by
      have e1 := P.centre_div μ i 96 (by omega)
      have e2 := P.centre_div μ i 127 (by omega)
      have e3 : P.centre μ i / 2 ^ 96 / 2 ^ 31 = P.centre μ i / 2 ^ 127 := by omega
      have h2 := Int.mul_ediv_add_emod (2 ^ 32 * P.resid μ i) P.p
      have h4 := Int.emod_nonneg (2 ^ 32 * P.resid μ i) hp.ne'
      have h5 := Int.emod_lt_of_pos (2 ^ 32 * P.resid μ i) hp
      simp only [map_sub, map_smul, coeff_ofCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fix]
      rw [e3, e2, e1]
      norm_num at *
      rw [abs_le]; constructor <;> linarith) j
  rw [← h] at b
  simp only [mul_smul_comm, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b
  generalize coeff (P.t * k + P.short μ) j = B at *
  generalize coeff (P.t * ofCoeff (P.fix μ k)) j = S at *
  have : |2 ^ 32 * B - S| ≤ l1 P.t := by
    refine le_of_mul_le_mul_left ?_ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    rw [mul_comm (P.p : ℤ) (l1 P.t), show P.p * (2 ^ 32 * B - S) = 2 ^ 32 * (P.p * B) - P.p * S by ring]
    exact b
  rw [abs_le] at this
  omega

/-- t'_j y0^j = t'_0 mod p. -/
theorem t'_rec (j : ℕ) (hj : j < P.d) : ((seq P.t' j : ℤ) : P.F) * P.y0 ^ j = (seq P.t' 0 : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih (by omega)]
    obtain ⟨w, hw⟩ := (P.hker (x ℤ P.d - (P.y0.val : ℤ) • 1)).1 (by simp [evalAt, x])
    have e : x ℤ P.d * P.t' - (P.y0.val : ℤ) • P.t' = (P.p : ℤ) • w := by
      simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at hw ⊢
      linear_combination P.t' * hw + w * P.htt
    have hx : x ℤ P.d = ofSeq P.d fun i => if i = 1 then 1 else 0 := by
      apply coeff.injective; funext i
      have := coeff_x_pow (A := ℤ) (⟨1, by omega⟩ : Fin P.d) i
      simpa [ofSeq, Fin.ext_iff] using this
    have c : coeff (x ℤ P.d * P.t') ⟨j + 1, hj⟩ = seq P.t' j := by
      rw [hx]; conv_lhs => rw [← ofSeq_seq P.t']
      rw [coeff_mul_ofSeq, sum_eq_single 1]
      · simp [ncTerm]
      · intro b _ hb; simp [ncTerm, hb]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    have e2 := congrArg (fun a => ((coeff a ⟨j + 1, hj⟩ : ℤ) : P.F)) e
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c] at e2
    rw [← seq_coeff P.t'] at e2
    push_cast at e2
    simp only [ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_self, zero_mul] at e2
    linear_combination (-P.y0 ^ j) * e2

/-- For v = μ t'_j 2^128 mod p and ν = -1/p mod 2^128, the centre is v ν mod 2^128. -/
theorem centre_eq (μ : P.F) (j) {v ν : ℕ} (hv : v < P.p)
    (he : (v : P.F) = μ * (coeff P.t' j : ℤ) * 2 ^ 128) (hν : (ν * P.p + 1) % 2 ^ 128 = 0) :
    ((v % 2 ^ 128 * ν % 2 ^ 128 : ℕ) : ℤ) = P.centre μ j := by
  have hp := P.p_pos
  obtain ⟨h0, h1⟩ := P.resid_bounds μ j
  have hm : (2 ^ 128 * P.resid μ j) % P.p = v := by
    have : ((2 ^ 128 * P.resid μ j : ℤ) : P.F) = ((v : ℤ) : P.F) := by
      simp only [resid, Int.cast_mul, ZMod.intCast_mod, Int.cast_natCast, he, ZMod.natCast_val]
      push_cast; ring
    rw [(ZMod.intCast_eq_intCast_iff' _ _ _).1 this]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)
  have h2 := Int.mul_ediv_add_emod (2 ^ 128 * P.resid μ j) P.p
  have c0 : 0 ≤ P.centre μ j := Int.ediv_nonneg (by omega) hp.le
  have c1 : P.centre μ j < 2 ^ 128 := Int.ediv_lt_of_lt_mul hp (by nlinarith)
  rw [hm] at h2
  change P.p * P.centre μ j + v = _ at h2
  obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero hν
  have hn' : (ν : ℤ) * P.p + 1 = 2 ^ 128 * n := by exact_mod_cast hn
  rw [Nat.mod_mul_mod]
  push_cast
  have : (v : ℤ) * ν = P.centre μ j + 2 ^ 128 * (ν * P.resid μ j - n * P.centre μ j) := by
    linear_combination ν * h2 - P.centre μ j * hn'
  rw [this]; omega

end Params
end Sylvanite
