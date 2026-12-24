import Common.Laws
import Graupel.Statement.RejectionSimulator
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Four
open Finset Real

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]
theorem conj_cis (x : ℝ) : (starRingEnd ℂ) (cis x) = cis (-x) := by
  rw [cis, cis, ← Complex.exp_conj]; simp
theorem cis_re (x : ℝ) : (cis x).re = cos x := by rw [cis, mul_comm, Complex.exp_ofReal_mul_I_re]
theorem cis_im (x : ℝ) : (cis x).im = sin x := by rw [cis, mul_comm, Complex.exp_ofReal_mul_I_im]
theorem cis_nat_mul (n : ℕ) (x : ℝ) : cis (n * x) = cis x ^ n := by
  rw [cis, cis, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem cis_sum {ι : Type} (s : Finset ι) (x : ι → ℝ) : cis (∑ i ∈ s, x i) = ∏ i ∈ s, cis (x i) := by
  simp only [cis, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
theorem cis_eq_one {x : ℝ} : cis x = 1 ↔ ∃ n : ℤ, x = n * (2 * π) := by
  rw [cis, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have e : (x : ℂ) = (n * (2 * π) : ℝ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero; rw [h]; push_cast; ring
  exact_mod_cast e

def ang (t k : ℕ) : ℝ := 2 * π * k / t
theorem th_eq (k : ℕ) : angleOf k = ang P4 k := rfl
theorem tt_eq : P4 = 349707832321 := by norm_num
theorem tt_pos : 0 < P4 := by norm_num

variable {t : ℕ}
theorem cis_ang (t k : ℕ) (x : ℝ) : cis (ang t k * x) = cis (ang t 1 * x) ^ k := by
  rw [← cis_nat_mul]; congr 1; unfold ang; push_cast; ring
theorem cis_ang_one (ht : 0 < t) (n : ℤ) : cis (ang t 1 * n) = 1 ↔ (t : ℤ) ∣ n := by
  have h0 : (t : ℝ) ≠ 0 := by positivity
  rw [cis_eq_one]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h, ang]; push_cast; field_simp⟩
  have e : (n : ℝ) = t * m := by
    rw [ang] at h; push_cast at h; field_simp at h; linarith
  exact_mod_cast e
theorem cis_full (ht : 0 < t) (n : ℤ) : cis (ang t t * n) = 1 :=
  cis_eq_one.2 ⟨n, by have h0 : (t : ℝ) ≠ 0 := by positivity
                      rw [ang]; field_simp⟩
theorem cis_per (ht : 0 < t) (k : ℕ) (b : ℤ) : cis (ang t k * (b + t : ℤ)) = cis (ang t k * b) := by
  have e : cis (ang t k * (t : ℤ)) = 1 := by rw [cis_ang, (cis_ang_one ht t).2 dvd_rfl, one_pow]
  rw [Int.cast_add, mul_add, cis_add, e, mul_one]
theorem cis_flip (ht : 0 < t) {k : ℕ} (hk : k ≤ t) (b : ℤ) : cis (ang t (t - k) * b) = cis (-(ang t k * b)) := by
  have e : ang t (t - k) * b = ang t t * b + -(ang t k * b) := by rw [ang, ang, ang, Nat.cast_sub hk]; ring
  rw [e, cis_add, cis_full ht, one_mul]

theorem orth (ht : 0 < t) (n : ℤ) : ∑ k ∈ range t, cis (ang t k * n) = if (t : ℤ) ∣ n then (t : ℂ) else 0 := by
  rw [sum_congr rfl fun k _ => cis_ang t k n]
  split_ifs with h
  · rw [(cis_ang_one ht n).2 h]; simp
  · rw [geom_sum_eq (mt (cis_ang_one ht n).1 h), ← cis_ang, cis_full ht, sub_self, zero_div]

theorem per_mod {M : Type} {F : ℤ → M} (hF : ∀ b, F (b + t) = F b) (x : ℤ) : F (x % t) = F x := by
  have h : Function.Periodic F (t : ℤ) := hF
  rw [Int.emod_def, mul_comm]
  exact h.sub_int_mul_eq (x / t)
theorem pick {M : Type} [AddCommMonoid M] (ht : 0 < t) {F : ℤ → M} (hF : ∀ b, F (b + t) = F b) (x : ℤ) :
    ∑ b ∈ range t, (if x ≡ b [ZMOD t] then F b else 0) = F x := by
  have h0 : (0 : ℤ) < t := by exact_mod_cast ht
  have e : (((x % t).toNat : ℕ) : ℤ) = x % t := Int.toNat_of_nonneg (Int.emod_nonneg x h0.ne')
  rw [sum_eq_single (x % t).toNat, if_pos, e, per_mod hF]
  · rw [e]; exact (Int.mod_modEq x t).symm
  · intro b hb hne
    refine if_neg fun h => hne ?_
    have : x % t = b := Eq.trans h (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.1 hb))
    omega
  · intro h; exact absurd (mem_range.2 (by have := Int.emod_lt_of_pos x h0; omega)) h

theorem parseval (ht : 0 < t) {ι : Type} (S : Finset ι) (a : ι → ℤ) (c : ι → ℂ)
    (h : ∀ i ∈ S, ∀ j ∈ S, a i ≡ a j [ZMOD t] → i = j) :
    ∑ k ∈ range t, ‖∑ i ∈ S, c i * cis (ang t k * a i)‖ ^ 2 = t * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have e (k : ℕ) : ((‖∑ i ∈ S, c i * cis (ang t k * a i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * (starRingEnd ℂ) (c j) * cis (ang t k * (a i - a j : ℤ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_cis, Int.cast_sub, mul_sub, sub_eq_add_neg, cis_add]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, sum_congr rfl fun k _ => e k, sum_comm, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp only [← mul_sum, orth ht]
  rw [sum_eq_single_of_mem i hi, sub_self, if_pos (dvd_zero _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · push_cast; ring
  · intro j hj hne
    rw [if_neg fun d => hne (h j hj i hi (Int.modEq_iff_dvd.2 d)), mul_zero]

theorem inversion (ht : 0 < t) {D : ℤ → ℝ} (hD : ∀ b, D (b + t) = D b) (a : ℤ) :
    ∑ k ∈ range t, (∑ b ∈ range t, D b * cis (ang t k * b)) * cis (-(ang t k * a)) = t * D a := by
  have e (k b : ℕ) : D b * cis (ang t k * b) * cis (-(ang t k * a)) = D b * cis (ang t k * (b - a : ℤ)) := by
    rw [mul_assoc, ← cis_add]; congr 2; push_cast; ring
  simp only [sum_mul, e]
  rw [sum_comm, ← pick ht (F := fun b => (t : ℂ) * D b) (fun b => by rw [hD]) a]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, orth ht, mul_ite, mul_zero, mul_comm]
  exact if_congr Int.modEq_iff_dvd.symm rfl rfl

theorem band_split {K : ℕ} (h : 2 * K < t) (f : ℕ → ℝ) (hf : ∀ k ≤ t, f (t - k) = f k) :
    ∑ k ∈ range t, f k = f 0 + ∑ k ∈ range K, 2 * f (k + 1) + ∑ k ∈ Ico (K + 1) (t - K), f k := by
  have e : ∑ k ∈ Ico (t - K) t, f k = ∑ k ∈ range K, f (k + 1) := by
    rw [sum_Ico_eq_sum_range, show t - (t - K) = K by omega, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [← hf (k + 1) (by omega)]; congr 1; omega
  rw [← sum_range_add_sum_Ico f (m := K + 1) (by omega), ← sum_Ico_consecutive f (n := t - K) (by omega) (by omega),
    sum_range_succ', e, ← mul_sum]
  ring
end Graupel.Proof.Head.Four
