import Common.Tools.ChallengeMoment
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
/-! # The moments of a linear form in the challenge, as coefficients of an elementary symmetric series -/
noncomputable section
namespace Graupel.Filter
open Finset PowerSeries Common.Challenge
set_option linter.constructorNameAsVariable false

/-- A sum over the challenges of weight w of a product over coefficients, by the set of nonzero places. -/
theorem sum_ball_prod {A : Type} [CommSemiring A] (w : ℕ) (g : Fin 256 → ℤ → A) :
    ∑ c ∈ ball w, ∏ k, g k (c k) = ∑ S ∈ powersetCard w (univ : Finset (Fin 256)),
      ∏ k, (if k ∈ S then g k (-1) + g k 1 else g k 0) := by
  rw [← sum_fiberwise_of_maps_to (s := ball w) (t := powersetCard w (univ : Finset (Fin 256)))
    (g := fun c => ({k | c k ≠ 0} : Finset (Fin 256))) fun c => support_mem_powersetCard]
  refine sum_congr rfl fun S hS => ?_
  have hset : ({c ∈ ball w | ({k | c k ≠ 0} : Finset (Fin 256)) = S}) =
      Fintype.piFinset fun k => if k ∈ S then ({-1, 1} : Finset ℤ) else {0} := by
    ext c
    simp only [mem_filter, mem_ball, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hv, -⟩, rfl⟩ k
      rcases hv k with h | h | h <;> simp [h]
    · intro h
      have hs : ({k | c k ≠ 0} : Finset (Fin 256)) = S := by
        ext k
        have := h k
        by_cases hk : k ∈ S <;> simp only [hk, if_true, if_false, mem_insert, mem_singleton] at this
        · rcases this with h1 | h1 <;> simp [h1, hk]
        · simp [this, hk]
      refine ⟨⟨fun k => ?_, by rw [Common.Challenge.weight, hs, (mem_powersetCard.1 hS).2]⟩, hs⟩
      have := h k
      by_cases hk : k ∈ S <;> simp only [hk, if_true, if_false, mem_insert, mem_singleton] at this <;> tauto
  rw [hset, ← prod_univ_sum]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S <;> simp [hk]

/-- The series of exp(u X). -/
def ex (u : ℂ) : ℂ⟦X⟧ := rescale u (exp ℂ)
theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := (exp_mul_exp_eq_exp_add a b).symm
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_sum {ι : Type} (s : Finset ι) (u : ι → ℂ) : ex (∑ i ∈ s, u i) = ∏ i ∈ s, ex (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ex_zero
  | insert a s h ih => rw [sum_insert h, prod_insert h, ex_add, ih]
theorem ex_pow (u : ℂ) (n : ℕ) : ex u ^ n = ex (n * u) := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [pow_succ, ih, ← ex_add]; congr 1; push_cast; ring
theorem coeff_ex (u : ℂ) (n : ℕ) : coeff n (ex u) = u ^ n / n.factorial := by
  simp [ex, coeff_rescale, coeff_exp, div_eq_mul_inv]
variable (u : Fin 256 → ℂ)
def elem (k : ℕ) : ℂ⟦X⟧ := ∑ S ∈ powersetCard k (univ : Finset (Fin 256)), ∏ i ∈ S, (ex (-u i) + ex (u i))
def power (r : ℕ) : ℂ⟦X⟧ := ∑ i, (ex (-u i) + ex (u i)) ^ r
theorem moment_eq (w n : ℕ) : ∑ c ∈ ball w, (∑ k, (c k : ℂ) * u k) ^ n / n.factorial = coeff n (elem u w) := by
  simp only [← coeff_ex, ← map_sum, ex_sum]
  rw [sum_ball_prod w fun k j => ex (j * u k), elem]
  refine congrArg _ (sum_congr rfl fun S _ => ?_)
  simp [ex_zero, prod_ite_mem]
theorem coeff_power (r n : ℕ) : coeff n (power u r) =
    (∑ i ∈ range (r + 1), (r.choose i : ℂ) * ((r : ℂ) - 2 * i) ^ n) * (∑ k, u k ^ n) / n.factorial := by
  rw [power, map_sum, mul_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [add_pow, map_sum, sum_mul, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [ex_pow, ex_pow, ← ex_add, ← nsmul_eq_mul', map_nsmul, coeff_ex, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)),
    show (i : ℂ) * -u k + (r - i) * u k = (r - 2 * i) * u k by ring, mul_pow, nsmul_eq_mul]
  ring
theorem odd_sum (r : ℕ) {n : ℕ} (h : Odd n) : ∑ i ∈ range (r + 1), (r.choose i : ℂ) * ((r : ℂ) - 2 * i) ^ n = 0 := by
  have e := sum_range_reflect (fun i => (r.choose i : ℂ) * ((r : ℂ) - 2 * i) ^ n) (r + 1)
  have e' : ∑ i ∈ range (r + 1), (r.choose (r + 1 - 1 - i) : ℂ) * ((r : ℂ) - 2 * ((r + 1 - 1 - i : ℕ) : ℂ)) ^ n =
      -∑ i ∈ range (r + 1), (r.choose i : ℂ) * ((r : ℂ) - 2 * i) ^ n := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have l := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [Nat.add_sub_cancel, Nat.choose_symm l, Nat.cast_sub l, show (r : ℂ) - 2 * (r - i) = -(r - 2 * i) by ring, h.neg_pow]
    ring
  linear_combination (e' - e) / 2
/-- Newton's identities. -/
theorem newton (k : ℕ) : ((k + 1 : ℕ) : ℂ⟦X⟧) * elem u (k + 1) =
    ∑ i ∈ range (k + 1), (-1) ^ i * (elem u (k - i) * power u (1 + i)) := by
  have h := congrArg (MvPolynomial.aeval fun i => ex (-u i) + ex (u i)) (MvPolynomial.mul_esymm_eq_sum (Fin 256) ℂ (k + 1))
  simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.esymm, MvPolynomial.psum, map_prod,
    MvPolynomial.aeval_X] at h
  refine h.trans ?_
  rw [mul_sum]
  refine sum_nbij' (fun a => k - a.1) (fun i => (k - i, 1 + i)) (fun a ha => ?_) (fun i hi => ?_) (fun a ha => ?_)
    (fun i hi => ?_) fun a ha => ?_
  all_goals simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_range] at *
  · omega
  · omega
  · ext <;> dsimp only <;> omega
  · omega
  · obtain ⟨i, j⟩ := a
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 ha.2)
    obtain rfl : j = 1 + m := by dsimp only at ha; omega
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, elem, power]
    have : (-1 : ℂ⟦X⟧) ^ (i + m + 1 + 1) * (-1) ^ i = (-1) ^ m := by
      rw [← pow_add, show i + m + 1 + 1 + i = 2 * (i + 1) + m by ring, pow_add, pow_mul]; simp
    rw [← this]; ring

/-! ## Sums over the powers of a root -/
theorem root_ne {ζ : ℂ} (hζ : ζ ^ 256 = -1) {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : ζ ^ i = ζ ^ j) : i = j := by
  have o : orderOf ζ = 2 ^ (8 + 1) := orderOf_eq_prime_pow (by rw [show 2 ^ 8 = 256 from rfl, hζ]; norm_num)
    (by rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, hζ]; norm_num)
  exact pow_injOn_Iio_orderOf (by rw [o]; exact hi) (by rw [o]; exact hj) h
theorem turn_sum {ζ : ℂ} (hζ : ζ ^ 256 = -1) (v : ℂ) {a : ℕ} (ha : a < 256) :
    ∑ k : Fin 256, (v * ζ ^ (k : ℕ) + starRingEnd ℂ (v * ζ ^ (k : ℕ))) ^ (2 * a) =
      256 * (2 * a).choose a * ((‖v‖ ^ 2 : ℝ) : ℂ) ^ a := by
  have one : ζ * starRingEnd ℂ ζ = 1 := by rw [Complex.mul_conj', norm_root hζ]; simp
  have bar : starRingEnd ℂ ζ ^ 256 = -1 := by rw [← map_pow, hζ]; simp
  simp only [add_pow, map_mul, map_pow, mul_pow]
  rw [sum_comm, sum_eq_single_of_mem a (mem_range.2 (by omega)) fun i hi ne => ?_]
  · rw [show 2 * a - a = a by omega, sum_congr rfl fun (k : Fin 256) _ => show _ = (v * starRingEnd ℂ v) ^ a * ((2 * a).choose a : ℂ) by
      rw [← mul_one ((v * _) ^ a), ← one_pow (k * a), ← one, mul_pow, mul_pow, pow_mul, pow_mul]; ring, Complex.mul_conj']
    simp; ring
  · have l := Nat.lt_succ_iff.1 (mem_range.1 hi)
    let x := ζ ^ i * starRingEnd ℂ ζ ^ (2 * a - i)
    have x1 : x ^ 256 = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm (2 * a - i), pow_mul, pow_mul, hζ, bar, ← pow_add,
        Nat.add_sub_cancel' l, pow_mul]; simp
    have x2 : x ≠ 1 := fun e => by
      have : ζ ^ i = ζ ^ (2 * a - i) := by
        rw [← one_mul (ζ ^ (2 * a - i)), ← e, mul_assoc, ← mul_pow, mul_comm _ ζ, one]; simp
      have := root_ne hζ (by omega) (by omega) this
      omega
    have z : ∑ k ∈ range 256, x ^ k = 0 := by rw [geom_sum_eq x2, x1]; simp
    rw [← Fin.sum_univ_eq_sum_range] at z
    rw [sum_congr rfl fun (k : Fin 256) _ => show _ = v ^ i * starRingEnd ℂ v ^ (2 * a - i) * ((2 * a).choose i : ℂ) * x ^ (k : ℕ) by
      simp only [x, mul_pow, ← pow_mul, mul_comm (k : ℕ)]; ring, ← mul_sum, z, mul_zero]
end Graupel.Filter
