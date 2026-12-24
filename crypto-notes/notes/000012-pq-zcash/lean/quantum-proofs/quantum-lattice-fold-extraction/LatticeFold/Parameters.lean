import LatticeFold.Negacyclic
/-! The ring, the noise and the numbers of the two parameter sets. -/
open Finset Real
noncomputable section
namespace LatticeFold

/-- The centred binomial distribution of variance 1. -/
def binomial : Noise 1 where
  C := Fin 5
  w := ![1 / 16, 4 / 16, 6 / 16, 4 / 16, 1 / 16]
  val := ![-2, -1, 0, 1, 2]
  w0 c := by fin_cases c <;> norm_num
  w1 := by norm_num [Fin.sum_univ_succ]
  sub θ := by
    have a := pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq (θ / 2)) 4
    rw [← exp_nat_mul, cosh_eq] at a
    have e : ∀ n : ℕ, exp (θ * n / 2) = exp (θ / 2) ^ n := fun n => by rw [← exp_nat_mul]; congr 1; ring
    have e2 : exp θ = exp (θ / 2) ^ 2 := by simpa using e 2
    have e4 : exp (θ * 2) = exp (θ / 2) ^ 4 := by rw [← e 4]; congr 1; push_cast; ring
    have x0 := exp_pos (θ / 2)
    refine le_of_eq_of_le ?_ (a.trans_eq (by congr 1; push_cast; ring))
    simp [Fin.sum_univ_succ, exp_neg, e4]
    rw [e2]; field_simp; ring

/-- The modulus. -/
abbrev p₀ : ℕ := 67694954581
theorem p₀_prime : p₀.Prime := by
  refine lucas_primality _ 2 (by reduce_mod_char) fun q hq d => ?_
  have : q ∣ 2 ^ 2 * (3 ^ 13 * (5 * (11 * 193))) := d
  have k : ∀ {r : ℕ}, r.Prime → q ∣ r → q = r := fun a b => (Nat.prime_dvd_prime_iff_eq hq a).1 b
  simp only [hq.dvd_mul] at this
  rcases this with a | a | a | a | a
  · rw [k Nat.prime_two (hq.dvd_of_dvd_pow a)]; reduce_mod_char; decide
  · rw [k Nat.prime_three (hq.dvd_of_dvd_pow a)]; reduce_mod_char; decide
  · rw [k Nat.prime_five a]; reduce_mod_char; decide
  · rw [k (by norm_num) a]; reduce_mod_char; decide
  · rw [k (by norm_num) a]; reduce_mod_char; decide
instance : Fact p₀.Prime := ⟨p₀_prime⟩
theorem root_sq : (62531291871 : ZMod p₀) ^ 2 = -1 := by reduce_mod_char
/-- The ring with d = 64 and its two slots of size p^32. -/
def ring₀ := twoSlots (p := p₀) 5 (by norm_num) root_sq
theorem ring₀_short : ring₀.Short 279600 :=
  twoSlots_short 5 _ root_sq (u := 131610) (v := 224441) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem par_tail {N : ℕ} {s ϱ : ℝ} (s0 : 0 ≤ s) (ϱ0 : 0 ≤ ϱ) (a : N * (64 * 0.6931471808) ≤ s ^ 2)
    (b : N + 2 * s + 2 * (64 * 0.6931471808) ≤ ϱ ^ 2) : 1 * √(N + 2 * √(N * (64 * log 2)) + 2 * (64 * log 2)) ≤ ϱ := by
  have l := log_two_lt_d9.le
  have : √(N * (64 * log 2)) ≤ s := (sqrt_le_left s0).2 (le_trans (by gcongr) a)
  rw [one_mul, sqrt_le_left ϱ0]; linarith
theorem par_wide {N : ℕ} (n0 : 0 < N) (n1 : N ≤ 1000) {ϱ β J : ℝ} (ϱ0 : 30 ≤ ϱ) (J0 : 0 < J) (b : 279600 * 10 * J ≤ 8 * β) :
    279600 * √(log (4 * N) / π) ≤ √2 * (2 * ϱ + 1) * √(2 * π / N) * (8 * √88 * β / J) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast n0
  have n1 : (N : ℝ) ≤ 1000 := by exact_mod_cast n1
  have a : √(log (4 * N) / π) ≤ 37 := (sqrt_le_left (by norm_num)).2 (by
    rw [div_le_iff₀ pi_pos]; nlinarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * N), pi_gt_three])
  have c : 1 / 14 ≤ √(2 * π / N) := le_sqrt_of_sq_le (by rw [le_div_iff₀ n0]; nlinarith [pi_gt_three])
  have d : 279600 * 10 ≤ 8 * √88 * β / J := by
    rw [le_div_iff₀ J0]
    nlinarith [(le_sqrt_of_sq_le (by norm_num) : (1 : ℝ) ≤ √88)]
  calc _ ≤ 1 * 60 * (1 / 14) * (279600 * 10 : ℝ) := by linarith
    _ ≤ _ := by gcongr; exacts [le_sqrt_of_sq_le (by norm_num), by linarith]
theorem par_δ {t : ℕ} (P : Par p₀ (2 ^ 5) (p₀ ^ 2 ^ 5) t 1) (τ : P.τ = 88) {C ε : ℝ} (C0 : 0 ≤ C)
    (a : 2 * 3.141593 * 2.7182818286 * (2 * (2 * P.ϱ1 + 1) ^ 2 * ((1 + 1 / P.J) ^ 2 * (64 * 88 * P.β ^ 2)))
      ≤ C ^ 2 * (t * 64 : ℕ))
    (b : (p₀ : ℝ) ^ 32 * ((32 * (P.J + 1) : ℕ) ^ 32 / (Nat.factorial 32 : ℕ)) * (2 * C ^ (t * 64)) ≤ ε * p₀ ^ (t * 64)) :
    P.δ ≤ ε := by
  have t0 := P.t0
  have s : √(2 * π * exp 1 * (√2 * (2 * P.ϱ1 + 1) * ((1 + 1 / P.J) * (8 * √88 * P.β))) ^ 2 / (t * 64 : ℕ)) ≤ C := by
    rw [sqrt_le_left C0, div_le_iff₀ (by positivity)]
    refine le_trans ?_ a
    simp only [mul_pow, sq_sqrt (zero_le_two (α := ℝ)), sq_sqrt (by norm_num : (0 : ℝ) ≤ 88), show (8 : ℝ) ^ 2 = 64 by norm_num]
    gcongr; exacts [pi_lt_d6.le, exp_one_lt_d9.le]
  rw [Par.δ, cnt, τ, div_le_iff₀ (by positivity)]
  refine le_trans ?_ b
  rw [Nat.cast_pow]
  show (p₀ : ℝ) ^ 32 * ((32 * (P.J + 1)).choose 32 : ℝ) * (2 * √(_ / ((t * 64 : ℕ) : ℝ)) ^ (t * 64)) ≤ _
  gcongr
  exact Nat.choose_le_pow_div 32 _

/-- The smaller set: t = 9, β just above 2^23.09, J = 18, e^(−u) = 2^(−64). -/
def smaller : Par p₀ (2 ^ 5) (p₀ ^ 2 ^ 5) 9 1 :=
  ⟨88, 8929000, 279600, 64 * log 2, 31.376, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by norm_num, par_tail (s := 159.851) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    par_wide (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
/-- The larger set: t = 11, β just above 2^23.76, J = 22, e^(−u) = 2^(−64). -/
def larger : Par p₀ (2 ^ 5) (p₀ ^ 2 ^ 5) 11 1 :=
  ⟨88, 14206100, 279600, 64 * log 2, 33.856, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by norm_num, par_tail (s := 176.722) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    par_wide (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
theorem exp_u : exp (-(64 * log 2)) = 1 / 2 ^ 64 := by
  rw [exp_neg, show (64 : ℝ) = (64 : ℕ) by norm_num, exp_nat_mul, exp_log two_pos, one_div]
set_option exponentiation.threshold 1000 in
theorem smaller_δ : smaller.δ ≤ 1 / 2 ^ 180 :=
  par_δ _ rfl (C := 10981220000) (by norm_num) (by norm_num [smaller]) (by norm_num [smaller, Nat.factorial])
set_option exponentiation.threshold 1000 in
theorem larger_δ : larger.δ ≤ 1 / 2 ^ 71 :=
  par_δ _ rfl (C := 16869810000) (by norm_num) (by norm_num [larger]) (by norm_num [larger, Nat.factorial])
end LatticeFold
