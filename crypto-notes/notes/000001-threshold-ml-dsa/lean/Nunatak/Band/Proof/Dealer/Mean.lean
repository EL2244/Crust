import Common.Regularity.Proof.FineMean
import Common.Regularity.Proof.Few
import Nunatak.Band.Proof.Dealer.Env
/-! # The mean of the dealer's bound over a uniform matrix

The bound on the dealer's view is the Fourier sum with the envelopes `psiDY` and `psiDW`. Its mean over a uniform matrix is
at most `2^-305`. The term for five slots carries the bound. The terms for two to four slots use the large coefficients of
the nonzero elements that live in few slots. -/
noncomputable section
set_option exponentiation.threshold 1000
namespace Nunatak.Band.Dealer
open Classical Finset Real Common Common.Regularity Common.Regularity.Num
open scoped BigOperators

/-! ## The envelopes are shapes -/

theorem phiDY_range (n : ℕ) : 0 ≤ phiDY n ∧ phiDY n ≤ 1 := by
  unfold phiDY
  split_ifs with h0 h1 h2 h161 h16
  · norm_num
  · norm_num
  · norm_num
  · have n3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have : (2.547 : ℝ) / n ≤ 2.547 / 3 := by gcongr
    exact ⟨by positivity, by linarith⟩
  · have : (162 : ℝ) ≤ n := by exact_mod_cast (show 162 ≤ n by omega)
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  · have : (16385 : ℝ) ≤ n := by exact_mod_cast (show 16385 ≤ n by omega)
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

theorem phiDW_range (n : ℕ) : 0 ≤ phiDW n ∧ phiDW n ≤ 1 := by
  unfold phiDW
  split_ifs with h56 h16
  · norm_num
  · have : (57 : ℝ) ≤ n := by exact_mod_cast (show 57 ≤ n by omega)
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  · have : (16385 : ℝ) ≤ n := by exact_mod_cast (show 16385 ≤ n by omega)
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

theorem shapeDY : Shape psiDY := ⟨by simp [psiDY, phiDY], fun x => phiDY_range _⟩
theorem shapeDW : Shape psiDW := ⟨by simp [psiDW, phiDW], fun x => phiDW_range _⟩

theorem bound_nonneg (A : Mat) : 0 ≤ bound psiDY psiDW A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => (shapeDW.2 _).1) (prod_nonneg fun _ _ => (shapeDY.2 _).1)

/-! ## The sums of powers -/

theorem phiDY_le_mid {n : ℕ} (h0 : 2 < n) (h1 : n ≤ 16384) : phiDY n ≤ 12.74 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold phiDY
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split_ifs with h161
  · have : (n : ℝ) ≤ 161 := by exact_mod_cast h161
    rw [le_div_iff₀ n0, add_mul, div_mul_cancel₀ _ n0.ne']
    linarith
  · exact le_rfl

theorem phiDY_far {n : ℕ} (h : 16384 < n) : phiDY n = 20.01 / n := by
  unfold phiDY
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem phiDW_mid {n : ℕ} (h0 : 56 < n) (h1 : n ≤ 16384) : phiDW n = 56.04 / n := by
  unfold phiDW
  rw [if_neg (by omega), if_pos h1]

theorem phiDW_far {n : ℕ} (h : 16384 < n) : phiDW n = 88.01 / n := by
  unfold phiDW
  rw [if_neg (by omega), if_neg (by omega)]

theorem powerDY_le (K m : ℕ) (hK : 2 ≤ K) (hK' : K ≤ 16384) : power psiDY (m + 2) ≤
    1 + 2 * (∑ n ∈ Ioc 0 K, phiDY n ^ (m + 2) + (12.74 / K) ^ m * 12.74 ^ 2 / K +
      (20.01 / (16384 : ℕ)) ^ m * 20.01 ^ 2 / (16384 : ℕ)) := by
  refine (sum_size_le q (fun n => phiDY n ^ (m + 2)) fun n => pow_nonneg (phiDY_range n).1 _).trans ?_
  rw [show q / 2 = 4190208 from rfl, show phiDY 0 = 1 by simp [phiDY], one_pow,
    ← sum_Ioc_consecutive _ (Nat.zero_le 16384) (show 16384 ≤ 4190208 by norm_num),
    ← sum_Ioc_consecutive _ (Nat.zero_le K) hK']
  gcongr
  · refine le_trans (sum_le_sum fun n hn => ?_) (tail_le (by norm_num) (by omega) hK' m)
    exact pow_le_pow_left₀ (phiDY_range n).1
      (phiDY_le_mid (by have := (mem_Ioc.1 hn).1; omega) (mem_Ioc.1 hn).2) _
  · refine le_trans (sum_le_sum fun n hn => ?_)
      (tail_le (by norm_num) (by norm_num) (show 16384 ≤ 4190208 by norm_num) m)
    rw [phiDY_far (mem_Ioc.1 hn).1]

theorem powerDW_le (K m : ℕ) (hK : 56 ≤ K) (hK' : K ≤ 16384) : power psiDW (m + 2) ≤
    1 + 2 * (∑ n ∈ Ioc 0 K, phiDW n ^ (m + 2) + (56.04 / K) ^ m * 56.04 ^ 2 / K +
      (88.01 / (16384 : ℕ)) ^ m * 88.01 ^ 2 / (16384 : ℕ)) := by
  refine (sum_size_le q (fun n => phiDW n ^ (m + 2)) fun n => pow_nonneg (phiDW_range n).1 _).trans ?_
  rw [show q / 2 = 4190208 from rfl, show phiDW 0 = 1 by simp [phiDW], one_pow,
    ← sum_Ioc_consecutive _ (Nat.zero_le 16384) (show 16384 ≤ 4190208 by norm_num),
    ← sum_Ioc_consecutive _ (Nat.zero_le K) hK']
  gcongr
  · refine le_trans (sum_le_sum fun n hn => ?_) (tail_le (by norm_num) (by omega) hK' m)
    rw [phiDW_mid (by have := (mem_Ioc.1 hn).1; omega) (mem_Ioc.1 hn).2]
  · refine le_trans (sum_le_sum fun n hn => ?_)
      (tail_le (by norm_num) (by norm_num) (show 16384 ≤ 4190208 by norm_num) m)
    rw [phiDW_far (mem_Ioc.1 hn).1]

/-! ## The sums of powers, computed -/

theorem powersDY : (power psiDY 128 ≤ 1.14 ∧ power psiDY 85 ≤ 1.34 ∧ power psiDY 64 ≤ 1.54 ∧ power psiDY 51 ≤ 1.74) ∧
    (power psiDY 32 ≤ 2.27 ∧ power psiDY 8 ≤ 4.9 ∧ power psiDY 2 ≤ 21.5) := by
  refine ⟨⟨(powerDY_le 16 126 (by norm_num) (by norm_num)).trans ?_, (powerDY_le 16 83 (by norm_num) (by norm_num)).trans ?_,
    (powerDY_le 16 62 (by norm_num) (by norm_num)).trans ?_, (powerDY_le 16 49 (by norm_num) (by norm_num)).trans ?_⟩,
    ⟨(powerDY_le 32 30 (by norm_num) (by norm_num)).trans ?_, (powerDY_le 32 6 (by norm_num) (by norm_num)).trans ?_,
    (powerDY_le 32 0 (by norm_num) (by norm_num)).trans ?_⟩⟩
  all_goals
    simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, phiDY]
    norm_num

theorem powersDW : (power psiDW 128 ≤ 113.3 ∧ power psiDW 85 ≤ 113.7 ∧ power psiDW 64 ≤ 114.1 ∧ power psiDW 51 ≤ 114.5) ∧
    (power psiDW 32 ≤ 115.8 ∧ power psiDW 8 ≤ 136.2 ∧ power psiDW 2 ≤ 226) := by
  refine ⟨⟨(powerDW_le 64 126 (by norm_num) (by norm_num)).trans ?_, (powerDW_le 64 83 (by norm_num) (by norm_num)).trans ?_,
    (powerDW_le 64 62 (by norm_num) (by norm_num)).trans ?_, (powerDW_le 80 49 (by norm_num) (by norm_num)).trans ?_⟩,
    ⟨(powerDW_le 80 30 (by norm_num) (by norm_num)).trans ?_, (powerDW_le 80 6 (by norm_num) (by norm_num)).trans ?_,
    (powerDW_le 64 0 (by norm_num) (by norm_num)).trans ?_⟩⟩
  all_goals
    simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, phiDW]
    norm_num

/-! ## The sums of the envelopes -/

/-- The sum of `1/n` over `(k, K]` is at most `log K - log k`, since each term is at most the logarithm of `n/(n - 1)`. -/
theorem sum_inv_le_log {k K : ℕ} (hk : 0 < k) (h : k ≤ K) : ∑ n ∈ Ioc k K, (n : ℝ)⁻¹ ≤ log K - log k := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ K hkK ih =>
    rw [sum_Ioc_succ_top hkK]
    have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have h1 : (0 : ℝ) < K + 1 := by linarith
    have step := Real.log_le_sub_one_of_pos (show (0 : ℝ) < K / (K + 1) by positivity)
    rw [Real.log_div hK.ne' h1.ne'] at step
    have e : (K : ℝ) / (K + 1) - 1 = -((K : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [e] at step
    push_cast
    linarith

theorem log_two_pow (k : ℕ) : log ((2 ^ k : ℕ) : ℝ) = k * log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- The sum of `1/n` over two powers of two. -/
theorem sum_inv_pow_two {a b : ℕ} (h : a ≤ b) : ∑ n ∈ Ioc (2 ^ a : ℕ) (2 ^ b), (n : ℝ)⁻¹ ≤ (b - a : ℕ) * log 2 := by
  refine (sum_inv_le_log (by positivity) (Nat.pow_le_pow_right (by norm_num) h)).trans (le_of_eq ?_)
  rw [log_two_pow, log_two_pow, Nat.cast_sub h]
  ring

theorem powerDY_one : power psiDY 1 ≤ 388 := by
  refine (sum_size_le q (fun n => phiDY n ^ 1) fun n => pow_nonneg (phiDY_range n).1 _).trans ?_
  simp only [pow_one]
  rw [show q / 2 = 4190208 from rfl, show phiDY 0 = 1 by simp [phiDY],
    ← sum_Ioc_consecutive _ (show 0 ≤ 16384 by norm_num) (show 16384 ≤ 4190208 by norm_num),
    ← sum_Ioc_consecutive _ (show 0 ≤ 128 by norm_num) (show 128 ≤ 16384 by norm_num),
    ← sum_Ioc_consecutive _ (show 0 ≤ 2 by norm_num) (show 2 ≤ 128 by norm_num)]
  have s1 : ∑ n ∈ Ioc 0 2, phiDY n = 0.9792 + 0.92 := by
    simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, phiDY]; norm_num
  have s2 : ∑ n ∈ Ioc 2 128, phiDY n ≤ 2.547 * (6 * log 2) + 0.0631 * 126 := by
    have e : ∀ n ∈ Ioc 2 128, phiDY n = 2.547 * (n : ℝ)⁻¹ + 0.0631 := fun n hn => by
      have := mem_Ioc.1 hn
      unfold phiDY
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), div_eq_mul_inv]
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have l := sum_inv_pow_two (a := 1) (b := 7) (by norm_num)
    norm_num at l ⊢
    linarith
  have s3 : ∑ n ∈ Ioc 128 16384, phiDY n ≤ 12.74 * (7 * log 2) := by
    refine (sum_le_sum fun n hn => phiDY_le_mid (by have := (mem_Ioc.1 hn).1; omega) (mem_Ioc.1 hn).2).trans ?_
    simp only [div_eq_mul_inv]
    rw [← mul_sum]
    have l := sum_inv_pow_two (a := 7) (b := 14) (by norm_num)
    norm_num at l ⊢
    linarith
  have s4 : ∑ n ∈ Ioc 16384 4190208, phiDY n ≤ 20.01 * (8 * log 2) := by
    rw [sum_congr rfl fun n hn => phiDY_far (mem_Ioc.1 hn).1]
    simp only [div_eq_mul_inv]
    rw [← mul_sum]
    have l := (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (show 4190208 ≤ 2 ^ 22 by norm_num))
      (f := fun n : ℕ => (n : ℝ)⁻¹) fun n _ _ => inv_nonneg.2 (Nat.cast_nonneg n)).trans (sum_inv_pow_two (a := 14) (b := 22) (by norm_num))
    norm_num at l ⊢
    linarith
  have l2 := log_two_lt_d9
  have l0 := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  rw [s1]
  nlinarith

theorem powerDW_one : power psiDW 1 ≤ 1727 := by
  refine (sum_size_le q (fun n => phiDW n ^ 1) fun n => pow_nonneg (phiDW_range n).1 _).trans ?_
  simp only [pow_one]
  rw [show q / 2 = 4190208 from rfl, show phiDW 0 = 1 by simp [phiDW],
    ← sum_Ioc_consecutive _ (show 0 ≤ 16384 by norm_num) (show 16384 ≤ 4190208 by norm_num),
    ← sum_Ioc_consecutive _ (show 0 ≤ 64 by norm_num) (show 64 ≤ 16384 by norm_num)]
  have s1 : ∑ n ∈ Ioc 0 64, phiDW n ≤ 64 := by
    refine (sum_le_card_nsmul _ _ 1 fun n _ => (phiDW_range n).2).trans (le_of_eq ?_)
    rw [Nat.card_Ioc]; norm_num
  have s2 : ∑ n ∈ Ioc 64 16384, phiDW n ≤ 56.04 * (8 * log 2) := by
    rw [sum_congr rfl fun n hn => phiDW_mid (by have := (mem_Ioc.1 hn).1; omega) (mem_Ioc.1 hn).2]
    simp only [div_eq_mul_inv]
    rw [← mul_sum]
    have l := sum_inv_pow_two (a := 6) (b := 14) (by norm_num)
    norm_num at l ⊢
    linarith
  have s3 : ∑ n ∈ Ioc 16384 4190208, phiDW n ≤ 88.01 * (8 * log 2) := by
    rw [sum_congr rfl fun n hn => phiDW_far (mem_Ioc.1 hn).1]
    simp only [div_eq_mul_inv]
    rw [← mul_sum]
    have l := (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (show 4190208 ≤ 2 ^ 22 by norm_num))
      (f := fun n : ℕ => (n : ℝ)⁻¹) fun n _ _ => inv_nonneg.2 (Nat.cast_nonneg n)).trans (sum_inv_pow_two (a := 14) (b := 22) (by norm_num))
    norm_num at l ⊢
    linarith
  have l2 := log_two_lt_d9
  nlinarith

/-! ## The bound for each number of slots -/

open Common.Regularity.Slots
attribute [local irreducible] ideal slots total power

theorem phiDW_le_from {r n : ℕ} (h0 : 56 < r) (h1 : r ≤ 10000) (h : r ≤ n) : phiDW n ≤ 56.04 / r := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn : (r : ℝ) ≤ n := by exact_mod_cast h
  unfold phiDW
  rw [if_neg (by omega)]
  split_ifs with h2
  · gcongr
  · have n1 : (16384 : ℝ) ≤ n := by exact_mod_cast (show 16384 ≤ n by omega)
    have r1 : (r : ℝ) ≤ 10000 := by exact_mod_cast h1
    have a : (88.01 : ℝ) / n ≤ 88.01 / 16384 := by gcongr
    have b : (56.04 : ℝ) / 10000 ≤ 56.04 / r := by gcongr
    norm_num at a b ⊢
    linarith

theorem totalDY_le {J : Finset (Fin 256)} {s m : ℕ} (hJ : #J = s) (hm : 0 < m) (hms : m * s ≤ 256) {y : ℝ}
    (hy : power psiDY m ≤ y) : total psiDY J ≤ y ^ s :=
  (blocks psiDY J m shapeDY hm (hJ ▸ hms)).trans (hJ ▸ pow_le_pow_left₀ (power_nonneg shapeDY m) hy _)

theorem fewD_le {J : Finset (Fin 256)} {s : ℕ} {y T : ℝ} (hy : total psiDY J ≤ y) (T1 : 1 ≤ T)
    (hT : total psiDW J ≤ T) :
    (total psiDY J / q ^ s) ^ 5 * (total psiDW J ^ 6 - 1) ≤ (y / q ^ s) ^ 5 * (T ^ 6 - 1) := by
  have y0 := total_nonneg shapeDY J
  have f0 := total_nonneg shapeDW J
  have p : 0 ≤ T ^ 6 - 1 := sub_nonneg.2 (one_le_pow₀ T1)
  generalize total psiDY J = a at *
  generalize total psiDW J = b at *
  calc (a / q ^ s) ^ 5 * (b ^ 6 - 1) ≤ (a / q ^ s) ^ 5 * (T ^ 6 - 1) := by gcongr
    _ ≤ _ := by gcongr

theorem largeD_le {s r b m : ℕ} (large : Large s r b) (h0 : 56 < r) (h1 : r ≤ 10000) {c δ w : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : 56.04 / (r : ℝ) ≤ δ * c) (hm : 0 < m)
    (hms : m * s ≤ 256) (hw : power psiDW m ≤ w) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psiDW J ≤ 1 + δ ^ b * (w + q * c ^ m) ^ s := by
  have p0 := power_nonneg shapeDW m
  refine (Fine.total_le_large shapeDW large (by omega) c0 c1 δ0 δ1
    (fun x hx => (phiDW_le_from h0 h1 hx).trans hδ) hm hms hJ).trans ?_
  generalize power psiDW m = p at *
  gcongr

theorem manyD_le {J : Finset (Fin 256)} {m : ℕ} (hm : 0 < m) (hms : m * #J ≤ 256) {y w : ℝ}
    (hy : power psiDY m ≤ y) (hw : power psiDW m ≤ w) :
    (total psiDY J / q ^ #J) ^ 5 * (total psiDW J ^ 6 - 1) ≤ (y ^ 5 * w ^ 6 / q ^ 5) ^ #J := by
  have y0 := total_nonneg shapeDY J
  have f0 := total_nonneg shapeDW J
  have a := totalDY_le rfl hm hms hy
  have b := (blocks psiDW J m shapeDW hm hms).trans (pow_le_pow_left₀ (power_nonneg shapeDW m) hw _)
  generalize total psiDY J = u at *
  generalize total psiDW J = v at *
  have y1 := y0.trans a
  calc (u / q ^ #J) ^ 5 * (v ^ 6 - 1) ≤ (u / q ^ #J) ^ 5 * v ^ 6 := by gcongr; linarith
    _ ≤ (y ^ #J / q ^ #J) ^ 5 * (w ^ #J) ^ 6 := by gcongr
    _ = _ := by
      generalize (q : ℝ) = Q
      simp only [div_pow, mul_pow, ← pow_mul, mul_comm #J]
      ring

/-- The factor for the level of s slots, when s is five or more. -/
def factorD (s : ℕ) : ℝ := if s = 5 then 1.74 ^ 5 * 114.5 ^ 6 / q ^ 5 else if s ≤ 8 then 2.27 ^ 5 * 115.8 ^ 6 / q ^ 5
  else if s ≤ 32 then 4.9 ^ 5 * 136.2 ^ 6 / q ^ 5 else if s ≤ 128 then 21.5 ^ 5 * 226 ^ 6 / q ^ 5
  else 388 ^ 5 * 1727 ^ 6 / q ^ 5
/-- The bound on the frequencies that live in one set of s slots. -/
def levelD (s : ℕ) : ℝ := if s = 0 then 0 else if s = 1 then 1 / 2 ^ 700 else if s = 2 then 1 / 2 ^ 350
  else if s = 3 then 1 / 2 ^ 384 else if s = 4 then 1 / 2 ^ 438 else factorD s ^ s

theorem levelD_le (J : Finset (Fin 256)) (hJ : J.Nonempty) :
    (total psiDY J / q ^ #J) ^ 5 * (total psiDW J ^ 6 - 1) ≤ levelD #J := by
  obtain ⟨⟨y128, y85, y64, y51⟩, y32, y8, y2⟩ := powersDY
  obtain ⟨⟨w128, w85, w64, w51⟩, w32, w8, w2⟩ := powersDW
  have y1 := powerDY_one
  have w1 := powerDW_one
  have hs : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
  rw [levelD, if_neg hJ.card_pos.ne']
  split_ifs with c1 c2 c3 c4
  · have hy := totalDY_le c1 (by norm_num) (by norm_num) y128
    obtain ⟨i, rfl⟩ := card_eq_one.1 c1
    have hT := oneSlot psiDW 0.028 i shapeDW fun x hx =>
      (phiDW_le_from (r := 2047) (by norm_num) (by norm_num) hx).trans (by norm_num)
    refine (fewD_le hy (le_add_of_nonneg_right (by positivity)) hT).trans ?_
    rw [card_singleton]
    norm_num [q]
  · refine (fewD_le (totalDY_le c2 (by norm_num) (by norm_num) y128) (le_add_of_nonneg_right (by positivity))
      (largeD_le fewSlots.1 (c := 7 / 8) (δ := 0.049) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w128 c2)).trans ?_
    rw [c2]
    norm_num [q]
  · refine (fewD_le (totalDY_le c3 (by norm_num) (by norm_num) y85) (le_add_of_nonneg_right (by positivity))
      (largeD_le fewSlots.2.1 (c := 4 / 5) (δ := 0.0125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w85 c3)).trans ?_
    rw [c3]
    norm_num [q]
  · refine (fewD_le (totalDY_le c4 (by norm_num) (by norm_num) y64) (le_add_of_nonneg_right (by positivity))
      (largeD_le fewSlots.2.2 (c := 3 / 4) (δ := 0.0971) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w64 c4)).trans ?_
    rw [c4]
    norm_num [q]
  · unfold factorD
    split_ifs with c5
    · exact manyD_le (m := 51) (by norm_num) (by omega) y51 w51
    · exact manyD_le (m := 32) (by norm_num) (by omega) y32 w32
    · exact manyD_le (m := 8) (by norm_num) (by omega) y8 w8
    · exact manyD_le (m := 2) (by norm_num) (by omega) y2 w2
    · exact manyD_le (m := 1) (by norm_num) (by omega) y1 w1

theorem termD_le {s : ℕ} (h6 : 6 ≤ s) (h : s ≤ 256) : Nat.choose 256 s * levelD s ≤ (1 / 2 ^ 350 : ℝ) := by
  rw [levelD, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), factorD,
    if_neg (by omega)]
  split_ifs with h8 h32 h128
  · exact (choose_mul_le h6 (by positivity) (by norm_num [q]) le_rfl).trans (by norm_num [q])
  · exact (choose_mul_le (show 9 ≤ s by omega) (by positivity) (by norm_num [q]) le_rfl).trans (by norm_num [q])
  · exact (choose_mul_le (show 33 ≤ s by omega) (by positivity) (by norm_num [q]) le_rfl).trans (by norm_num [q])
  · have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    exact (mul_le_mul c (pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 129 ≤ s by omega))
      (by positivity) (by positivity)).trans (by norm_num [q])

/-- **The mean of the dealer's bound.** Over a uniform matrix, the Fourier sum with the dealer's envelopes has mean at most
`2^-305`. -/
theorem meanDealer : 𝔼 A, bound psiDY psiDW A ≤ 1 / 2 ^ 305 := by
  refine (Fine.mean_le shapeDY shapeDW (B := levelD) (by simp [levelD]) levelD_le).trans ?_
  have rest := sum_le_card_nsmul (Ioc 5 256) _ _ fun s hs => termD_le (mem_Ioc.1 hs).1 (mem_Ioc.1 hs).2
  have c (s : ℕ) : (Nat.choose 256 s : ℝ) ≤ 256 ^ s := by exact_mod_cast Nat.choose_le_pow 256 s
  have c2 : (Nat.choose 256 2 : ℝ) = 32640 := by exact_mod_cast (by decide +kernel : Nat.choose 256 2 = 32640)
  have c3 : (Nat.choose 256 3 : ℝ) = 2763520 := by exact_mod_cast (by decide +kernel : Nat.choose 256 3 = 2763520)
  have c5 : (Nat.choose 256 5 : ℝ) = 8809549056 := by
    exact_mod_cast (by decide +kernel : Nat.choose 256 5 = 8809549056)
  have split : ∑ s ∈ Icc 2 256, Nat.choose 256 s * levelD s = Nat.choose 256 2 * levelD 2 +
      Nat.choose 256 3 * levelD 3 + Nat.choose 256 4 * levelD 4 + Nat.choose 256 5 * levelD 5 +
      ∑ s ∈ Ioc 5 256, Nat.choose 256 s * levelD s := by
    rw [← add_sum_Ioc_eq_sum_Icc (by norm_num), ← sum_Ioc_consecutive _ (show 2 ≤ 5 by norm_num) (by norm_num),
      sum_Ioc_succ_top (show 2 ≤ 4 by norm_num), sum_Ioc_succ_top (show 2 ≤ 3 by norm_num),
      sum_Ioc_succ_top le_rfl, Ioc_self, sum_empty]
    ring
  have e1 : levelD 1 = 1 / 2 ^ 700 := by simp [levelD]
  have e2 : levelD 2 = 1 / 2 ^ 350 := by simp [levelD]
  have e3 : levelD 3 = 1 / 2 ^ 384 := by simp [levelD]
  have e4 : levelD 4 = 1 / 2 ^ 438 := by simp [levelD]
  have e5 : levelD 5 = (1.74 ^ 5 * 114.5 ^ 6 / q ^ 5) ^ 5 := by simp [levelD, factorD]
  rw [split, e1, e2, e3, e4, e5, c2, c3, c5]
  refine (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl)
    (mul_le_mul_of_nonneg_right (c 4) (by positivity))) le_rfl) rest)).trans ?_
  rw [Nat.card_Ioc]
  norm_num [q]

end Nunatak.Band.Dealer
