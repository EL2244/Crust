import Ml87.Nilas.Statement.Far
import Ml87.Nilas.Proof.UAll
import Ml87.Nilas.Proof.UFew
import Ml87.Nilas.Proof.LeakQuantum
-- A copy of `Nilas.Proof.Far` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The figures at the rows for each count of calls -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Far
open Common ShortLived ShortLived.Rows Nilas.Rows Finset Real

theorem small {c h N : ℝ} (c0 : 0 ≤ c) (h0 : 0 ≤ h) (hc : c ≤ N) (hh : h ≤ 2 ^ 40 * 3964) (hN : 2 ^ 64 ≤ N) :
    c * (2 * c + h) / 2 ^ 512 + h * (c + h) / 2 ^ 384 + 1 / 2 ^ 600 ≤ N ^ 2 / 2 ^ 510 + N / 2 ^ 330 := by
  have hN' : h ≤ N := by linarith
  have e1 : c * (2 * c + h) / 2 ^ 512 ≤ N * (2 * N + N) / 2 ^ 512 := by gcongr
  have e2 : h * (c + h) / 2 ^ 384 ≤ 2 ^ 40 * 3964 * (N + N) / 2 ^ 384 := by gcongr
  nlinarith [sq_nonneg N]
theorem set_small {cap c m : ℝ} (h0 : 0 ≤ cap) (c0 : 0 ≤ c) (m0 : 0 ≤ m) (h1 : cap ≤ 3963) (h2 : c ≤ 2 ^ 262) (h3 : m ≤ 2 ^ 256) :
    cap * (c + 4 * cap + 8 * m + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 700 :=
  calc _ ≤ (3963 * (2 ^ 262 + 4 * 3963 + 8 * 2 ^ 256 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
    _ ≤ _ := by norm_num
theorem le_calls (P : Params) (n q qS m k : ℕ) : m ≤ calls P n q qS m k := by
  unfold calls; nlinarith [Nat.zero_le (P.T * k), Nat.zero_le (m * k)]

theorem atRows : AtRows := by
  intro w hw T L n q qS U m N 𝒜 hA hc h64 hN hU
  have b := Steps.bound_all _ _ _ _ _ n q qS U m _ 𝒜 (fit hw T) (stock_bounded L) hA
  have hm := le_calls (rowParams w T) n q qS m (2 * L + 4)
  simp only [classicalSide] at b
  generalize calls (rowParams w T) n q qS m (2 * L + 4) = c at *
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  have c2 : (c : ℝ) ≤ N := by exact_mod_cast hc
  have c3 : (N : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : (m : ℝ) ≤ c := by exact_mod_cast hm
  have e := small (Nat.cast_nonneg c) h0 c2 (by linarith) (by exact_mod_cast h64)
  have s := Steps.sum_row hw T L n U 𝒜 (set_small (Nat.cast_nonneg _) (Nat.cast_nonneg c) (Nat.cast_nonneg m) (cap_row hw T)
    (by linarith) (by linarith))
  rw [show outer w T L n 𝒜 m = outside (rowParams w T) (stock L) n m 𝒜 from rfl, hashes]
  linarith

theorem leakAtRows : LeakAtRows := by
  intro w hw T L n q qS U m N 𝒜 hA hq hc h64 hN hU
  have b := Leak.bound_all _ _ _ _ _ n q qS U m _ 𝒜 (fit hw T) (stock_bounded L) hA hq
  have hm := le_calls (rowParams w T) n (q + Leak.extra (rowParams w T) qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4)
  simp only [Leak.classicalSide] at b
  generalize calls (rowParams w T) n (q + Leak.extra (rowParams w T) qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4) = c at *
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  have c2 : (c : ℝ) ≤ N := by exact_mod_cast hc
  have c3 : (N : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : (m : ℝ) ≤ c := by exact_mod_cast hm
  have e := small (Nat.cast_nonneg c) h0 c2 (by linarith) (by exact_mod_cast h64)
  have s := Leak.sum_rowL hw T L n U 𝒜 (set_small (Nat.cast_nonneg _) (Nat.cast_nonneg c) (Nat.cast_nonneg m) (cap_row hw T)
    (by linarith) (by linarith))
  rw [hashes]
  linarith

theorem atRowsFew : AtRowsFew := by
  intro w hw T L n R q qS V m N 𝒜 hA hc h64 hN hU
  have b := U.Dropped.boundFew_of U.bound_all _ _ _ _ _ _ n R q qS V m _ 𝒜 (fit hw T) (U.splits_row hw T) (stock_bounded L) hA
  have hm := le_calls (rowParams w T) n q qS m (2 * L + 4)
  simp only [U.classicalSide] at b
  generalize calls (rowParams w T) n q qS m (2 * L + 4) = c at *
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T V
  have c0 : (rowParams w T).cap ≤ 3963 := cap_le w hw
  have c2 : (c : ℝ) ≤ N := by exact_mod_cast hc
  have c3 : (N : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN
  have c4 : (V : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c6 : (2 : ℝ) ^ 64 ≤ N := by exact_mod_cast h64
  have mc : ∀ k ≤ N, (Many.calls (signer (rowParams w T)) V c k : ℝ) ≤ 10 * N := fun k hk => by
    have : V * (6 * (rowParams w T).cap + 2) ≤ 2 ^ 40 * (6 * 3963 + 2) := Nat.mul_le_mul hU (by omega)
    have : Many.calls (signer (rowParams w T)) V c k ≤ 10 * N := by
      show c + V * (6 * (rowParams w T).cap + 2) + 8 * k + 4 ≤ _
      omega
    exact_mod_cast this
  have m1 := mc 0 (Nat.zero_le _)
  have m2 := mc m (hm.trans hc)
  have e := small (Nat.cast_nonneg c) h0 c2 (by linarith) c6
  have e3 : ((rowParams w T).cap * (2 * Many.calls (signer (rowParams w T)) V c 0 + 4 * (rowParams w T).cap + 4) *
      (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 700 := by
    have := set_small (c := 2 * Many.calls (signer (rowParams w T)) V c 0) (m := 0) (Nat.cast_nonneg _) (by positivity) le_rfl
      (cap_row hw T) (by linarith) (by positivity)
    simpa only [mul_zero, add_zero] using this
  have e4 : ((Many.calls (signer (rowParams w T)) V c m : ℝ) ^ 2 / 2 ^ 512) ≤ (10 * N) ^ 2 / 2 ^ 512 := by gcongr
  have s := U.lattices_le hw T L n R V (U.few R 𝒜) hU e3 (by positivity) e4 (by positivity)
  have n0 : (0 : ℝ) ≤ R * n := by positivity
  have e5 : (R * n : ℝ) * (1.01 / 2 ^ 150) ≤ R * n / 2 ^ 149 := by
    rw [div_eq_mul_one_div (R * n : ℝ)]; exact mul_le_mul_of_nonneg_left (by norm_num) n0
  have e6 : (n : ℝ) * (129 * (1 / 2 ^ 600 + (10 * N) ^ 2 / 2 ^ 512)) ≤ n * N ^ 2 / 2 ^ 498 := by
    rw [mul_div_assoc (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ (by linarith)
    rw [mul_pow]; linarith
  rw [show outer w T L n (U.few R 𝒜) m = outside (rowParams w T) (stock L) n m (U.few R 𝒜) from rfl, hashes]
  linarith
end Nilas.Far
