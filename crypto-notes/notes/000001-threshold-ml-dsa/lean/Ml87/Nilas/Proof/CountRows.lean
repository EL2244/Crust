import Ml87.Nilas.Statement.CountRows
import Ml87.Nilas.Proof.Steps.Rows
-- A copy of `Nilas.Proof.CountRows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Approvals counted at Answer at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Count
open Common ShortLived ShortLived.Rows Nilas.Rows Finset Real

theorem sum_sides {U c : ℕ} {k z e : ℝ} {f t : ℕ → ℕ → ℝ} (h : ∀ u i, f u i ≤ k * t u i + e) :
    ∑ u ∈ range U, (z + ∑ i ∈ range c, f u i) ≤ k * ∑ u ∈ range U, ∑ i ∈ range c, t u i + U * (z + c * e) := by
  refine (sum_le_sum fun u _ => add_le_add le_rfl (sum_le_sum fun i _ => h u i)).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  ring
variable {w : Row} (hw : w ∈ rows) (T L n U : ℕ) (𝒜 : Leak.Adversary (rowParams w T) (stock L))
theorem lattice_nonneg : 0 ≤ Count.lattice w T L n U 𝒜 :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
include hw in
/-- The sum over Offers of the one-signer sides, for a term `x ≤ e` of the set points. -/
theorem sum_row {x e μ : ℝ} (h : x ≤ e) :
    ∑ u ∈ range U, Answered.side (signer (rowParams w T)) w.widths (1 / 2 ^ 77) μ x (Leak.toCore _ _ n U u 𝒜) ≤
      1.004 * Count.lattice w T L n U 𝒜 + U * ((w.cap : ℝ) ^ 2 * μ + (w.cap + 1 : ℕ) * e) :=
  sum_sides fun u i => by
    have := lattice_row hw T (World.rom.mlwe87 (Answered.toKey w.widths (Answered.skip i (Leak.toCore _ _ n U u 𝒜))))
      (stmsis_nonneg (toSis w.widths (Answered.skip i (Leak.toCore _ _ n U u 𝒜))))
    unfold Answered.latticeAt
    linarith

theorem atRows_of (hB : Count.Bound) : Count.AtRows := by
  intro w hw T L n q₀ qS₀ U m 𝒜 hA hq hN hU
  have b := hB _ _ _ _ _ n q₀ qS₀ U m _ 𝒜 (fit hw T) (stock_bounded L) hA hq
  simp only [Count.classicalSide] at b
  generalize q₀ + Leak.extra (rowParams w T) qS₀ (2 * L + 4) = q at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ calls (rowParams w T) n q qS m (2 * L + 4) := by unfold calls; nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set N := calls (rowParams w T) n q qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  have c1 := cap_row hw T
  have c1' : (w.cap : ℝ) ≤ 3963 := c1
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm.trans hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : handles (rowParams w T) U ≤ 2 ^ 40 * 3964 := by linarith
  have c6 : ((w.cap + 1 : ℕ) : ℝ) ≤ 3964 := by push_cast; linarith
  have e1 : (N * (2 * N + handles (rowParams w T) U) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 512 := by gcongr
  have e2 : (handles (rowParams w T) U * (N + handles (rowParams w T) U) / 2 ^ 384 : ℝ) ≤
      2 ^ 40 * 3964 * (2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 384 := by gcongr
  have e3 : ((rowParams w T).cap * (N + 4 * (rowParams w T).cap + 8 * m + 6) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (3963 * (2 ^ 128 + 4 * 3963 + 8 * 2 ^ 128 + 6) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := sum_row hw T L n U 𝒜 (μ := 16 / 2 ^ 1000) e3
  have e4 : (U * ((w.cap : ℝ) ^ 2 * (16 / 2 ^ 1000) + (w.cap + 1 : ℕ) * (1 / 2 ^ 800)) : ℝ) ≤
      2 ^ 40 * (3963 ^ 2 * (16 / 2 ^ 1000) + 3964 * (1 / 2 ^ 800)) := by gcongr
  linarith
end Nilas.Count
