import RobustTables.Witness.RateNumbers

/-! # Where the claims on the rate end

The first part reads the inequalities of the claims at the proved share 0.135 of admitted challenges. It is arithmetic on books and on numbers, and shows no run. The second part reads the drift at
large counts of attempts and calls. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Finset Firm
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile}

namespace Rows
/-- Books with `a` lists that end as `r` and `b` lists that end as `r'`, each with `n` positions. -/
def twoEnds (n a b : ℕ) (r r' : Ending p) : Books p :=
  let l : Listing p := ⟨∅, [], 0, List.replicate n ⟨0, 0, 0⟩⟩
  { lists := List.replicate a (l, 0, r) ++ List.replicate b (l, 0, r') }
theorem count_twoEnds (n a b : ℕ) (r r' : Ending p) (c) : (twoEnds n a b r r').count c = a * c n r + b * c n r' := by
  simp [twoEnds, Books.count, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate]
theorem length_twoEnds (n a b : ℕ) (r r' : Ending p) : (twoEnds n a b r r').lists.length = a + b := by simp [twoEnds]
theorem meanCount_pure (B : Books p) (c) : meanCount (PMF.pure B) c = c B := mean_pure ..
/-- The tags alone give a lower bound on the drift. -/
theorem drift_ge (X : Firm p) {ε : ℝ} (e : 0 ≤ ε) (h h' m : ℕ) : (h' + 17 * m) / 2 ^ 126 ≤ X.drift ε h h' m := by
  have b (x : ℝ) : 0 ≤ bits x := by unfold bits; positivity
  have t := Rows.bits_nat 127
  push_cast at t
  have a₁ : 0 ≤ (10 * (h' : ℝ) + 38 * m) * ε := by positivity
  have a₂ : (0 : ℝ) ≤ p.f * h' / Fintype.card X.F := by positivity
  have a₃ : 0 ≤ ((h' : ℝ) + 1) ^ 2 * bits 510 := mul_nonneg (by positivity) (b _)
  have a₄ : 0 ≤ (3 * (h' : ℝ) + 34 * m) * ε := by positivity
  have a₅ : 0 ≤ ((h : ℝ) + 2 ^ 16 * m + 1) * bits 335 := mul_nonneg (by positivity) (b _)
  have a₆ : ((h' : ℝ) + 17 * m) / 2 ^ 126 = 2 * ((h' + 17 * m) * bits 127) := by rw [t]; ring
  unfold drift slip
  linarith
end Rows
open Rows

/-- **With lists of six, books with no pass meet the claims at the proved share.** Books of `1000 k` lists, `589 k` with no pick and the others refused, meet the inequalities of `TestedPass`, `ListedAttempts` at
`s = 0`, `FewBlank` at the share 0.135 and `SkippedFew`, with no event, no stock and no drift. -/
theorem six_no_pass (k : ℕ) : let B : Books p := twoEnds 6 (589 * k) (411 * k) (.unpicked 0 0) .refused; let μ := PMF.pure B
    B.lists.length = 1000 * k ∧ B.count Ending.passed = 0 ∧
    ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.tested) ≤ meanCount μ (·.count Ending.passed) + ENNReal.ofReal 0.44 * meanCount μ (·.count Ending.skipped) ∧
    ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ meanCount μ (·.count Ending.skipped) ∧
    meanCount μ (·.count Ending.blank) ≤ ENNReal.ofReal ((6 : ℕ) * (1 - 0.135) ^ 16) * meanCount μ (·.lists.length) ∧
    B.count Ending.skipped ≤ 6 * B.count Ending.blank := by
  intro B μ
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  simp only [μ, meanCount_pure, B, count_twoEnds, length_twoEnds, Ending.tested, Ending.passed, Ending.skipped, Ending.spent, Ending.blank]
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
  all_goals
    simp only [← ENNReal.ofReal_natCast]
    first
    | rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    | rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    norm_num
    nlinarith
/-- **Full lists of at most five keep content at the proved share.** Among `L` lists of `n ≤ 5` positions with no event, let `P` pass, `G` have no pick and `R` be refused. A pass tests a position, a
refusal tests `n`, and a list with no pick skips at most `n`. With the other terms at zero the inequalities give `0.1 L ≤ P`. -/
theorem five_pass {n L P G R T S : ℝ} (n1 : 1 ≤ n) (n5 : n ≤ 5) (G0 : 0 ≤ G) (P0 : 0 ≤ P) (R0 : 0 ≤ R) (all : P + G + R = L) (tested : P + n * R ≤ T) (skipped : S ≤ n * G)
    (blank : G ≤ n * (1 - 0.135) ^ 16 * L) (rate : 0.56 * T ≤ P + 0.44 * S) : 0.1 * L ≤ P := by
  have y : (1 - 0.135 : ℝ) ^ 16 ≤ 0.0983 := by norm_num
  have L0 : 0 ≤ L := by linarith
  have g : G ≤ n * 0.0983 * L := blank.trans (by gcongr)
  have g5 : G ≤ 0.4915 * L := g.trans (by nlinarith)
  have a : n * (0.56 * L - G) ≤ P * (0.44 + 0.56 * n) := by nlinarith
  have b : n * (0.56 - 0.0983 * n) * L ≤ n * (0.56 * L - G) := by nlinarith
  have c : 0.1 * (0.44 + 0.56 * n) ≤ n * (0.56 - 0.0983 * n) := by nlinarith
  have := (mul_le_mul_of_nonneg_right c L0).trans (b.trans a)
  exact le_of_mul_le_mul_right (a := 0.44 + 0.56 * n) (by linarith) (by linarith)
/-- **With lists of three, the count zero meets the claim on signatures at the proved share.** Among `L` lists let `0.294 L` have no pick, and let the others pass at the first position. Then the count zero meets both parts
of the claim on signatures but for hints at each rate up to 0.56, beside the inequalities of `FewBlank` and `TestedPass`, at one audited attempt of 36 and 0.026 for noise. -/
theorem three_no_verified (r L : ℝ) (h1 : r ≤ 0.56) (hL : 0 ≤ L) : let G := 0.294 * L; let T := L - G; let S := 3 * G; let spent := T + S
    let tries := spent * 36 / 35
    G ≤ 3 * (1 - 0.135) ^ 16 * L ∧ 0.56 * T ≤ T + 0.44 * S ∧ r * T ≤ 0 + 0.026 * tries + (1 - r) * S ∧ r * spent ≤ 0 + 0.026 * tries + S := by
  intro G T S spent tries
  simp only [tries, spent, S, T, G]
  refine ⟨by norm_num; nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
/-- **A share of 0.3 would be enough at the net rate 0.503,** which needs 0.026 for noise and one audited of 36. For lists of up to 16 positions, lists with no pick then take less from each list. At a share of 0.2 fewer
than 0.56 of the lists have no pick, so that full lists cannot all end without a pass. -/
theorem share_enough (n : ℕ) (h : n ≤ 16) : (n : ℝ) * (1 - 0.3) ^ 16 * (0.503 + 0.497 * n) < 0.503 ∧ (n : ℝ) * (1 - 0.2) ^ 16 < 0.56 := by
  have : (n : ℝ) ≤ 16 := by exact_mod_cast h
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  constructor <;> norm_num <;> nlinarith

/-- **The drift over `L = 2^64` attempts.** At `2^80` calls of the oracles beside `H` it costs at least `2^18` passes. -/
theorem cap_numbers (X : Firm p) {ε : ℝ} (e : 0 ≤ ε) (h m : ℕ) : 2 ^ 18 ≤ ((2 ^ 64 : ℕ) : ℝ) * X.drift ε h (2 ^ 80) m := by
  have z := drift_ge X e h (2 ^ 80) m
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  generalize X.drift _ _ _ _ = D at z
  rw [div_le_iff₀ (by positivity)] at z
  norm_num at z ⊢; linarith
/-- **The end points.** The drift reaches the rate 0.56 from `h' + 17 m = 0.56 · 2^126` on, and twice the drift from half of this on. Counts under `L` then meet the claims on means. -/
theorem drift_void (X : Firm p) {ε : ℝ} (e : 0 ≤ ε) (h h' m : ℕ) : ((0.56 * 2 ^ 126 : ℝ) ≤ h' + 17 * m → 0.56 ≤ X.drift ε h h' m) ∧
    ((0.56 * 2 ^ 125 : ℝ) ≤ h' + 17 * m → 0.56 ≤ 2 * X.drift ε h h' m) := by
  have z := drift_ge X e h h' m
  rw [div_le_iff₀ (by positivity)] at z
  generalize X.drift ε h h' m = D at z ⊢
  generalize (h' : ℝ) + 17 * m = x at z ⊢
  constructor <;> intro c <;> norm_num at c z ⊢ <;> linarith

end RobustTables.Witness
