import Ml87.Nilas.Statement.Rows
import Ml87.Nilas.Proof.AtRows
-- A copy of `Nilas.Proof.Steps.Rows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The joint bounds at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Steps
open Common ShortLived ShortLived.Rows Nilas.Rows Finset Real

variable {w : Row} (hw : w ∈ rows) (T L n U : ℕ) (𝒜 : Adversary (rowParams w T) (stock L))
theorem lattice_nonneg : 0 ≤ lattice w T L n U 𝒜 :=
  sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
include hw
/-- The sum over Offers of a small term and the latticeAt terms. -/
theorem sum_row {x e : ℝ} (h : x ≤ e) :
    ∑ u ∈ range U, (x + latticeAt (rowParams w T) (stock L) w.widths (1 / 2 ^ 77) n U u 𝒜) ≤
      1.004 * lattice w T L n U 𝒜 + U * e :=
  sum_le _ _ _ fun u => by
    have := lattice_row hw T (World.rom.mlwe87 (toKey w.widths (toCore _ _ n U u 𝒜)))
      (stmsis_nonneg (toSis w.widths (toCore _ _ n U u 𝒜)))
    unfold latticeAt
    linarith
theorem handles_le : 0 ≤ handles (rowParams w T) U ∧ handles (rowParams w T) U ≤ U * 3964 := by
  have := cap_row hw T
  unfold handles
  exact ⟨by positivity, by gcongr; linarith⟩
omit hw

theorem atRows (hB : Bound) : AtRows := by
  intro w hw T L n q qS U m 𝒜 hA hN hU
  have b := hB _ _ _ _ _ n q qS U m _ 𝒜 (fit hw T) (stock_bounded L) hA
  have hm : m ≤ calls (rowParams w T) n q qS m (2 * L + 4) := by unfold calls; nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  simp only [classicalSide] at b
  set N := calls (rowParams w T) n q qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := handles_le hw T U
  have c1 := cap_row hw T
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm.trans hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : handles (rowParams w T) U ≤ 2 ^ 40 * 3964 := by linarith
  have e1 : (N * (2 * N + handles (rowParams w T) U) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 512 := by gcongr
  have e2 : (handles (rowParams w T) U * (N + handles (rowParams w T) U) / 2 ^ 384 : ℝ) ≤
      2 ^ 40 * 3964 * (2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 384 := by gcongr
  have e3 : ((rowParams w T).cap * (N + 4 * (rowParams w T).cap + 8 * m + 4) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (3963 * (2 ^ 128 + 4 * 3963 + 8 * 2 ^ 128 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := sum_row hw T L n U 𝒜 e3
  rw [show outer w T L n 𝒜 m = outside (rowParams w T) (stock L) n m 𝒜 from rfl]
  linarith

theorem atRowsQuantum (hB : BoundRules) (hM : Hop.RulesMeet) : AtRowsQuantum := by
  intro w hw T L n q d h qS U m N 𝒜 caps hA hN hd hU hN'
  have b := hB _ _ _ _ _ n qS U m _ 𝒜.shadow _ (fit hw T) (stock_bounded L) hA ((hM _ _ _ _ _).2 𝒜 q d h caps)
  have hm : m ≤ own (rowParams w T) n qS m (2 * L + 4) ∧ 40 ≤ own (rowParams w T) n qS m (2 * L + 4) := by
    unfold own; constructor <;> nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  simp only [rulesSide] at b
  set o := own (rowParams w T) n qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := handles_le hw T U
  set H := handles (rowParams w T) U
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have g1 := factor_le (d := d) hN
  have g2 := collide_le hN hd
  have g3 : (Rules.quantum q d h).hideX 1 o (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 3964 / 2 ^ 384)) :=
    (hideX_sq hN (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 o (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 o (H / 2 ^ 384) ≤ N * (U * 3964 / 2 ^ 384) :=
    (hideE_le hN (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 3964) / 2 ^ 512 := by gcongr
  have g6 : ((Rules.quantum q d h).under (fun k => max k 2) o).set 1 (4 * (rowParams w T).cap + 8 * m + 4) (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      rw [show max 1 2 = 2 from rfl]
      push_cast; linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (3963 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 3964 * (N * 3964) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have s := sum_row hw T L n U 𝒜.shadow g6
  have p := lattice_nonneg T L n U 𝒜.shadow
  refine b.trans ((add_le_add le_rfl (root_le (y := 1.004 * lattice w T L n U 𝒜.shadow + U * (2 * (1 / 2 ^ 361)) +
    N * (U * 3964 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 3964) / 2 ^ 512) (by linarith) (by positivity) g3')).trans ?_)
  rw [show outer w T L n 𝒜.shadow m = outside (rowParams w T) (stock L) n m 𝒜.shadow from rfl]
  linarith
end Nilas.Steps
