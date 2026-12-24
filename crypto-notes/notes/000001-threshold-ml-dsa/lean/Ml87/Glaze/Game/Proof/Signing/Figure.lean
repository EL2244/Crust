import Ml87.Glaze.Game.Proof.Signing.Plan
-- A copy of `Glaze.Game.Proof.Signing.Figure` at the constants of ML-DSA-87.
/-! # The gain of a block, in numbers -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.KeyOnly JointTest Classical Real
open scoped ENNReal

/-- A lower bound on `e^(-level/1000)`, in millionths. -/
def floorOf (ρ : Row) : ℚ := (⌊(9990004998 / 10000000000 : ℚ) ^ ρ.level * 10 ^ 6⌋ : ℚ) / 10 ^ 6
theorem rows_gain : ∀ ρ ∈ rows, 1 / 1000 ≤ floorOf ρ ∧ (0 < ρ.K ∧ ρ.T' ≤ 25) ∧
    (65 / 100 : ℚ) ≤ 969 / 980 * (1 - (1 - 98 / 100 * floorOf ρ) ^ ρ.K) := by decide +kernel
theorem floor_le (ρ : Row) : (floorOf ρ : ℝ) ≤ exp (-(ρ.level / 1000)) := by
  have one : (9990004998 / 10000000000 : ℝ) ≤ exp (-(1 / 1000)) := by
    have := (abs_le.1 (exp_bound (x := -(1 / 1000)) (by norm_num [abs_of_pos]) (n := 4) (by norm_num))).1
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at this ⊢
    linarith
  have a : floorOf ρ ≤ (9990004998 / 10000000000 : ℚ) ^ ρ.level := by
    rw [floorOf, div_le_iff₀ (by norm_num)]; exact Int.floor_le _
  have b : (floorOf ρ : ℝ) ≤ (9990004998 / 10000000000 : ℝ) ^ ρ.level := by simpa using (Rat.cast_le (K := ℝ)).2 a
  refine b.trans ((pow_le_pow_left₀ (by norm_num) one _).trans_eq ?_)
  rw [← exp_nat_mul]; congr 1; ring
theorem exp_level_le (ρ : Row) : exp (-(ρ.level / 1000)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
theorem le_exp_level {ρ : Row} (h : ρ ∈ rows) : 1 / 1000 ≤ exp (-(ρ.level / 1000)) := by
  have := (Rat.cast_le (K := ℝ)).2 (rows_gain ρ h).1
  push_cast at this
  exact this.trans (floor_le ρ)
theorem le_gain {ρ : Row} (h : ρ ∈ rows) (K : ℕ) (hK : ρ.K ≤ K) : 0.65 ≤ ρ.gain K := by
  obtain ⟨-, -, c⟩ := rows_gain ρ h
  have c' : (65 / 100 : ℝ) ≤ 969 / 980 * (1 - (1 - 98 / 100 * floorOf ρ) ^ ρ.K) := by
    have := (Rat.cast_le (K := ℝ)).2 c; push_cast at this; exact this
  have := pow_le_pow_left₀ (a := 1 - 0.98 * exp (-(ρ.level / 1000))) (b := 1 - 98 / 100 * floorOf ρ)
    (by linarith [exp_level_le ρ]) (by linarith [floor_le ρ]) ρ.K
  replace this := (pow_le_pow_of_le_one (by linarith [exp_level_le ρ]) (by linarith [exp_pos (-(ρ.level / 1000) : ℝ)]) hK).trans this
  unfold Row.gain; norm_num at c' this ⊢; linarith

theorem miss_le {Γ : Setting} (J : Job Γ) (row : Γ.Δ.OnRows) (long : (Γ.row J.S.card).K ≤ Γ.ρ.K) (x) (hx : 0.6 ≤ formatShare J.S x.1 x.2) : J.miss x ≤ .ofReal (0.62 ^ J.B) := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  refine pow_le_pow_left' (tsub_le_iff_right.2 ?_) _
  have := le_gain (row _) _ long
  have p : 0.38 ≤ (Γ.row J.S.card).gain Γ.ρ.K * (formatShare J.S x.1 x.2 - 0.011) := by nlinarith
  rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]
  exact ENNReal.one_le_ofReal.2 (by linarith)
theorem blockFigure : BlockFigure := ⟨fun _ => le_gain, fun Γ J row long => ⟨miss_le J row long, fun ε ε0 few => by
  have main : J.misses ≤ ε + 0.62 ^ J.B + 2⁻¹ ^ 23 := by
    refine add_le_add_left ?_ _
    rw [add_comm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_le_add_bad _ (g' := fun _ => .ofReal (0.62 ^ J.B))
      (B := fun x => formatShare J.S x.1 x.2 < 0.6) (fun _ => pow_le_one' tsub_le_self _) fun x _ hx => ?_).trans ?_)
    · have := miss_le J row long x (by linarith [not_lt.1 hx])
      exact this
    · rw [mean_const, ENNReal.ofReal_add (by positivity) ε0]
      exact add_le_add_right few _
  refine ⟨main, fun B => main.trans ?_⟩
  have := pow_le_pow_of_le_one (a := (0.62 : ℝ)) (by norm_num) (by norm_num) B
  have : (0.62 : ℝ) ^ 32 + 2⁻¹ ^ 23 ≤ 2⁻¹ ^ 21 := by norm_num
  linarith⟩⟩

end Glaze.Game.Signing
