import LargeTables.Proof.Signer.Verdict.Chance
import LargeTables.Proof.Signer.Late.Number
import MoulinTables.Proof.Coin.Tail

/-! # Lemma 3, and the premises on the form -/
noncomputable section
namespace LargeTables.Signer
open Common Finset MoulinTables
open MoulinCores (Chal bits)

theorem verdict_of (h : CoinTail) : Verdict := by
  intro s x c _ hν at'
  refine ⟨numberLaw s x c, fun D => ?_⟩
  intro r rate θ ε b
  have g := Ends.gap_mem D
  have hr : rate = _ := Ends.rate_eq D
  refine ⟨⟨by rw [hr]; exact Real.exp_le_exp.2 (by linarith [g.2]), by rw [hr]; exact Real.exp_le_exp.2 (by linarith [g.1])⟩, ?_⟩
  have := Ends.chance h s x c hν D
  simp only [← mean_ind] at this
  simpa only [b, at', ← mean_ind, mean_bind', mean_pure', Set.mem_setOf_eq] using this

theorem verdict : Verdict := verdict_of coinTail

theorem large_wide : large.widest ≤ large.row.mostWide := Ends.widest_le.trans (show (0.01165 : ℝ) ≤ 0.0294 by norm_num)
theorem large_far (hf : FarEnd) (ν : Pair) (hν : ShortShift ν) :
    large.row.table.toOuterMeasure {x | logRatio large.row ν x < -large.row.farEnd large.widest} ≤ .ofReal (bits 166) := by
  have e₁ : large.row = .three := rfl
  have e₂ : large.widest = widest := rfl
  rw [e₂, e₁]; exact hf ν hν
theorem large_chance (s x : Pair) (r φ c D) : large.chance s x r φ c D ≤ 1 := MoulinCores.Threshold.chance_le_one _ _
theorem largeFine (hv : Verdict) (hf : FarEnd) : LargeFine := by
  refine Fine.mk large_wide ⟨fun _ _ => trivial, fun _ => trivial⟩ (large_far hf) fun s x r φ c D fit short => ?_
  exact ⟨large_chance s x r φ c D, (hv s x c fit short).2 D⟩

end LargeTables.Signer
