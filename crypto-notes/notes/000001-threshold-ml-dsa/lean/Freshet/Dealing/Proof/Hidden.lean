import Freshet.Dealing.Proof.Bad
import Freshet.Dealing.Proof.Clash
/-! # Hidden values are rare

`HiddenRare`: in the lazy run, a clash, or a read of a point named by a hidden value that the run never drew, happens
with chance at most `(qh + qm D)/q^17`, within the bound `2 (qh + qm perMove)/q^17` that `Proof.Bad` asks. The run raises
the potential `Clash.Ψ` by at most `1/q^17` at each call of an oracle and `D/q^17` at each other move (`Clash.run_bound`),
and the reads at the end meet the hidden clauses with chance at most the potential (`Clash.end_bound`). -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Clash
open scoped ENNReal

variable {G : Setting}

theorem hidden_mean (𝒜 : Adversary G) (qh qm : ℕ) (hc : AdvCounts 𝒜 qh qm) :
    mean (lawWith (RO G) (runEnd 𝒜) (fun _ => none)) (fun r => ind (hidBad r.1.1 r.1.2)) ≤
      qh * (1 / qq) + qm * (G.D * (1 / qq)) := by
  unfold runEnd lRunT
  erw [mean_lawWith_seq, lawWith_sample_seq, mean_bind]
  refine mean_le _ fun a _ => ?_
  have hr := run_bound 𝒜 qh qm hc.1 hc.2 a
  refine le_trans (mean_mono _ fun e he => ?_) hr.1
  erw [mean_lawWith_seq]
  refine le_trans (le_of_eq ?_) (end_bound e.1 e.2 (hr.2 e he))
  congr 1; funext r
  erw [mean_lawWith_pure]

/-- **Hidden values are rare.** -/
theorem hiddenRare : HiddenRare := by
  intro G fit 𝒜 qh qm hc
  have hK : 1 ≤ G.K := fit.1.2.2.2.1
  have hD : G.D ≤ G.perMove := by
    unfold Setting.perMove
    have h1 : G.D ≤ G.V + G.K * G.D + 8 := by nlinarith
    have h2 : 1 ≤ (G.N + 8) * (G.Λ + 8) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hq : (0 : ℝ) < (Common.q : ℝ) ^ 17 := by positivity
  have hqq : qq ≠ 0 := by simp [qq]
  have hqt : qq ≠ ⊤ := by simp [qq]
  have hm := hidden_mean 𝒜 qh qm hc
  have hb : qh * (1 / qq) + qm * (G.D * (1 / qq)) = ((qh + qm * G.D : ℕ) : ℝ≥0∞) / qq := by
    simp only [div_eq_mul_inv, one_mul]; push_cast; ring
  rw [hb] at hm
  have hPr : (Env.random Point.law).Pr ((fun x => hidBad x.1 x.2) <$> runEnd 𝒜) =
      (mean (lawWith (RO G) (runEnd 𝒜) (fun _ => none)) (fun r => ind (hidBad r.1.1 r.1.2))).toReal := by
    simp only [Env.Pr, Env.law_random, lazy_eq_lawWith, ← mean_ind_true, mean_map]
    erw [mean_lawWith_map]
  rw [hPr]
  calc (mean (lawWith (RO G) (runEnd 𝒜) (fun _ => none)) (fun r => ind (hidBad r.1.1 r.1.2))).toReal
      ≤ (((qh + qm * G.D : ℕ) : ℝ≥0∞) / qq).toReal := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hqq) hm
    _ = ((qh + qm * G.D : ℕ) : ℝ) / (Common.q : ℝ) ^ 17 := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast]; simp [qq]
    _ ≤ 2 * ((qh + qm * G.perMove : ℕ) : ℝ) / (Common.q : ℝ) ^ 17 := by
        gcongr
        have : qh + qm * G.D ≤ qh + qm * G.perMove := by gcongr
        have h' : ((qh + qm * G.D : ℕ) : ℝ) ≤ ((qh + qm * G.perMove : ℕ) : ℝ) := by exact_mod_cast this
        have h0 : (0 : ℝ) ≤ ((qh + qm * G.perMove : ℕ) : ℝ) := by positivity
        linarith
end Freshet.Dealing
