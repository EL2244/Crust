import RangeKeys.Statement.Hashed
import Common.Tools.Law
/-! # A solver that draws the functions has the mean advantage -/
noncomputable section
namespace RangeKeys.Hashed
open Common Classical Finset
open scoped BigOperators ENNReal
variable {Q α β T : Type} {R : Q → Type} [Fintype T] [Nonempty T] (E : Env Q R)

theorem toReal_mean_unif {g : T → ℝ≥0∞} (h : ∀ x, g x ≠ ⊤) : (mean (unif T) g).toReal = 𝔼 x, (g x).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun x _ => h x, Fintype.expect_eq_sum_div_card, ENNReal.toReal_natCast]
theorem pr_draw₂ (p : Prog Q R α) (p' : α → Prog Q R β) (f : T → α → β → Prog Q R Prop) :
    E.Pr (p >>= fun a => p' a >>= fun b => sample (unif T) >>= fun x => f x a b) =
      𝔼 x, E.Pr (p >>= fun a => p' a >>= f x a) := by
  simp only [Env.pr_eq_mean, mean_lawWith_seq, mean_lawWith_sample]
  rw [← toReal_mean_unif fun x => mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _]
  refine congrArg _ (Eq.trans ?_ (mean_comm _ _ _))
  refine mean_congr _ fun s _ => Eq.trans ?_ (mean_comm _ _ _)
  exact mean_congr _ fun r _ => mean_comm _ _ _
theorem pr_draw (p : Prog Q R α) (f : T → α → Prog Q R Prop) :
    E.Pr (p >>= fun a => sample (unif T) >>= fun x => f x a) = 𝔼 x, E.Pr (p >>= f x) := by
  simpa only [pure_bind] using pr_draw₂ E p (fun a => pure a) fun x _ b => f x b
variable {G : Setting} (c : Cut G)
theorem mlwe_drawn (χ : PMF Pair) (D : Pads c → World.rom.Distinguisher (Vec 6 Fq)) :
    World.rom.mlwe χ (fun a b => drawn c fun F => D F a b) = 𝔼 F, World.rom.mlwe χ (D F) := by
  simp only [World.mlwe, lwe, expect_sub_distrib]
  exact congrArg₂ _ (pr_draw₂ _ _ (fun _ => sample χ) fun F a s => D F a (image a.2 s))
    (pr_draw₂ _ _ (fun _ => sample (unif _)) fun F a b => D F a b)
theorem stmsis_drawn (S : Pads c → Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target) :
    World.rom.stmsis65 (fun a b => drawn c fun F => S F a b) = 𝔼 F, World.rom.stmsis65 (S F) := by
  simp only [World.stmsis, World.Pr, drawn]
  exact pr_draw₂ _ _ (fun _ => sample (unif _)) _
theorem msis_drawn (S : Pads c → Rho × Mat → World.rom.Prog (Vec 5 Fq × Vec 6 Fq)) :
    World.rom.msis65 (fun a => drawn c fun F => S F a) = 𝔼 F, World.rom.msis65 (S F) := by
  exact pr_draw World.rom.env World.rom.matrix fun F a => S F a >>= fun y => pure ((y.1, y.2) ≠ 0 ∧ a.2.app y.1 + y.2 = 0 ∧
    size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554)
theorem msisTerm_eq {B : Book G} {X : Full.Dealing G} (E) (𝒜 : Adversary B X) (m : ℕ) :
    (𝔼 F, if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜))) = msisTerm c E 𝒜 m := by
  unfold msisTerm; split
  · exact expect_const univ_nonempty _
  · exact (msis_drawn c _).symm
end RangeKeys.Hashed
