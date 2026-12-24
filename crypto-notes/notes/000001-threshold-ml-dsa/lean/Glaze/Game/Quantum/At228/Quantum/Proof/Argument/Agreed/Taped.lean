import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Plan
import Common.Tools.OracleTable
import Glaze.Game.Quantum.Proof.Argument.Agreed.Taped
/-! # Labels may be drawn before the run -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Feed)
end Glaze.Game.At228.Quantum.Argument.Agree
namespace Glaze.Game.At228.Quantum.Argument.Agree.Chance
export Glaze.Game.Quantum.Argument.Agree.Chance (mean_pop)
end Glaze.Game.At228.Quantum.Argument.Agree.Chance
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {Q α τ : Type} {R : Q → Type}

namespace Chance
variable (h : (x : Q) → τ → PMF (R x × τ))
variable (tell : (z : Apart Γ) → Prog Q R (Told z)) (φ : α → Prop → ℝ≥0∞)
/-- The mean of a value that does not read the tape. -/
def worth (p : Prog (Want Γ) Want.Ans α) (s : Feed) (T : τ) : ℝ≥0∞ := mean (lawWith h (p.serve (feed tell) s) T) fun r => φ r.1.1 r.1.2.early
theorem worth_ask (x : Want Γ) (k : x.Ans → Prog (Want Γ) Want.Ans α) (s T) :
    worth h tell φ (.ask x k) s T = mean (lawWith h (feed tell x s) T) fun r => worth h tell φ (k r.1.1) r.1.2 r.2 :=
  mean_lawWith_seq h _ (feed tell x s) _ T
theorem worth_tape (p : Prog (Want Γ) Want.Ans α) (n a e T) :
    worth h tell φ p ⟨[], a, e⟩ T = mean (Common.unif (Fin n → Dig)) fun ω => worth h tell φ p ⟨List.ofFn ω, a, e⟩ T := by
  induction p generalizing n a e T with
  | ret b => simp only [worth, Prog.serve, lawWith, Common.mean_pure, mean_const]
  | draw p k ih =>
    refine (Common.mean_bind ..).trans ((mean_congr _ fun b _ => ih b n a e T).trans ((mean_comm ..).trans ?_))
    exact mean_congr _ fun ω _ => (Common.mean_bind ..).symm
  | ask x k ih =>
    simp only [worth_ask]
    cases x with
    | apart z =>
      simp only [feed, mean_lawWith_map]
      exact (mean_congr _ fun r _ => ih r.1 n a e r.2).trans (mean_comm ..)
    | seed =>
      simp only [feed, mean_lawWith_map]
      exact mean_pop h n T (fun y l T => worth h tell φ (k y) ⟨l, a, e⟩ T) fun y j => ih y j a e T
    | node =>
      simp only [feed, mean_lawWith_map]
      exact mean_pop h n T (fun y l T => worth h tell φ (k y) ⟨l, insert y a, e ∨ y ∈ a⟩ T) fun y j => ih y j _ _ T
    | note r =>
      simp only [feed, mean_lawWith_pure]
      exact ih () n _ e T
theorem fed_eq (C cap) (𝒟 : User Γ) (ω E) : fed C cap 𝒟 ω E = (worth (ro toldLaw) call (fun a e => ind (E a.1 a.2 e))
    (Extract.simulated mark (kept ((ahead C cap).player 𝒟 ()) []) 𝒟.start) ⟨ω, ∅, False⟩ fun _ => none).toReal := by
  rw [fed, Env.pr_eq_mean]
  exact congrArg _ ((Common.mean_pure ..).trans (mean_lawWith_map ..))
end Chance
open Chance

theorem taped : Taped := by
  intro Γ C cap 𝒟 E n c all
  simp only [fed_eq] at all ⊢
  have pos : 0 ≤ c := ENNReal.toReal_nonneg.trans (all (List.replicate n 0) List.length_replicate)
  rw [worth_tape _ _ _ _ n]
  refine ENNReal.toReal_le_of_le_ofReal pos (mean_le _ fun ω _ => ?_)
  exact (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) pos).2 (all _ List.length_ofFn)

end Glaze.Game.At228.Quantum.Argument.Agree
