import Gyre.Party.Many.Proof.SeedDefs
/-! # The two games as means over their draws -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Function Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply opened Clash)
open scoped ENNReal
variable (p : Setup) (κ : Fixed) (K : ℕ) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool) (NG N : ℕ) (𝒜 : Adversary p)

theorem real_eq (M : Table → Machine) : Many.game p κ K M wide H E NG N 𝒜 = (mean (unif Table) fun g => mean (unif (Fin p.N → Seed)) fun ids =>
    mean (unif (Fin K → Seed)) fun links => mean (lawWith (fun x u => Env.closed.law (Many.answer κ K ids g (M g) links wide x u))
      (𝒜 (keys κ ids)) blank) fun r => ind (Wins κ H E ids (Party.oracles κ g) (M g).sharing (M g).log NG N r.1 r.2)).toReal := by
  unfold Many.game Env.Pr; rw [← mean_ind_true]
  simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
  refine congrArg _ (mean_congr _ fun g _ => mean_congr _ fun ids _ => mean_congr _ fun links _ => mean_congr _ fun ⟨⟨name, m, σ⟩, s⟩ _ => ?_)
  unfold Wins; dsimp only
  cases s.disk.find? fun x => ((M g).sharing x.held).name = name with
  | none => simp [Env.law_pure]
  | some h =>
    obtain ⟨P, e⟩ := accepts_pure H (.of (((M g).sharing h.held).rho, E ((M g).sharing h.held).rho) ((M g).sharing h.held).t) m σ
    simp only [e, pure_bind, Option.mem_def, Option.some.injEq, exists_eq_left', pure_true, closed_bind]
    simp only [Env.law_pure, PMF.pure_bind, mean_pure]
theorem drawn_eq : Drawn.game p κ K H E Ends dec wide NG N 𝒜 = (mean (unif Table) fun g => mean (unif (Fin p.N → Seed)) fun ids =>
    mean (unif (Fin K → Seed)) fun kem => mean (unif (Fin K → Seed → Seed32)) fun coins =>
      mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ K ids g H E Ends dec wide ⟨kem, coins⟩ x u)) (𝒜 (keys κ ids)) blank)
        fun r => ind (Won κ g H E ids NG N r.1 r.2 ∨ Clash r.2)).toReal := by
  unfold Drawn.game Env.Pr; rw [← mean_ind_true]
  simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
  refine congrArg _ (mean_congr _ fun g _ => mean_congr _ fun ids _ => mean_congr _ fun kem _ => mean_congr _ fun coins _ =>
    mean_congr _ fun ⟨⟨name, m, σ⟩, s⟩ _ => ?_)
  unfold Won Wins; dsimp only
  by_cases c : Clash s
  · simp [c, Env.law_pure]
  rw [if_neg c]; simp only [c, or_false]
  cases s.disk.find? fun x => x.held.sharing.name = name with
  | none => simp [Env.law_pure]
  | some h =>
    obtain ⟨P, e⟩ := accepts_pure H (.of (h.held.sharing.rho, E h.held.sharing.rho) h.held.sharing.t) m σ
    simp only [e, pure_bind, Option.mem_def, Option.some.injEq, exists_eq_left', pure_true, closed_bind]
    simp only [Env.law_pure, PMF.pure_bind, mean_pure]
end Gyre.Party.Many.Seeds
