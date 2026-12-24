import ExactSeeds.Robust.Proof.Plan
import ExactSeeds.Robust.Proof.AccountsLog
/-! Accounts and answers are simulated. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup Acc

theorem rowsAreMessages : RowsAreMessages := rows
theorem hopAccounts_of (accounts : RobustTools.Accounts) : HopAccounts := fun X E α B n hn F hF => by
  refine (real_le B E F hF).trans ?_
  rw [← mean_add_const]
  refine mean_mono _ fun μ _ => ?_
  refine (accounts _ _ X.G.accounts (fine X) _ _ (Env.random X.G.uniform) folds _ (caller μ B) _ fun _ => hF _).trans ?_
  have calls : B.Calls counted (n.summaries + n.accounts + n.answers) := ((hn.summaries.or hn.accounts).or hn.answers).of_le fun x => by
    rcases x with (x | x) | x <;> cases x <;> simp [counted, summing]
  have rare := (ideal_eq μ B _).ge.trans (clash_rare _ (caller_calls μ B calls))
  rw [add_zero, Env.mean_law]
  refine (mean_pure _ _).le.trans ((ideal_eq μ B _).le.trans (le_trans ?_ (add_le_add (game_le μ B F hF) rare)))
  rw [← mean_add]
  refine mean_mono _ fun r hr => ?_
  dsimp only
  split_ifs with f
  · rw [ind_pos (foul_clash B r hr f)]; exact le_add_self
  · exact le_self_add
end ExactSeeds.Robust.Proof
