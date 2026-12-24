import SeedEngine.Proof.Game.ChainLuckRound
import SeedEngine.Proof.Game.ChainLuckFill
/-! Lucky calls of the chain. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

set_option linter.unusedVariables false in
theorem chainLuck (ok : G.Ok) (hX : X.Ok M) {α : Type} (p : Prog (Low G) Low.Ans α) :
    mean (lawWith (tape X) p Tape.first) (fun r => ind (¬ r.2.bad ∧ r.2.Has X fun P W v => ∃ c ∈ X.rowed, Slipped P W v c)) ≤
      mean (lawWith (tape X) p Tape.first) fun r => r.2.chains * .ofReal X.perCall :=
  ChainLuck.chain_le (E := fun P W v => 1 ≤ P.depth ∧ ∃ c ∈ X.rowed, ChainLuck.Freed P W v c) hX
    (fun _ _ ⟨h, _, _, k⟩ => absurd (h.trans k.1) (by simp))
    (fun _ _ _ m o z hP hW h => (mean_ind_mono _ fun _ _ k => k.2).trans
      (ChainLuck.rounds_le hP hW (fun k => h ⟨hP.shape.depth, k⟩) m o z))
    ENNReal.ofReal_ne_top (fun _ _ _ hP len ⟨c, hc, k⟩ => ⟨hP.depth, c, hc, ChainLuck.freed_of_slipped hP len k⟩) p

end SeedEngine.Proof.Game
