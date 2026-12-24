import Common.Hops.Proof.Eval
import Cost.Statement.Circuit
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.Game.Answer
import Rime.Counted.Proof.Library.Game.Open
import Rime.Counted.Proof.Library.MainLow
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Counted.Proof.Library.Replies.Answer
import Rime.Counted.Proof.Library.Replies.Lead
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
namespace Rime.Counted.Kept.Library.Stream
open Classical Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit Cost.Chain
open Cost.Data (code)
variable {L L' : Lent} {a g ρ σ i j b r k z n m q s : ℕ} {c f f' : Code}

theorem lay_mono (h : ∀ j t x, called L g j t = some x → called L' g j t = some x) :
    ∀ {c : Code} {t x}, lay L a g c t = some x → lay L' a g c t = some x := by
  intro c
  induction c with
  | pair _ _ p q | comp _ _ q p =>
    intro t x e
    simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨_, e1, _, e2, e⟩ := e
    exact ⟨_, p e1, _, q e2, e⟩
  | ite _ _ _ o p q =>
    intro t x e
    simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨u, e0, e⟩ := e
    refine ⟨u, o e0, ?_⟩
    revert e
    split <;> simp only [Option.bind_eq_some_iff]
    · exact fun ⟨_, e1, _, e2, e⟩ => ⟨_, p e1, _, q e2, e⟩
    · exact fun ⟨_, e1, e⟩ => ⟨_, q e1, e⟩
    · exact fun ⟨_, e1, e⟩ => ⟨_, q e1, e⟩
    · exact fun ⟨_, e1, e⟩ => ⟨_, p e1, e⟩
  | ask => exact h _ _ _
  | keep => exact h _ _ _
  | _ => exact id

end Rime.Counted.Kept.Library.Stream
