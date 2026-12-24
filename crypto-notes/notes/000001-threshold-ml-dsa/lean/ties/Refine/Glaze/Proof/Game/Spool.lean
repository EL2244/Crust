import Refine.Glaze.Proof.Game.Typed
import Refine.Glaze.Proof.Game.Beyond
/-! # The law of the values of Pool1 on a stream -/
noncomputable section
namespace Refine.Glaze.Play
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem law_pooled (B n : ℕ) : Law (pooled B n) (do
    pure (← Common.each _ fun _ => do pure (← Common.each 257 fun _ => normalWord, ← Common.unif _), ← Common.unif _, ← Common.unif _, ← Common.unif _)) := by
  refine ((law_fixing.tuple n 0).both ((law_strings B 32).both ((law_strings n 24).both (law_strings 2 32)))).congr (fun f j => ?_) ?_
  · unfold pooled
    cases draws (fixing f) n j <;> rfl
  · simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    rfl

end Refine.Glaze.Play
