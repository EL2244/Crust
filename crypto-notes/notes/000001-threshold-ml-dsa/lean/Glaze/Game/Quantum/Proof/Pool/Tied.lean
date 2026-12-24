import Glaze.Game.Quantum.Proof.Pool.TiedKnit
import Glaze.Game.Quantum.Proof.Pool.TiedLazyTop
import Glaze.Game.Quantum.Proof.Pool.TiedHouse
import Glaze.Game.Quantum.Proof.Pool.TiedCoinsJoin
import Glaze.Game.Quantum.Proof.Pool.TiedCalmSteps
import Glaze.Game.Quantum.Proof.Pool.TiedCalmAnswer
import Glaze.Game.Quantum.Proof.Pool.TiedLinksCheck
import Glaze.Game.Quantum.Proof.Pool.TiedSharesOpen
import Glaze.Game.Quantum.Proof.Pool.TiedSeedsList
import Glaze.Game.Quantum.Proof.Pool.TiedSeedsOpen
/-! # World six is the layered game around the clerk -/
namespace Glaze.Game.Quantum.Pool
theorem moves : Moves fun _ x => ¬ x.isOracle := by
  intro Γ Z τ V g C K k D Qa Qs Qr x N sw o
  rcases x with y | ⟨i, run, t | x⟩ | j | ⟨c, y⟩
  · exact (o rfl).elim
  · exact stepped_command t
  · cases x
    exacts [stepped_pool1 _ _, stepped_pool2 N sw _, stepped_pool3 _, stepped_pool4 N _, stepped_pool5 _, stepped_pool6 sw _, stepped_pool7 _,
      stepped_commit _, stepped_reveal _ _ _, stepped_score _ _, stepped_prove _ _ _, stepped_answer _ _]
  · exact stepped_corrupt j
  · exact stepped_ideal c y
theorem tied : Tied := tied_of tabled₁ tabled₂ (knitted_of moves) housed
end Glaze.Game.Quantum.Pool
