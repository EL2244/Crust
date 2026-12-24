import MoulinCores.Proof.Join
import MoulinCores.Proof.Many
import MoulinCores.Proof.Matrices
import MoulinCores.Proof.Flat
import MoulinCores.Proof.Tests.One
import MoulinCores.Proof.Tests.Many
import MoulinCores.Proof.Tests.Coset
import MoulinCores.Proof.Hash.Beside
import MoulinCores.Proof.Hash.Ruled
import MoulinCores.Proof.Hash.Top
import MoulinCores.Proof.Close.Whole
import MoulinCores.Proof.Reader.Run
import MoulinCores.Proof.Coin.Tail
import MoulinCores.Proof.Verdict
import MoulinCores.Proof.Points

/-! # The steps, joined -/
namespace MoulinCores

theorem shows_of (table : TableBounds) (late : StepLate) : Shows :=
  shows stepFlat late (stepTests (oneTest (verdict coinTail) table) shifts) stepCoset
theorem unforgeable_of (h : Shows) : Unforgeable :=
  unforgeable h stepBeside (stepRuled oneReader goodMatrices) (stepHash fun _ _ _ ok hC => ⟨Inv.first ok hC, fun x _ _ h => Inv.step ok hC h x⟩)
    stepClose

end MoulinCores
