import Graupel.Turns.Whole.Proof.Fresh
/-! Sums with tokens read the shares of the honest members alone. -/
noncomputable section
namespace Graupel.Proof.Up.Tokens
open Classical Finset Common
open Graupel.Proof.Sign (Engine)
variable {Q : Type} {R : Q → Type} {E : Engine}
theorem total_congr {S : Setup E} {draw : (c : Draws) → Prog Q R c.Ans} {x : Moment} {m k n} {v v' : Party → Fin n → ZQ}
    (h : ∀ j ∈ x.set \ S.bad, v j = v' j) : total S draw x m k v = total S draw x m k v' := by
  unfold total; simp only [fun a => h (S.hon x.set a) (orderEmbOfFin_mem ..)]
end Graupel.Proof.Up.Tokens
namespace Graupel.Proof.Two.Up.Tokens
open Classical Finset Common
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} (S : Setup E)
theorem ofLock_congr {P : Finset Party} {sh sh' : Party → S.Share} {j : Party} (h : sh j = sh' j) (a c) :
    ofLock S P sh a c j = ofLock S P sh' a c j := funext fun _ => by simp only [ofLock, Setup.phaseShare, h]
end Graupel.Proof.Two.Up.Tokens
