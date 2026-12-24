import Adaptive.Model
import Adaptive.Side
import Moulin.HRedDef
import Model.AS.Stmt
/-! The reductions for sound stored shares and for the secrecy of shares, under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E E2E.RO E2E.AX E2E.AG E2E.Fig Spec
noncomputable section
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
def advS (W : Num → Com) (A : AdvA (Cmd XQ) Unit) : RAdvA K Unit := advLate code room W A fun _ _ _ _ => .ret ()
def reduceS (W : Num → Com) (A : AdvA (Cmd XQ) Unit) (z : Size) : KemA := kemOf W z (advS code room W A)
def advH (W : Num → Com) (A : AdvA (Cmd XQ) Guess) : RAdvA K ((Party × Nat) × E2E.Vec) := advLate code room W A fun _ _ o _ => .ret (guessOf o)
/-- simS names the holder in the ideal game, simG signs with the guess. -/
def reduceH (simS : Codec → Setup → Caps → (np nk cm : Nat) → RAdvA K ((Party × Nat) × E2E.Vec) → AL.AdvA (Party × E2E.Vec)) (simG : SimB)
    (W : Num → Com) (A : AdvA (Cmd XQ) Guess) (z : Size) : RedA :=
  let B := advH code room W A
  let F := koAll2 a1025 z.cap.blk z.cap.kg (adv2 simG (wide (setupOf W) z.cap) z.cap (simS codec (setupOf W) z.cap z.n z.k z.r B) AS.guessedA)
  ⟨distOf F, solveOf F, kemOf W z B⟩
end
end Threshold.Moulin.Adaptive
