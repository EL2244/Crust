import Graupel.Statement.Reductions.SignAttempts
import Graupel.Statement.Reductions.SignTable
/-! # Graupel's reductions: from attempts to the lock's game

The file gives the layer `toLock`, which runs the attempts on fresh blocks over the lock's game. The five solvers of
the lock's problem are the reductions of `Graupel.Statement.LockHides` below this layer. -/
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Cover Given Holder InReply Inner Output Tries hosting locking setup)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Layer Nothing)
open Common.Hop (lower)
variable {Q β σ : Type} (C : Caps) (E : Engine)

/-- **From attempts on fresh blocks to the lock's game.** The caller is one that `toInner` leaves, and the game below is
`Lock.real` or `Lock.ideal` at `setup`, or a reduction that plays them. The layer draws a holder by `holders` and
never reads its lock secrets, since the real game below draws its own. It uses s and Γ, draws fresh blocks, answers H
from a written value where it has one, and sends every other oracle call below. At an opening with a message, it sends
below what the pick reads (the written values, the block, the position, s and Γ), and gets the 16 values and the pick.
It draws the noisy nonce y, shows w = A y₁ + y₂, and writes the 16 values at the inputs of H that μ and w give. If a
challenge c is picked, it also shows v and keeps z = y₁ + c s₁. At an opening with no message, it draws y, shows w and
sends nothing below. At a call `lock` it draws the unlock string, asks below for the symbols at the offsets that the
string gives, and adds the oracle's mask for the string to 2 ^ 8 z. It returns whether the caller forged. Each step
sends at most one message below and makes at most six oracle calls, and the pick below makes at most 16. -/
def _root_.Graupel.Reductions.toLock : Layer Given InReply Output Unit (Lock.Call.Reply (setup C E)) Bool where
  σ := Holder × Tries E.Block × Cover
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun k => (k.given, k, .start, fun _ => none)) <$> sample (holders E)
  host := hosting C (locking C E) (·.pk)
  last o s := (locking C E s.1).forges s.1.pk o s.2

end Graupel.Proof.Two.Sign
