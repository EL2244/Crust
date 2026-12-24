import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Whole.Pairwise.Prf
import MoulinUnaided.Whole.Steps
open MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (X)
variable {G : Setup}

def Heavy (O : (y : Box.Ora) → y.Ans) (key : StoredShare) (m : Bytes) (tie : TestMask → Fp) (W : Fin 256 → F) : Prop :=
  let row := (G.cls key.home).row; let A := O (.a key.rho)
  ∃ mu p, fixed O (digest MoulinUnaided.Box.hash (key.pk A) m) = .pure mu ∧
    fixed O (pickOffset row MoulinUnaided.Box.hash A mu (wTilde row A tie W)) = .pure (some p) ∧ #{n | p.c n ≠ 0} = 49
end Moulin.Proof.Late.Wit
