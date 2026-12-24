import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace MoulinUnaided.Whole.StrongWin.Flat
open Classical Finset Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.FirmUp (Book Plea)
open Moulin.Proof.Box (X)

def onPlea (f : ℕ → ℕ) : Plea → Plea | .pair no y => .pair (f no) y | .found no k => .found (f no) k
end MoulinUnaided.Whole.StrongWin.Flat
