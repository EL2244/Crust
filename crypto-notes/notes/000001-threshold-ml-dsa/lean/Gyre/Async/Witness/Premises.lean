import Gyre.Async.Proof.Digests.BaseMaps
import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Witness.Digests.Ok
import Gyre.Async.Witness.Keys.SignVal
import Common.Ladder.Proof.Law
import Common.Tools.Prog
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Ordinary
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests
theorem premises : ∃ (p : Game.Setup (GaloisField q 48)) (𝒜 : Adv (GaloisField q 48)), p.Ok ∧ Digests.Blind p ∧ Bounded 𝒜 0 0 :=
  ⟨_, fun _ => .ret ⟨[], [], 0, fun _ => false⟩, Wit.encryptSetup_ok _, Wit.blind_const 0,
    fun _ => ⟨trivial, trivial⟩⟩
end Gyre.Async.Ordinary
