import Refine.Yedoma.Proof.Keygen.FollowHolder
import Refine.Yedoma.Proof.Keygen.FollowHost
import Refine.Yedoma.Proof.Keygen.Program
import Refine.Yedoma.Proof.Keygen.Returns
import Refine.Yedoma.Proof.Keygen.Forms
import Refine.Yedoma.Proof.Pieces
import Refine.Yedoma.Proof.Builder.Tracks
import Refine.Yedoma.Proof.Builder.Clear
import Refine.Yedoma.Proof.Lines.Hold
import Refine.Yedoma.Proof.Short
/-! # Key generation, from the claims on dealings and keys -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma.Keygen Deal

theorem keygenFollows_of (a : DealBuilds) (b : DealPlays) (c : OnLanes) (g : OnGroups) (s : OnShares) : KeygenFollows := fun W _ =>
  have B : Below := ⟨builderFollows, a, c, piecesFollow⟩
  ⟨fun c k t d f h l => ⟨Keygen.new_follows W B c k t d f h l, Keygen.sealed_follows W B c k t d f h l⟩, Keygen.holder_follows W ⟨b, c, piecesFollow, onCodes, onShort, g, s⟩, host_new_follows W B,
    host_round_follows⟩
theorem programReturns_of (a : DealBuilt) : ProgramReturns := program_returns builderClear a piecesReturn linesHold
theorem keygenReturns_of (a : DealBuilt) (b : DealPlayed) : KeygenReturns := keygen_returns (programReturns_of a) b
theorem keyForms : KeyForms := key_forms
theorem joinsOwn_of (a : DealBuilt) : JoinsOwn := joins_own (programReturns_of a)

end Refine.Yedoma.Proof
