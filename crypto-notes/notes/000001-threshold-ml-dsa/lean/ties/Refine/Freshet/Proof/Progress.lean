import Refine.Freshet.Proof.Progress.Clear
import Refine.Freshet.Proof.Progress.Verify
/-! # What the receivers achieve -/
namespace Refine.Freshet
open Spec

variable [Lock]
theorem ballotsCast (O : Oracles) : BallotsCast O := Progress.ballotsCast' O
theorem sharesClear (O : Oracles) : SharesClear O := Progress.sharesClear' O
theorem opens (O : Oracles) (s : Setting) : Opens O s := Progress.opens' O s
theorem opensTrue (O : Oracles) (s : Setting) : OpensTrue O s := Progress.opensTrue' O s
theorem namesFalse (O : Oracles) (s : Setting) : NamesFalse O s := Progress.namesFalse' O s
theorem notarizes (O : Oracles) (s : Setting) : Notarizes O s := Progress.notarizes' O s
theorem paths (O : Oracles) (s : Setting) : Paths O s := Progress.paths' O s
theorem verifies (O : Oracles) : Verifies O := Progress.verifies' O

end Refine.Freshet
