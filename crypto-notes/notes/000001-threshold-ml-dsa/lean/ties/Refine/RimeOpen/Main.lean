import Refine.RimeOpen.Proof.Top
import Refine.RimeOpen.Proof.Host
import Refine.RimeOpen.Proof.Face.Top
import Refine.RimeOpen.Witness.Whole
import Refine.RimeOpen.Witness.Face
import Refine.RimeOpen.Witness.Stock
import Refine.RimeOpen.Witness.Forges
import Refine.RimeOpen.Witness.Numbers
import Rime.OpenForm.Witness.Codes
import Rime.OpenForm.Witness.Exact
import Refine.RimeOpen.Witness.Met
import Refine.RimeOpen.Witness.Reach
/-! # The crate rime computes the model of Rime's open form -/
namespace Rime.Tie.OpenTie
/-- The calls of the open form meet the claims of Statement. Where signatures verify, the coordinator convicts no signer that
runs this crate on the same recovery data if the caller keeps the three duties of Statement/Fair, among them replies unchanged and in turn. A static bound on
forgery holds for the game on these calls, on random oracles, within counts that a host must keep, and with the limits of
Statement/Bound. -/
theorem refines : Claim := claim
/-- The claims on the request for two signers carry to the call that notes silence. -/
theorem requests : Requests := Hosted.requests
/-- The public calls of the signer and the coordinator wrap the calls of these claims, and a reply under another head convicts nobody. -/
theorem faces : Faces := Face.faces
/-- At each line and toy functions, honest parties and the coordinator run from key generation to a signature, and to an abort with a silent
signer, and with one that cheats and is convicted. At KMACXOF256 and ML-DSA-87 the laws hold and signatures verify. -/
theorem witness : (∀ ℓ ∈ lines, Witness.Runs ℓ) ∧ Witness.Stocked := ⟨Witness.runs refines_calls, Witness.stocked⟩
/-- At each line and toy functions, the public calls run from a new coordinator to a signature on each list of the parties, to an abort with a silent signer and
with one that cheats, and to a signature in the order for two signers. -/
theorem facesRun : ∀ ℓ ∈ lines, Witness.FaceRuns ℓ := Witness.faceRuns refines_calls faces
/-- The premises of the bound hold at each line with the bodies of KMACXOF256 and ML-DSA-87. At toy functions a control wins the
game on the code with a chance above zero, and in it honest parties make a key and run a session that gives away a point
with a valid signature. -/
theorem control : Code.Met ∧ Code.Forges.Wins ∧ ∀ ℓ ∈ lines, Code.Reach.Reaches ℓ :=
  ⟨Code.met, Code.Forges.wins refines_calls identifies, Code.Reach.everywhere refines_calls identifies⟩
/-- The premises of the bound with numbers hold at ML-DSA-87, and where T < N its right side, and the exact one at counted gains,
are small for an idle adversary. The codes that the lattice and key-only rows ask exist. -/
theorem small : Code.Premised ∧ Outer.IdleBound ∧ Outer.IdleExact ∧ Outer.Coded :=
  ⟨Code.premised, Outer.idleBound, Outer.idleExact, Outer.codesMet⟩
end Rime.Tie.OpenTie
