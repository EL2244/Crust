import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.OpenCoin
import Refine.Graupel.Proof.Start
import Refine.Graupel.Proof.Finish
import Refine.Graupel.Proof.CommitNonces
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Shares
import Refine.Graupel.Proof.Sampler
import Refine.Graupel.Proof.Pick
/-! # Steps of a party -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)
theorem starts (hs : s.secrets = C.p) : C.Starts s r := starts' C s r hs
theorem opensCoin (hs : s.secrets = C.p) : C.OpensCoin s r := opensCoin' C s r hs
theorem commitsNonces (hs : s.secrets = C.p) : C.CommitsNonces s r := commitsNonces' C s r hs
theorem finishes (hs : s.secrets = C.p) : C.Finishes s r := finishes' C s r hs
end Refine.Graupel
