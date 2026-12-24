import NistP.Small.Rust.Closed
import NistP.Small.Rust.Mulx384
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over mulx384 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_mulx384 : ∀ x ∈ some' 4098, Closed (Rust.Build.bare Text.Mulx384.dump [4098]) x.1 x.2.1 x.2.2 false (written_on% (some' 4098) (fun x => rust Rust.mulx384 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
