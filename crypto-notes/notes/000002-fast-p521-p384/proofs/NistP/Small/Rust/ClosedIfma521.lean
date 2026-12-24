import NistP.Small.Rust.Closed
import NistP.Small.Rust.Ifma521
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over ifma521 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_ifma521 : ∀ x ∈ some' 4099, Closed (Rust.Build.bare Text.Ifma521.dump [4099]) x.1 x.2.1 x.2.2 false (written_on% (some' 4099) (fun x => rust Rust.ifma521 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
