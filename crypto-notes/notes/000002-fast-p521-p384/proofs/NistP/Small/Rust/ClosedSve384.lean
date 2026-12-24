import NistP.Small.Rust.Closed
import NistP.Small.Rust.Sve384
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over sve384 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_sve384 : ∀ x ∈ some' 2052, Closed (Rust.Build.bare Text.Sve384.dump [2052]) x.1 x.2.1 x.2.2 false (written_on% (some' 2052) (fun x => rust Rust.sve384 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
