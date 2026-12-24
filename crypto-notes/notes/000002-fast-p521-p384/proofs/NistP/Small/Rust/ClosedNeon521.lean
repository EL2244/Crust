import NistP.Small.Rust.Closed
import NistP.Small.Rust.Neon521
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over neon521 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_neon521 : ∀ x ∈ some' 4, Closed (Rust.Build.bare Text.Neon521.dump [4]) x.1 x.2.1 x.2.2 false (written_on% (some' 4) (fun x => rust Rust.neon521 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
