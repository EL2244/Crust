import NistP.Small.Rust.Closed
import NistP.Small.Rust.Ifma128521
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over ifma128521 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_ifma128521 : ∀ x ∈ some' 20483, Closed (Rust.Build.bare Text.Ifma128521.dump [20483]) x.1 x.2.1 x.2.2 false (written_on% (some' 20483) (fun x => rust Rust.ifma128521 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
