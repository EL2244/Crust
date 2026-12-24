import NistP.Small.Rust.Closed
import NistP.Small.Rust.Words384
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over words384 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_words384 : ∀ x ∈ some' 268, Closed (Rust.Build.bare Text.Words384.dump [268]) x.1 x.2.1 x.2.2 false (written_on% (some' 268) (fun x => rust Rust.words384 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
