import NistP.Small.Rust.Closed
import NistP.Small.Rust.Avx2384
namespace NistP.Small.Watch
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: what public_key and sign in the crate over avx2384 show, and leave outside local objects, does not depend on the public key or the signature either. -/
theorem closed_avx2384 : ∀ x ∈ some' 4130, Closed (Rust.Build.bare Text.Avx2384.dump [4130]) x.1 x.2.1 x.2.2 false (written_on% (some' 4130) (fun x => rust Rust.avx2384 x.1 x.2.1 x.2.2 .kept) x) :=
  allClosed (by kernel_decide)

end NistP.Small.Watch
