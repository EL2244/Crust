import NistP.Small.Rust.Closed
import NistP.Small.Clang.Avx2384
namespace NistP.Small.Clang.Avx2384
open Isa NistP.Edge NistP.Small.Text C384 Text.Avx2384
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over avx2384 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 34, Closed (inC "avx2384" dump [34]) x.1 x.2.1 x.2.2 true (written_on% (six 34) (fun x => c heads Text.Avx2384.head x86 (inC "avx2384" dump [34]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Avx2384
