import NistP.Small.Rust.Closed
import NistP.Small.Clang.Avx2521
namespace NistP.Small.Clang.Avx2521
open Isa NistP.Edge NistP.Small.Text C521 Text.Avx2521
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over avx2521 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 34, Closed (inC "avx2521" dump [34]) x.1 x.2.1 x.2.2 true (written_on% (six 34) (fun x => c heads Text.Avx2521.head x86 (inC "avx2521" dump [34]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Avx2521
