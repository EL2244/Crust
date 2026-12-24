import NistP.Small.Rust.Closed
import NistP.Small.Clang.Sve521
namespace NistP.Small.Clang.Sve521
open Isa NistP.Edge NistP.Small.Text C521 Text.Sve521
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over sve521 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 2052, Closed (inC "sve521" dump [2052]) x.1 x.2.1 x.2.2 true (written_on% (six 2052) (fun x => c heads Text.Sve521.head a64 (inC "sve521" dump [2052]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Sve521
