import NistP.Small.Rust.Closed
import NistP.Small.Clang.Ifma521
namespace NistP.Small.Clang.Ifma521
open Isa NistP.Edge NistP.Small.Text C521 Text.Ifma521
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over ifma521 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 3, Closed (inC "ifma521" dump [3]) x.1 x.2.1 x.2.2 true (written_on% (six 3) (fun x => c heads Text.Ifma521.head x86 (inC "ifma521" dump [3]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Ifma521
