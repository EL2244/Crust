import NistP.Small.Rust.Closed
import NistP.Small.Clang.Words384
namespace NistP.Small.Clang.Words384
open Isa NistP.Edge NistP.Small.Text C384 Text.Words384
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over words384 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 268, Closed (inC "words384" dump [268]) x.1 x.2.1 x.2.2 true (written_on% (six 268) (fun x => c heads Text.Words384.head a64 (inC "words384" dump [268]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Words384
