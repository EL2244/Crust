import NistP.Small.Rust.Closed
import NistP.Small.Clang.Mulx384
namespace NistP.Small.Clang.Mulx384
open Isa NistP.Edge NistP.Small.Text C384 Text.Mulx384
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over mulx384 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 2, Closed (inC "mulx384" dump [2]) x.1 x.2.1 x.2.2 true (written_on% (six 2) (fun x => c heads Text.Mulx384.head x86 (inC "mulx384" dump [2]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Mulx384
