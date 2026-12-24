import NistP.Small.Rust.Closed
import NistP.Small.Clang.Mulx521
namespace NistP.Small.Clang.Mulx521
open Isa NistP.Edge NistP.Small.Text C521 Text.Mulx521
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over mulx521 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 2, Closed (inC "mulx521" dump [2]) x.1 x.2.1 x.2.2 true (written_on% (six 2) (fun x => c heads Text.Mulx521.head x86 (inC "mulx521" dump [2]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Mulx521
