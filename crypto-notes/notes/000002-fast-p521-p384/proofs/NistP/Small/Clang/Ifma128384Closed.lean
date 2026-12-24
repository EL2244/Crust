import NistP.Small.Rust.Closed
import NistP.Small.Clang.Ifma128384
namespace NistP.Small.Clang.Ifma128384
open Isa NistP.Edge NistP.Small.Text C384 Text.Ifma128384
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over ifma128384 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 16387, Closed (inC "ifma128384" dump [16387]) x.1 x.2.1 x.2.2 true (written_on% (six 16387) (fun x => c heads Text.Ifma128384.head x86 (inC "ifma128384" dump [16387]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Ifma128384
