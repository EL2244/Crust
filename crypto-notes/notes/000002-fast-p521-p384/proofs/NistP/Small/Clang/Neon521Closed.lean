import NistP.Small.Rust.Closed
import NistP.Small.Clang.Neon521
namespace NistP.Small.Clang.Neon521
open Isa NistP.Edge NistP.Small.Text C521 Text.Neon521
set_option maxRecDepth 100000
set_option Elab.async false

open Watch

/-- STATUS: what the four calls on secrets in the C over neon521 show and leave does not depend on the public key or the signature either. -/
theorem closed : ∀ x ∈ six 4, Closed (inC "neon521" dump [4]) x.1 x.2.1 x.2.2 true (written_on% (six 4) (fun x => c heads Text.Neon521.head a64 (inC "neon521" dump [4]) x.1 x.2.1 x.2.2 .kept) x) :=
  sixClosed (by kernel_decide)

end NistP.Small.Clang.Neon521
