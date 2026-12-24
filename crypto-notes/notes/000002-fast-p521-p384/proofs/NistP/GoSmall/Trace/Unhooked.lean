import NistP.GoSmall.Trace.Ssa.P384Six
import NistP.GoSmall.Trace.Ssa.P384Words
import NistP.GoSmall.Trace.Ssa.P384Narrow
import NistP.GoSmall.Trace.Ssa.P384Pairs
import NistP.GoSmall.Trace.Ssa.P384Trios
import NistP.GoSmall.Trace.Ssa.P384Wide
import NistP.GoSmall.Trace.Ssa.P521Narrow
import NistP.GoSmall.Trace.Ssa.P521Pairs
import NistP.GoSmall.Trace.Ssa.P521Trios
import NistP.GoSmall.Trace.Ssa.P521Wide
import NistP.GoSmall.Trace.Ssa.P521Words
import NistP.GoSmall.Check.SsaKernel
/-! # `pin` and `unpin` when no function has been given to `AroundSecrets` -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace NistP.GoSmall.Trace
open Ssa

/-- The functions that `pin` and `unpin` reach, where the load of `around` returns nil (`set`: a pointer to nil), and the driver
`dit(true); f := pin(); hook(true); hook(false); unpin(f); dit(false)`.  The steps refuse `hook` unless the goroutine is pinned, and the return if it still is. -/
def Ssa.Package.unhooked (P : Package) (set : Bool) : Package :=
  let at' (n : String) : O := .c (.func (P.funcs.findIdx (·.name == n)) .done)
  let funcs := P.funcs.map fun f =>
    if f.name == "x_sync_atomic_Pointer_Load" then { f with blocks := if set then [[.new 1 .nil false false, .ret [.r 1]]] else [[.ret [.c .nil]]] }
    else if ["pin", "unpin", "the_var_around", "x_wipeSignalStack"].contains f.name then f else { f with blocks := [] }
  { P with funcs := funcs ++ [⟨"main", 0, [[.call 0 (at' "dit") [.c (.bool true)], .call 1 (at' "pin") [], .call 2 (at' "hook") [.c (.bool true)], .call 3 (at' "hook") [.c (.bool false)],
      .call 4 (at' "unpin") [.r 1], .call 5 (at' "dit") [.c (.bool false)], .ret []]]⟩] }

def Pins (P : Package) : Prop := ∀ set, Follows (link [] false (P.unhooked set)) none (start (P.unhooked set) "main") (.ret [] [])

set_option kernel.close true
namespace P384Six
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-384, arm64, Apple: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P384Six

namespace P384Words
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-384, portable: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P384Words

namespace P384Narrow
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-384, amd64 with IFMA, four lanes: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P384Narrow

namespace P384Pairs
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-384, amd64 with AVX2: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P384Pairs

namespace P384Trios
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-384, arm64 with NEON or SVE2: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P384Trios

namespace P384Wide
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-384, amd64 with IFMA, eight lanes: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P384Wide

namespace P521Narrow
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-521, amd64 with IFMA, four lanes: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P521Narrow

namespace P521Pairs
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-521, amd64 with AVX2: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P521Pairs

namespace P521Trios
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-521, arm64 with NEON or SVE2: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P521Trios

namespace P521Wide
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-521, amd64 with IFMA, eight lanes: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P521Wide

namespace P521Words
follow unhooked.no : link [] false (package.unhooked false), start (package.unhooked false) "main", 0
follow unhooked.yes : link [] false (package.unhooked true), start (package.unhooked true) "main", 0
/-- STATUS: P-521, portable: without a function for `AroundSecrets`, `pin` pins and `unpin` releases. -/
theorem pins : Pins package := fun | false => unhooked.no.follows | true => unhooked.yes.follows
end P521Words

end NistP.GoSmall.Trace
