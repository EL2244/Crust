import Sylvanite.Spec.Ind.Core
import Sylvanite.Spec.Tokens.Engine
import Sylvanite.Gen.Bridge.Ops
/-! The generator that the games hand to code/bridge. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Bridge
open Final hiding Bytes
open Final.Model Impl Impl.Tok Tok Tok.Engine

/-- A generator that holds one string. -/
def once : sylvanite_core.error.Rand (Option V) := ⟨fun r n => .ok (r.filter (·.length = n.val), none)⟩

end Sylvanite.Ind.Bridge
