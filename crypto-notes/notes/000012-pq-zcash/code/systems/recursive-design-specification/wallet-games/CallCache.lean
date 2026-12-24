import LedgerRules.ByteHash
import Std.Data.HashMap
/-! A table of values of pure functions. -/
namespace CallCache
open LedgerRules.ChainCircuits
initialize table : IO.Ref (Std.HashMap UInt64 NonScalar) ← IO.mkRef {}
@[noinline] def force {α : Type} (f : Unit → α) : BaseIO α := pure (f ())
/-- f, computed once for each key -/
unsafe def cached {α : Type} (k : UInt64) (f : Unit → α) : α := unsafeBaseIO do
  match (← table.get)[k]? with
  | some v => pure (unsafeCast v : Unit × α).2
  | none => let v ← force f; table.modify (·.insert k (unsafeCast ((), v))); pure v
instance : Hashable W4 := ⟨fun x => hash (x.a, x.b, x.c, x.d)⟩
end CallCache
