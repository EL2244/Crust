import Std.Data.HashMap
/-!
Caches. `memo% f` and `recent% f` are `f`; their compiled forms remember values. They must be placed where the function is stored, for
instance in a field, or else the compiler builds a new table on every call.
-/
namespace Test.Replay
variable {α β : Type}

/-- It uses `owner` to keep the compiler from sharing one table among several owners. -/
@[noinline, never_extract] unsafe def tableImpl (empty : α) (owner : β) : NonScalar := unsafeCast <| unsafeBaseIO do
  let t : IO.Ref α ← IO.mkRef (unsafeCast owner)
  t.set empty
  pure t
@[implemented_by tableImpl, noinline, never_extract] def table (_empty : α) (_ : β) : NonScalar := default

unsafe def lookupImpl [BEq α] [Hashable α] (t : NonScalar) (f : α → β) (a : α) : β := unsafeBaseIO do
  let t : IO.Ref (Std.HashMap α β) := unsafeCast t
  match (← t.get)[a]? with
  | some b => pure b
  | none => let b := f a; t.modify (·.insert a b); pure b
@[implemented_by lookupImpl, noinline] def lookup [BEq α] [Hashable α] (_ : NonScalar) (f : α → β) (a : α) : β := f a

unsafe def lookbackImpl (t : NonScalar) (f : α → β) (a : α) : β := unsafeBaseIO do
  let t : IO.Ref (List (α × β)) := unsafeCast t
  match (← t.get).find? fun e => ptrEq e.1 a with
  | some e => pure e.2
  | none => let b := f a; t.modify fun l => (a, b) :: l.take 5; pure b
@[implemented_by lookbackImpl, noinline] def lookback (_ : NonScalar) (f : α → β) (a : α) : β := f a

unsafe def lookback₂Impl {γ : Type} (t : NonScalar) (f : α → β → γ) (a : α) (b : β) : γ := unsafeBaseIO do
  let t : IO.Ref (List (α × β × γ)) := unsafeCast t
  match (← t.get).find? fun e => ptrEq e.1 a && ptrEq e.2.1 b with
  | some e => pure e.2.2
  | none => let c := f a b; t.modify fun l => (a, b, c) :: l.take 5; pure c
/-- The same for a function of two arguments, with a separate table. -/
@[implemented_by lookback₂Impl, noinline] def lookback₂ {γ : Type} (_ : NonScalar) (f : α → β → γ) (a : α) (b : β) : γ := f a b

@[extern c inline "(size_t)#1"] opaque address (t : NonScalar) : USize
@[extern c inline "(lean_inc((lean_object*)#1), (lean_object*)#1)", never_extract] opaque located (a : USize) : NonScalar
/-- A table for `lookback` at the top level, as `located (global n)`. Anything a constant refers to counts as shared and would be copied
at each change. -/
def global (n : Nat) : USize := address (table ([] : List Unit) n)

def emptyFor [BEq α] [Hashable α] (_ : α → β) : Std.HashMap α β := {}

/-- Remembers the value at each argument. -/
macro "memo% " f:term : term => `(let g := $f; lookup (table (emptyFor g) g) g)
/-- Remembers the values at the last six arguments, which it tells apart by their addresses and keeps alive. -/
macro "recent% " f:term : term => `(let g := $f; lookback (table ([] : List Unit) g) g)

end Test.Replay
