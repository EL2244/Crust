import Aeneas
/-! # The model of OnceLock

A cell is the value that an earlier call has left in it, if any. In Rust the first call of get_or_init leaves the value
of its function there. The model shows no such change, so the claims take each cell that is empty or holds the value of
the one function that the crate passes to it. -/
open Aeneas Aeneas.Std Result

structure std.sync.once_lock.OnceLock (T : Type) where
  held : Option T
def std.sync.once_lock.OnceLock.new (T : Type) : Result (std.sync.once_lock.OnceLock T) := ok ⟨none⟩
/-- The value that is held, or else the value of f. -/
def std.sync.once_lock.OnceLock.get_or_init {T F : Type} (inst : core.ops.function.FnOnce F Unit T)
    (cell : std.sync.once_lock.OnceLock T) (f : F) : Result T :=
  match cell.held with
  | some x => ok x
  | none => inst.call_once f ()
