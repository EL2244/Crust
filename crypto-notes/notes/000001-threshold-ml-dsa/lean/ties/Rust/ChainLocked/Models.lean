import Aeneas
import Rust.Freshet.Types
/-! # Models for the crate chain-locked

A lock is read as the value that it got at its making. No translated function takes a lock: the calls that do lie outside
the translation, and hand the guarded value to the translated ones. -/
open Aeneas Aeneas.Std Result

/-- The state of a lock, which no translated function reads. -/
structure parking_lot.raw_mutex.RawMutex where
/-- A value behind a lock. -/
structure lock_api.mutex.Mutex (R T : Type) where
  val : T

namespace chain_locked
/-- ext::guard, which is Mutex::new. -/
def ext.guard (h : freshet.holding.Holding) :
    Result (lock_api.mutex.Mutex parking_lot.raw_mutex.RawMutex freshet.holding.Holding) := ok ⟨h⟩
end chain_locked
