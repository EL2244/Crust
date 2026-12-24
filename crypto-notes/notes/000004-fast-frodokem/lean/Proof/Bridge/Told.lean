import Isa.Fetch
import Proof.Model.Events

/-! # The events of the working model for a step of the shared model -/

namespace FrodoAsm.Bridge

open Isa Isa.Core trace_event

/-- The events, latest first, for a step of `μ` with the event `e` that goes on at `dst`; `src` is
the source that a jump records. -/
def told (μ : Micro) (src : W) (e : Event) (dst : W) : List trace_event :=
  (match μ.next with | .fall => [] | _ => [Jumps src dst]) ++
  (if e.isStore then [Stores e.addr e.size] else []) ++
  (if μ.acc.any (·.load) then [Loads e.addr e.size] else [])

end FrodoAsm.Bridge
