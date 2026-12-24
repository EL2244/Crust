import Aggregate.More.Statement
/-! # The ten outer systems for unregistered keys

This module lists the pinned data of the outer systems that serve unregistered keys. It takes one `Pin` from each
system in `Aggregate.More.unregistered`. The systems stand in sections 1 and 6 of specs/unregistered-keys.md. -/

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop

namespace Aggregate.Circuit.Unregistered.KPin

/-- The list holds the field `pin` of each system in `Aggregate.More.unregistered`, in the same order. Each `Pin` gives
the system byte, the layout, the shape of the stack of tables and the columns of one system. -/
def pins : List Pin := Aggregate.More.unregistered.map (·.pin)

end Aggregate.Circuit.Unregistered.KPin
