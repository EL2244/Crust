import Aggregate.Circuit.Statement.Fidelity.ListMeaning
import Aggregate.Circuit.Statement.Fidelity.Run
import Aggregate.Unregistered.Statement.Fidelity.TieDefs
import Aggregate.Unregistered.Statement.KeyTable.Pins
/-! # The tie of a recorded circuit to a term list, for unregistered keys: statements

This module states what the test `tie` shows for the ten systems of the outer proof for unregistered keys, listed in
section 6 of specs/unregistered-keys.md. The test takes a system byte, the bytes of a term list (section 6 of specs/aggregate-proof-system.md), tables of
addresses and a recording of the circuit. The statements say that a passed test
places the recording in the matrices of that term list, and that each witness of the constraint system then meets the
recording if word 0 of the statement is 1. They serve the fidelity of the circuit. A run of the test on a given file
is an evaluation and no proof. -/
open Aggregate.Circuit.Unregistered

namespace Aggregate.Iop.Fidelity.Tie.Any

open Aggregate.Iop.Fields Aggregate.Iop.Placement

/-- The system bytes in the test's table `lays` are pairwise distinct. For all `gm`, matrices `Ms` and statements `st`,
the table equals the list `KPin.pins` of pinned systems, with each entry `p` mapped to its byte and to the layout
`layOf (p.sys gm Ms st)`. So these layouts do not depend on `gm`, `Ms` or `st`. -/
def LaysStmt : Prop :=
  (lays.map Prod.fst).Nodup ∧ ∀ gm Ms st, lays = KPin.pins.map fun p => (p.byte, layOf (p.sys gm Ms st))

/-- Suppose the test `tie` returns true on a system byte, the bytes of a file, tables of addresses `P` and a recording
`s`. Then `read` parses the bytes to a term list `L`, and some entry of `KPin.pins` has that byte. Take any entry `p`
with that byte, any `gm` and any statement `st`, and map the recording to E_4 by `emb`. Then `Placed` holds: `recorded
(s.map emb)` stands in the constraint system of `p` with the matrices `mats L`, under `placement P s`. The predicate
`Within` also holds of `s.map emb` and `recorded (s.map emb)`. -/
def TieStmt : Prop :=
  ∀ (byte : ℕ) (bytes : List UInt8) (P : Cert) (s : Sh Q), tie byte bytes P s = true →
    ∃ L, read bytes = some L ∧ (∃ p ∈ KPin.pins, p.byte = byte) ∧ ∀ p ∈ KPin.pins, p.byte = byte → ∀ gm st,
      Placed (p.sys gm (mats L) st) (recorded (s.map emb)) (placement P s) ∧
        Within (s.map emb) (recorded (s.map emb))

/-- Suppose the test `tie` returns true on a system byte, the bytes of a file, tables of addresses `P` and a recording
`s`, and `read` parses the bytes to the term list `L`. Take any entry `p` of `KPin.pins` with that byte, any `gm` and
any statement `st` whose word 0 is 1. Let `S` be the constraint system of `p` with the matrices `mats L`. Then each
witness `W` of `S` (section 5 of specs/aggregate-proof-system.md) meets the recording in the sense of `Good limbs`.
Here variable `v` takes the word of `W` at the address `addrOf (layOf S) P v`, which `p.ly.phys` maps to physical
order. -/
def TiedStmt : Prop :=
  ∀ (byte : ℕ) (bytes : List UInt8) (L : Terms) (P : Cert) (s : Sh Q), tie byte bytes P s = true →
    read bytes = some L → ∀ p ∈ KPin.pins, p.byte = byte → ∀ gm st W,
      let S := p.sys gm (mats L) st
      st.head? = some 1 → S.Witness W →
      Good limbs (fun v => W (p.ly.phys (addrOf (layOf S) P v))) s

end Aggregate.Iop.Fidelity.Tie.Any
