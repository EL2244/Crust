import MoulinUnaided.Proof.Joined.Top
import MoulinUnaided.Proof.Joined.Steps
import MoulinUnaided.Proof.Joined.Adds
import MoulinUnaided.Proof.Joined.Quantum
import MoulinUnaided.Proof.Joined.ManyQuantum
import MoulinUnaided.Many.Main
import MoulinUnaided.Proof.Joined.Keys
import MoulinUnaided.Quantum.Main
import MoulinUnaided.Proof.Engine
import MoulinUnaided.Main
import Common.Channels.Main
import Moulin.IdealSigner.Main
/-! # The theorems on unaided Moulin on the lattice engine -/
namespace MoulinUnaided

theorem engine_gives : Joined.Gives := Joined.gives
theorem joined_translates : Joined.Translates := Joined.translates Joined.gives Joined.steps Joined.noName
theorem shares_add_up : Joined.AddsUp := Joined.addsUp
theorem joined_to_scheme : Joined.ToScheme := Joined.toScheme engine_gives joined_translates
theorem joined_to_signer : Joined.ToSigner := Joined.toSigner joined_to_scheme online
theorem joined_counts : Joined.Counted := Joined.counted
theorem joined_secure : Joined.Secure := Joined.secure joined_to_scheme (composes Moulin.IdealSigner.secure_classical)
theorem joined_numbers : Joined.Small := Joined.small
theorem joined_on_board : Joined.OnBoard := Joined.onBoard Joined.noName
theorem joined_on_wire : Joined.OnWire := Joined.onWire Common.Channels.forgeries joined_on_board
theorem joined_wire_to_signer : Joined.WireToSigner := Joined.wireToSigner joined_on_wire joined_to_signer
theorem joined_wire_secure : Joined.WireSecure := Joined.wireSecure joined_on_wire joined_secure
theorem joined_keyed_secure : Joined.KeyedSecure :=
  Joined.keyedSecure joined_wire_secure Common.Channels.many_keys Common.Channels.pair_keys
theorem joined_born : Joined.Quantum.Played := Joined.Quantum.played
theorem joined_covers : Joined.Quantum.Covers := Joined.Quantum.covers
theorem joined_lifted : Joined.Quantum.Lifted := Joined.Quantum.liftedClaim
theorem joined_solvers : Joined.Quantum.Solvers := Joined.Quantum.solvers
theorem joined_quantum : Joined.Quantum.Secure :=
  Joined.Quantum.secure joined_to_scheme (Quantum.Main.composes Moulin.IdealSigner.secure_quantum).1
theorem joined_stock : Joined.Quantum.AtStock := Joined.Quantum.atStock joined_to_scheme
  ((Quantum.Main.composes Moulin.IdealSigner.secure_quantum).2.1 Moulin.IdealSigner.at_stock)
theorem joined_figure : Joined.Quantum.Figure := Joined.Quantum.figure joined_to_scheme
  ((Quantum.Main.composes Moulin.IdealSigner.secure_quantum).2.2 Moulin.IdealSigner.in_numbers)
theorem many_translates : Joined.Many.Translates := Joined.Many.translates Joined.noName
theorem many_one_key : Joined.Many.OneKey := Joined.Many.oneKey engine_gives
theorem many_to_scheme : Joined.Many.ToScheme := Joined.Many.toScheme engine_gives many_translates Many.Main.many_keys
theorem many_secure : Joined.Many.Secure :=
  Joined.Many.secure engine_gives many_translates (Many.Main.composes Moulin.IdealSigner.secure_classical)
theorem many_quantum : Joined.Many.QuantumSecure :=
  Joined.Many.quantumSecure engine_gives many_translates (Many.Main.quantum_composes Moulin.IdealSigner.secure_quantum)
end MoulinUnaided
