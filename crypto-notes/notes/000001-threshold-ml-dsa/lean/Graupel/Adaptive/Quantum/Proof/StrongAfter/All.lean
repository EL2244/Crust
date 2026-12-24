import Graupel.Adaptive.Quantum.Proof.StrongAfter.Fetch
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Gates
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Join
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Keys
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Mirror
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Numbers
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Outer
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Pads
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Seals
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignChain
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Smudge
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Solvers
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Spare
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Split
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SplitCounts
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Tosses
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Waits
/-! # The strong form after an altered dealer: all hops -/
namespace Graupel.Adaptive.After.Strong
open Common
attribute [local irreducible] Leaves Law.Calls in
theorem hops : After.Strong.Hops := ⟨After.Strong.split, After.Strong.counts, After.Strong.outer, After.Strong.mirrors, After.Strong.keyed_le,
  After.Strong.gates, After.Strong.seals, After.Strong.waits, After.Strong.tosses, After.Strong.padding, After.Strong.joins,
  After.Strong.spares, After.Strong.smudged, After.Strong.fetches, After.Strong.chain, After.Strong.noted', After.Strong.packed⟩
end Graupel.Adaptive.After.Strong
