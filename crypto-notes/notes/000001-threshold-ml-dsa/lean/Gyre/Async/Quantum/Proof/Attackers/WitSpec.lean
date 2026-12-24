import Gyre.Async.Quantum.Proof.Attackers.PairSpec
import Gyre.Async.Quantum.Statement.Attackers
/-! # Witnesses for Gyre's claims against quantum adversaries

This module defines witnesses for the ideal game and for the real game. Each adversary makes one call in superposition
and then one action. Its output depends on the answers at both inputs of the slot, so the layer matters. No witness
here forges or passes a test by luck. -/
open Gyre.Async.Game Gyre.Async.Hashed Common
noncomputable section
namespace Gyre.Async.Quantum
open Classical Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Quantum.Wit
/-- The field `GaloisField Circuit.q 48`, the extension of degree 48 of the field with `q` elements. All witnesses
in this module work over it. -/
abbrev K48 := GaloisField q 48
/-- A fixed signing session whose counters are zero and whose data and lists are empty. All stream calls of the witnesses
use it. -/
def session : Sd K48 := ⟨⟨0, .sign, .empty, 0, 0, []⟩, []⟩
/-- The two outputs of the witnesses. Output `i` has an empty first list, `i` zeros in its second list, value 0, and the
constant false function, so the two outputs differ. -/
def out (i : Fin 2) : Forgery := ⟨[], List.replicate i 0, 0, fun _ => false⟩
namespace Ideal
/-- Value `n` of the stream of `session` under the key `i`, with the other indices 0. The adversary reads it as an old
hash call. -/
abbrev value (i n : ℕ) : Call₂ (V K48) := .old (.hash (.stream session 0 0 0 (fun _ => i) (.point (.a n))))
/-- The adversary in the ideal game. At input `i` of its superposed call, it reads values 0 and 1 of the stream under the
key `i` and compares them. It then stops with code 0, and `parity` chooses its output from `out`. -/
def foe : Foe K48 := parity (fun i => pair (value i 0) (value i 1) Eq) (.old (.act (.stop 0))) out
/-- The witness claim for the ideal game. It asserts a valid setup `p` with `Digests.Blind p`, an adversary `𝒜` that `foe`
plays, and the counts `Counts foe 2 1 1 0 1`. For every `u` and `g`, the fixed run returns `out 0` exactly when the
comparisons at inputs 0 and 1 agree. -/
def Lives : Prop := ∃ (p : Game.Setup K48) (𝒜 : Game.Adv K48), p.Ok ∧ Digests.Blind p ∧ Counts foe 2 1 1 0 1 ∧ foe.Plays 𝒜 ∧
  ∀ u g, fixed g (foe.shadow u) =
    .pure (out (if g (value 0 0) = g (value 0 1) ↔ g (value 1 0) = g (value 1 1) then 0 else 1))
end Ideal
namespace Real
/-- Value `n` of the stream of `session`, with the key and all other indices 0. -/
abbrev value (n : ℕ) : Hashed.Call (V K48) := .stream session 0 0 0 0 (.point (.a n))
/-- One call to the hash `h` on the node with indices 0 and 1. -/
abbrev node : Hashed.Call (V K48) := .hash (.node 0 1)
/-- The adversary in the real game. At input 0, it reads two values of a stream and compares them. At input 1, it calls
the hash `h` once on `node` and tests whether the first component is 0. It then stops with code 0 and empty lists, and
`parity` chooses its output from `out`. -/
def foe : Foe K48 := parity ![pair (value 0) (value 1) Eq, single node (·.1 = 0)] (.act (.stop 0) ⟨fun _ _ => [], fun _ => [], fun _ => []⟩) out
/-- The witness claim for the real game. It asserts a valid setup `p`, an adversary `𝒜` that `foe` plays, and the counts
`Counts foe 2 1 1 0 1`. For every `u` and `g`, the fixed run returns `out 0` exactly when the stream comparison agrees
with the test that `h` at `node` has first component 0. -/
def Lives : Prop := ∃ (p : Game.Setup K48) (𝒜 : Hashed.Adv K48), p.Ok ∧ Counts foe 2 1 1 0 1 ∧ foe.Plays 𝒜 ∧
  ∀ u g, fixed g (foe.shadow u) = .pure (out (if g (value 0) = g (value 1) ↔ (g node).1 = 0 then 0 else 1))
end Real
end Gyre.Async.Quantum
