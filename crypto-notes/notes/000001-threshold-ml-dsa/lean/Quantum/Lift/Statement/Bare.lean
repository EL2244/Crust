import Quantum.Lift.Statement.Lift
import Common.KeyOnly.Statement.Bare
/-! # A bare `μ`, against quantum forgers

The reduction of `Common/KeyOnly/Statement/Bare` answers each query by a routine of two calls. `Unrolls` turns `q` such queries in `d` layers
into `4 q` queries in `4 d` layers. -/
noncomputable section
namespace Quantum
open Common Common.KeyOnly
/-- The reduction lifts, with the forger's own queries and layers as routines of two calls. -/
def BareQuantum : Prop := ∀ (pre : Bytes) (A : Attacker Public Bytes (fun _ => Out) (Dig × Sig)) (q d h : ℕ),
  A.Caps (fun _ => true) 1 q d h → Lifts (toMessage pre) A (fun _ => true) (Law.Plain (fun _ => true) · 2) q d (1 + 2 * h)
/-- The term for collisions is under `2^-256` at `2^128` classical calls. At `2^128` quantum queries it lies between `2^-124` and
`2^-123` at any depth, and it is void from `2^170`. -/
def BareSizes : Prop := (Gains.counted (2 ^ 128)).factor 1 2 (2 ^ 512) ≤ 1 / 2 ^ 256 ∧
  (∀ d, 1 / 2 ^ 124 ≤ (Gains.quantum (2 ^ 128) d (2 ^ 80)).factor 1 2 (2 ^ 512) ∧
    (Gains.quantum (2 ^ 128) d (2 ^ 80)).factor 1 2 (2 ^ 512) ≤ 1 / 2 ^ 123) ∧
  1 ≤ (Gains.quantum (2 ^ 170) 1 0).factor 1 2 (2 ^ 512)
end Quantum
