import Aggregate.Circuit.Statement.Fidelity.Limbs
import Aggregate.Outer.Statement.FieldInstances
/-! # Machine words as elements of E_4

The code that builds the circuit's matrices stores an element of E_4 as four 64-bit machine words. The matrices of the
constraint system in section 5 of specs/aggregate-proof-system.md have entries in E_4, defined in section 1 there.
This module defines the map `emb` from the stored words to E_4, limb by limb, lowest first. It then states, without
proof,
`OpsStmt`: under `emb`, the zero test, the test for elements of K, the constants
`ops.ck`, the powers of Y and the constructor `Q.of4` from four limbs agree with those of E_4. -/

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields

/-- `emb` reads the four 64-bit words `a`, `b`, `c`, `d` of `p` as the limbs of an element of E_4 in K, lowest first. Bit
i of each word is the coefficient of X^i, as in section 1 of specs/aggregate-proof-system.md. -/
noncomputable def emb (p : Q) : E4 := of4 p.a.toNat p.b.toNat p.c.toNat p.d.toNat

/-- Claims that the tests and constants of `ops` agree with E_4 under `emb`. `ops.isZero p` holds exactly when `emb p` is
0, and `ops.isK p` holds exactly when `emb p` lies in the image of K. `ops.ck n` maps to `word n` in K, and `ops.y i`
maps to `Y ^ i`. `Q.of4 a b c d` maps to `Fields.of4 a b c d`, with each number read as a word by its low 64 bits on
both sides. -/
def OpsStmt : Prop :=
  (∀ p, ops.isZero p = true ↔ emb p = 0) ∧
  (∀ p, ops.isK p = true ↔ ∃ k : K, emb p = algebraMap K E4 k) ∧
  (∀ n, emb (ops.ck n) = algebraMap K E4 (word n)) ∧ (∀ i, emb (ops.y i) = Y ^ i) ∧
  ∀ a b c d, emb (Q.of4 a b c d) = of4 a b c d

end Aggregate.Iop.Fidelity
