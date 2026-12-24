import Common.Ladder.Statement.OneOracle
import Quantum.Lift.Statement.TwoStep
import Quantum.Lift.Statement.Circuits
/-! # The reduction to the published form of SelfTargetMSIS, for quantum queries -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Finset
variable (rank : ℕ → Fin 256 → ℤ)
/-- FIPS 204's two steps. The short strings have 48 bytes, the long inputs are `μ ‖ w₁`, and a short string is read as a
number, reduced modulo the number of challenges and mapped to a challenge by the ranking `rank`. -/
def fips : TwoStep Bytes Seed (Fin 208 → Fin 256) Out (Bytes × Vec 6 Fq) (Fin 256 → ℤ) where
  short := List.ofFn
  name x := (parse x).map fun y => (y.1, spread y.2)
  split := (Fin.appendEquiv 48 208).symm
  ball := sampleInBall
  label y := rank (finFunctionFinEquiv y % #Ball)
/-- The solver that draws the seed `ρ` itself and gets the target with the other sign. -/
def seeded (B : Rho × Mat → Vec 6 Fq → P World.Target) (i : Mat × Vec 6 Fq) : P World.Target := do
  B (← sample (unif Rho), i.1) (-i.2)
/-- The input `μ ‖ w₁` that a solution names. -/
def named (a : World.Target) : Bytes := a.1 ++ w1Encode a.2.1
variable {K : Type} [Fintype K] [Nonempty K] (E : K → Equiv.Perm Seed)
/-- The solver for the published problem. It holds the key of a permutation of the 48-byte strings and a private oracle
of cells on infinitely many points, whose values are not uniform. To run fast it needs an efficient ranking, an efficient
family `E`, and a quantum-secure PRF with samplers for the cells. The distinguisher for `E` holds the same cells and
the oracle of challenges. `Statement/Alone` writes the ranking and the samplers out, and removes the solver's cells. -/
def toOneQ (B : Rho × Mat → Vec 6 Fq → P World.Target) (A : Mat) (t : Vec 6 Fq) :
    Ladder.One (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)) := do
  let ((mu, w1, z), c) ← ((fips rank).merge named E).run (seeded B) (A, t)
  pure (mu, spread w1 - (A.app z + scale c t), z, c)
/-- A solution that is good for the challenge `c`. -/
def good (ζ : ℕ) (i : Mat × Vec 6 Fq) (a : World.Target) (c : Fin 256 → ℤ) : Prop := a.1.length = 64 ∧
  size (centred (spread a.2.1 - (i.1.app a.2.2 + scale c i.2))) ≤ ζ ∧ size (centred a.2.2) ≤ ζ ∧ size c ≤ ζ
/-- The challenges as a finite type, so that a query can add one. -/
abbrev Challenge := {c // c ∈ Ball}
/-- `stmsisOne uniformBall`, with the oracle's answers in that type. -/
def stmsisTyped [Nonempty Challenge] (ζ : ℕ) (B : Mat × Vec 6 Fq →
    Prog (Bytes × Vec 6 Fq) (fun _ => Challenge) (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ))) : ℝ :=
  (Env.random fun _ => unif Challenge).Pr do
    let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let (mu, u, z, c) ← B (A, t)
    pure (size (centred u) ≤ ζ ∧ size (centred z) ≤ ζ ∧ size c ≤ ζ ∧ (← call (mu, u + A.app z + scale c t)).1 = c)
/-- Reads a typed challenge as a vector, and passes the private calls on. -/
def typed {M Z I α : Type} : Code I (Two (fun _ : M => Fin 256 → ℤ) fun _ : Z => Out) α I (Two (fun _ : M => Challenge) fun _ : Z => Out) α where
  σ := Unit
  first i := pure (i, ())
  host | .inl m, u => .ask (.inl m) fun c => .ret (c.1, u) | .inr z, u => .ask (.inr z) fun o => .ret (o, u)
  last a _ := pure a
/-- One-to-one codes in one finite group. The code of challenges is not onto a subgroup. `Unrolls` gives the same counts for
each one-to-one code, such as bits under exclusive or. -/
def coded {M Z : Type} : (y : M ⊕ Z) → Two (fun _ => Challenge) (fun _ => Out) y → Out × (Fin 256 → ZMod 3)
  | .inl _, c => (0, fun i => c.1 i)
  | .inr _, o => (o, 0)
end Quantum
