import Quantum.Lift.Statement.Ladder
import Quantum.Lift.Statement.Cells
import Quantum.Lift.Statement.Prf
import Quantum.Borrow.Statement
/-! # SelfTargetMSIS with one oracle, by a solver that holds no other

The solver of OneOracleQuantum reads private cells in superposition. Here it reads each cell from 11 answers of its own
oracle of challenges, at points that it keeps free. The ranking, the readings of Cells and the names of the points are
written out. Four steps are defined by choice: parse, the inverse of short, the test for a short string,
and the decoding of answers in an unrolled circuit. Statement/Maps gives their written forms, the last for a code in bits, and names the two constants that are chosen. The solver still
holds the key of the permutation E. With the whole table as the key the term for E is 0 and the solver reads 2^384
entries. So the bound is read at a family with a short key, which no claim names: its term is an assumption.

The distinguisher against E has no oracle to borrow from. It reads its cells and challenges from one private oracle with
uniform values below N, such as 512 bytes. So the term for E is its security beside a random oracle. A PRF in that place would need a
distinguisher that holds a uniform permutation, and no claim here takes that step. Functions that are independent on few
points do not serve, since the private domain is infinite as stated. Gates and time are not counted. -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Finset Function Borrow
/-- The number below #Ball^11 that 11 challenges spell. -/
def spell (cs : Fin 11 → Challenge) : ℕ := ∑ i, Ranking.index 256 49 (cs i).1 * #Ball ^ (i : ℕ)
/-- A code for an integer that shows its own end: two bytes for 0, and three for 1 and -1. -/
def coefficient (a : ℤ) : Bytes := (if a < 0 then 2 else 3) :: (List.replicate a.natAbs 1 ++ [0])
def nameOf : Place × Fin 11 → Bytes
  | ((x, none), i) => i.castLE (by omega) :: 0 :: x
  | ((x, some c), i) => i.castLE (by omega) :: 1 :: ((List.ofFn c).flatMap coefficient ++ x)
/-- Long messages get one more byte, and the cells stand at long messages that end in 1. -/
def moveAt (y : Bytes × Vec 6 Fq) : Bytes × Vec 6 Fq := (longer 2000 y.1, y.2)
def spotAt (z : Place × Fin 11) : Bytes × Vec 6 Fq := (nameOf z ++ List.replicate 2000 0 ++ [1], 0)
def Roomy : Prop := Injective (Sum.elim moveAt spotAt)
def room (apart : Roomy) : Room (Bytes × Vec 6 Fq) Challenge Place fun _ => Out :=
  ⟨11, moveAt, spotAt, fun z cs => read z (spell cs), apart⟩
/-- The distinguisher's challenges and cells, from uniform numbers. -/
def told (N : ℕ) : (z : (Bytes × Vec 6 Fq) ⊕ Place) → Fin N → Two (fun _ => Fin 256 → ℤ) (fun _ => Out) z
  | .inl _, m => Ranking.nth (m % #Ball)
  | .inr z, m => read z m
attribute [local irreducible] Ball in
/-- Reads an answer of the published oracle as a challenge. -/
def asChallenge [Nonempty Challenge] (m : Bytes × Vec 6 Fq) : Ladder.One Challenge :=
  (fun c => if h : c ∈ Ball then ⟨c, h⟩ else Classical.arbitrary Challenge) <$> call m
/-- **The published problem, from a quantum solver for the standard's form.** C has routines of 22 calls, so 44 q queries in
44 d layers once they are unrolled under any one-to-one code, and no oracle but that of the problem. These counts are
not tight: one answer takes 12 calls. The loss passes 1 near q = 2^127. With no cap on depth the bound ends sooner,
since the solver makes 44 q queries. T has 6 q single queries by Unrolls. -/
def Alone : Prop := ∀ (ζ : ℕ) (K : Type) [Fintype K] [Nonempty K] [Nonempty Challenge] (E : K → Equiv.Perm Seed)
  (A : Attacker ((Rho × Mat) × Vec 6 Fq) Bytes (fun _ => Out) World.Target) (q d h N : ℕ) [NeZero N] (apart : Roomy) b,
  1 ≤ ζ → 256 ^ 512 ≤ N → A.Caps (fun _ => true) 1 q d h → let D : ℝ := 2 * q + h + 2
  let A' := A.around (fun i : Mat × Vec 6 Fq => (fun rho => (((rho, i.1), -i.2), ())) <$> sample (unif Rho)) fun a _ => pure a
  let B := ((A'.through (two.merge named E)).around (fun i => pure (i, i)) fun r i =>
    pure (r.1.1, spread r.1.2.1 - (i.1.app r.1.2.2 + scale r.2 i.2), r.1.2.2, r.2)).inside typed
  let C := (B.trimmed (fun _ => true) b (4 + 2 * h)).inside ((room apart).code _ fun r => (longer 2000 r.1, r.2))
  let T := ((A'.through (two.teller named (unif _) (good ζ) uniformBall)).trimmed (fun _ => true) False (6 + 3 * h)).inside
    (reading (W' := fun _ => Fin N) id (told N))
  World.rom.stmsis ζ ζ (curry A.shadow) ≤ stmsisOne uniformBall ζ (fun M t => (C.shadow (M, t)).via asChallenge) +
    TwoStep.sprp E (aside (fun _ => unif (Fin N)) (T.shadow ())) + D / 2 ^ 156 + D ^ 2 / 2 ^ 392 + D ^ 3 / 2 ^ 383 ∧
  C.Caps (fun _ => true) 22 q d (44 + 22 * h) ∧
  (∀ (V : Type) [Fintype V] [AddCommGroup V] (code : Bytes × Vec 6 Fq → Challenge → V), (∀ x, Injective (code x)) →
    let U := C.unrolled (fun _ => true) code 22
    U.Usual (fun _ => true) code (44 * q) (44 * d) (44 + 22 * h) ∧ stmsisOne uniformBall ζ (fun M t => (C.shadow (M, t)).via asChallenge) =
      stmsisOne uniformBall ζ fun M t => (U.shadow (M, t)).via asChallenge) ∧
  T.Caps (fun _ => true) 3 q d (6 + 3 * h)
/-- The loss at four sizes of D, without the term for the permutation. The last two matter only under a cap on depth. -/
def AloneSizes : Prop := let loss (D : ℝ) := D / 2 ^ 156 + D ^ 2 / 2 ^ 392 + D ^ 3 / 2 ^ 383
  loss (2 ^ 66) ≤ 1 / 2 ^ 89 ∧ loss (2 ^ 100) ≤ 1 / 2 ^ 55 ∧ loss (2 ^ 114) ≤ 1 / 2 ^ 40 ∧ 1 ≤ loss (2 ^ 128)
end Quantum.Cells
