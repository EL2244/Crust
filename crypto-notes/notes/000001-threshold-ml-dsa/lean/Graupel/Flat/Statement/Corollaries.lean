import Graupel.Flat.Statement.Costs
import Graupel.Flat.Statement.Reductions.Key
import Graupel.Statement.Corollaries
/-! # Flat Graupel: the bound on forgery with two terms replaced

The bound has a term on the generator and a term on key-only forgery of ML-DSA-65. The claims here put decision LWE
modulo 769 in place of the first, and MLWE and SelfTargetMSIS at ML-DSA-65's own parameters in place of the second, as
Graupel.Statement.Corollaries does for the base form. In the first three claims the factor 2 ^ 1.21 falls on the whole
term that replaces key-only forgery, so on MLWE too. AsWritten takes the step to MLWE first, so the factor falls on
SelfTargetMSIS alone. All other terms, the model and the premise on the evaluator are those of Unforgeable.

A block has nine residues at each slot, so it is 2,304 samples of the generator's game (Graupel.Generator.Statement). The
LWE problem has dimension 767 and noise from a ramp on 16 values. At the cap of 2 ^ 64 blocks each of its 60 solvers
takes up to 2 ^ 75.2 samples. Since the noise is bounded, that count is part of the assumption. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold

/-! ## From blocks to LWE -/
namespace Blocks
open Graupel.Generator Graupel.Generator.Blocks
/-- A program that tells real blocks from ideal ones. -/
abbrev Teller := Prog Unit (fun _ => Streams × Clear) Bool
/-- One block from 2,304 samples: the base's block from 2,048, and one more for the ninth residue at each position a, on
the orbit of a and with the quarter as its map. -/
def block : Prog (Query 769 16 60 2 ℤ) (fun _ => Answer 769 767 60 ℤ) (Streams × Clear) := do
  let y ← Generator.Blocks.block
  let z ← each 256 fun a => call (⟨a / 128, by omega⟩, fun _ => arcsQuarter)
  pure ((y.1, streamsOf (fun _ a => (z a).1) 0), y.2, fun r a => (z a).2 r)
/-- The reduction to LWE for row h. It runs D once and answers each of its calls with one block. -/
def toLwe (h : Fin 60) (D : Teller) : Prog Unit (fun _ => Sample 769 767) Prop :=
  reduction h ((D.via fun _ => block).bind fun b => .ret (b = true))
/-- The sum of 60 advantages against LWE, one for each row of a block, and the chance that one of the 120 secrets is zero. -/
def advLwe (D : Teller) : ℝ := ∑ h, |lweRamp 769 767 16 (toLwe h D)| + 120 / 769 ^ 768
/-- Within the cap on blocks, the advantage against the generator is at most this sum. Each reduction asks for 2,304
samples a block. -/
def Claim : Prop := ∀ D : Teller, (Asks D (2 ^ 64) → Graupel.advantage Flat.generator D ≤ advLwe D) ∧
  ∀ m h, Asks D m → Asks (toLwe h D) (2304 * m)
end Blocks

/-! ## The claims -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- The terms on lattice problems that stay. -/
def staying : ℝ := advOpening F T N C A + advCircular F T N C A + advLast F T N C A + advLock F T N C A +
  2 ^ 60 * advUnlock F T N C A
/-- The bound with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N C A ≤ bound (calls qH M) ε (advPrf F T N C A + advCollision F T N C A)
    (staying F T N C A + x ((Signer.toBlocks caps).run (tableless F T N C A) ()))
    (2 ^ (1.21 : ℝ) * y ((Signer.toForger caps).run (freshBlocks F T N C A)))
/-- The bound with LWE in place of the generator. -/
def FromLwe : Prop := UnforgeableWith Blocks.advLwe (World.rom.nma65 true)
/-- The bound with ML-DSA-65's own lattice problems in place of key-only forgery. -/
def FromLattices : Prop := UnforgeableWith (advantage generator) advLattices
/-- Both replacements together. -/
def FromLweAndLattices : Prop := UnforgeableWith Blocks.advLwe advLattices

/-! ## The form with the step to MLWE first -/
/-- The solver for MLWE simulates all attempts with no key, and accepts if the adversary has forged. -/
def keySolver : World.rom.Distinguisher (Vec 6 Fq) := curry ((Signer.toKey caps).run (freshBlocks F T N C A))
/-- The solver for SelfTargetMSIS runs the key-only forger on a uniform t, and reads its solution off the forgery. -/
def targetSolver : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target :=
  Ladder.toStmsis .rom true ((Signer.toForger caps).run (freshBlocks F T N C A))
/-- The bound with LWE in place of the generator and with ML-DSA-65's own MLWE and SelfTargetMSIS, and the count of the
two solvers' calls of the hash. -/
def AsWritten : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
  (qH M : ℕ), Bounded F T N A qH M →
  (∀ ε, T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
    forge F T N C A ≤ bound (calls qH M) ε (advPrf F T N C A + advCollision F T N C A)
      (staying F T N C A + Blocks.advLwe ((Signer.toBlocks caps).run (tableless F T N C A) ()))
      (|World.rom.mlwe65 (keySolver F T N C A)| + 2 ^ (1.21 : ℝ) * World.rom.stmsis65 (targetSolver F T N C A))) ∧
  ∀ a t, Asks (keySolver F T N C A a t) (qH + 2 ^ 13 * (M + 2)) ∧ Asks (targetSolver F T N C A a t) (qH + 2 ^ 13 * (M + 2))
end Graupel.Flat
