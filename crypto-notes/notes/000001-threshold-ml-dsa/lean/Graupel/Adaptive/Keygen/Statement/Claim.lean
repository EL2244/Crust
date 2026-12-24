import Graupel.Adaptive.Keygen.Statement.Simulator
import Graupel.Adaptive.Keys.Statement.Corollaries
/-! # Graupel with no dealer under adaptive corruption: unforgeability over the ideal engine

This is part (a) of Theorem B in proofs/adaptive-graupel.md from round 23 on, in a coarser form, for one key generation, one
committee and a classical adversary. The bound is a sum over the T uploaders. Each term is the static price of key generation
(Keygen.Whole.Statement.Claim) on the bound after the ideal key generation (Adaptive.Keys.Statement.Claim), for a forger
that guesses this uploader. A message counts as signed at the opening, at the last message or by answered attempts.

The claims differ from Theorem B in these points.
* The constants of the static price are coarser than those of proofs/graupel-keygen.md, as Keygen.Whole.Statement.Claim says, and so is the bound after the ideal
  key generation, which has real keys and pays for a collision of the hash and a search for the key of a pair in each term.
* The proof of Theorem B draws the polynomial of the guessed uploader and its lists late. Here they are drawn at the start.
* The parts that Game lists are ideal, the engine among them, so the terms for the engine and for real messages and keys are not
  here, and neither is the factor for many runs or committees.
* At an advantage of 2 ^ (-128), T = 2, 17 and 67 and the count by answered attempts, MLWE and SelfTargetMSIS both lose 3.2, 6.3
  and 8.2 bits (computed), since the factor 2 ^ 1.21 falls on both. For Theorem B, code/calc/security/adaptive-graupel-keys.py gives 1.8, 4.9 and 6.9 bits for MLWE and 3.0, 6.1 and
  8.1 for SelfTargetMSIS. These figures take the rate 0.9926 of the key test from proofs/graupel.md, and the proved rate 3/4 gives 3.6, 6.7 and
  8.6 bits. A collision of the hash loses 1.5, 4.5 and 6.5 bits, where Theorem B pays for it once.

The PRF of signing is a random oracle, the evaluator must not read the table's seed, and an evaluator that passes no block
meets the premise. The caps on blocks and attempts and the other limits are those of Adaptive.Keys.Statement.Claim. No claim
says that the stored table is true. Resharing, the key file, the count at a release and quantum calls are not covered. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names checks price)
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count)
/-- Marks the calls of oracles and of streams. -/
def isOracle : Call T N F ⊕ Names → Bool | .inl (.move x) => x.isOracle | .inl (.stream _) => true | _ => false
/-- A makes at most qH such calls and at most M other moves. -/
def Counted (A : Adversary T N loads D F c) (qH M : ℕ) : Prop :=
  Law.Calls (isOracle T N F) (A ()) qH ∧ Law.Calls (!isOracle T N F ·) (A ()) M
/-- The forger after the ideal key generation, for an adversary in the game with the one party h. -/
def Solo.forger (h : Party) (B : (solo T N h F c).Adversary) : After.Adversary After.ideal F T N :=
  reseeded T N F ((toIdeal T N h F).run B)
/-- The same for an adversary in Game, under the guess h. -/
def forger (h : Party) (A : Adversary T N loads D F c) : After.Adversary After.ideal F T N :=
  Solo.forger T N F c h (guess T N h F loads D A)
/-- The chance of a forger after the ideal key generation, at the count c. -/
def after (B : After.Adversary After.ideal F T N) : ℝ := After.chance After.ideal F T N Tamper.Release.Answered (c.new T N F) B
/-- The factor 2 ^ 1.21 on key-only forgery stands at the two later counts. -/
def Count.late : Count → Bool | opened => false | _ => true
/-- One statement for all committees, evaluators that do not read the table's seed, and adversaries. -/
def Always (p : ∀ T N loads D (E : Evaluator) (F : Primitives E) c, Adversary T N loads D F c → ℕ → ℕ → Prop) : Prop :=
  ∀ T N loads D E F c A qH M, 2 ≤ T → T ≤ N → N ≤ 128 → IdealKeygen.Blind E → Counted T N loads D F c A qH M → p T N loads D E F c A qH M

/-- **The split.** A win is a win in one of the T games with one party. -/
def Splits : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N loads D F c), T ≤ N → N ≤ 128 → 1 ≤ T →
  forge T N loads D F c A ≤ ∑ h : Party with h.val < T, (solo T N h F c).chance N (others N h) (guess T N h F loads D A)
/-- **One party.** A forger with n calls of any kind in the game with one party gives a forger after the ideal key generation. -/
def OneParty : Prop := ∀ T N (h : Party) (E : Evaluator) (F : Primitives E) c (B : (solo T N h F c).Adversary) (n : ℕ),
  2 ≤ T → T ≤ N → N ≤ 128 → h.val < T → IdealKeygen.Blind E → Law.Calls (fun _ => true) (B ()) n →
  (solo T N h F c).chance N (others N h) B ≤ checks n + price (after T N F c (Solo.forger T N F c h B))
/-- **Both steps.** -/
def ToIdeal : Prop := Always fun T N loads D _ F c A qH M =>
  forge T N loads D F c A ≤ ∑ h : Party with h.val < T, (checks (qH + 6 * M) + price (after T N F c (forger T N loads D F c h A)))
/-- The calls and other moves of each forger. Its work is not counted. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N loads D F c) qH M h,
  Counted T N loads D F c A qH M → After.Bounded F T N (forger T N loads D F c h A) (qH + 6 * M) (M + 1)
/-- **Down to the problems of the signing claim**, for an evaluator that meets the premise of the ideal key generation. -/
def Unforgeable : Prop := Always fun T N loads D E F c A qH M => ∀ ε, 0 ≤ ε → IdealKeygen.Correct E ε →
  forge T N loads D F c A ≤ ∑ h : Party with h.val < T, (checks (qH + 6 * M) +
    price (After.limit F T N (forger T N loads D F c h A) After.drawn After.Ideal.table c.late ε (qH + 6 * M) (M + 1)))
/-- The bound with x in place of the generator's term and y in place of the chance of the key-only forger. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  Always fun T N loads D E F c A qH M => ∀ ε, 0 ≤ ε → IdealKeygen.Correct E ε →
  forge T N loads D F c A ≤ ∑ h : Party with h.val < T,
    let B := forger T N loads D F c h A; let S := After.central F T N B; let n := calls (qH + 6 * M) (M + 1)
    checks (qH + 6 * M) + price (bound n ε (After.advCollision F T N B + n / 2 ^ 256)
      (After.Ideal.table c.late S + x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S)
      ((if c.late then 2 ^ (1.21 : ℝ) else 1) * y ((After.Solver.forger After.drawn F T N c.late).run B)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen
