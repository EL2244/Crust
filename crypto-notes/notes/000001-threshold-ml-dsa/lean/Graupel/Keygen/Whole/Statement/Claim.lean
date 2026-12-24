import Graupel.Keygen.Whole.Statement.Simulator
import Graupel.Statement.IdealKeygen.Seeds
/-! # Graupel with no dealer: unforgeability over the ideal engine

This is Theorem 1 of proofs/graupel-keygen.md from Game 3 on, for one key generation, one committee, static corruption of
fewer than T parties and a classical adversary. A message counts as signed once all honest signers have answered one
attempt on the same pad inputs. The terms of Games 1 to 3 and the factor for many runs are not covered, and Game lists the
parts that are ideal. Keygen/Program has the step from the lattice engine to the ideal one, and
Keygen/Program/Dealerless joins the two steps, with its own figures.

Three constants are coarser than those of proofs/graupel-keygen.md, so its figures do not follow: 2 ^ (-13.4) for 2 ^ (-17.90) in the first
factor, 2 ^ (-11.87) for 2 ^ (-12.44) in the second, and 2 ^ (-133.3) for 2 ^ (-135.4) inside the power. The term for the
checks is smaller, 2 ^ (-130.5) for 2 ^ (-130.16). At x = 2 ^ (-128) the bound is 2 ^ (-127.35), where the terms of that file give
2 ^ (-127.40). With all advantages at zero it is 2 ^ (-129.35) at ε = 2 ^ (-130.91), up to 2 ^ 100 calls and 2 ^ 64 messages,
and 2 ^ (-125.3) at 2 ^ 128 calls (computed). The terms on the PRF and the hash lie inside the price, and the caps of 2 ^ 64
blocks and 2 ^ 60 attempts are those of the signing claim. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Checks (P')
open IdealKeygen (forgeTied reseeded Blind)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
/-- The law of the table's seed given ρ, when both are read from one uniform coin. -/
def seeds (ρ : Key) : PMF Key := (given (unif Coin) fun ω => ω.bytes 10 = ρ).map (·.bytes 12)
/-- Marks the calls of oracles and of streams. -/
def isOracle : Call T N F ⊕ Names → Bool | .inl (.inl x) => x.isOracle | .inl (.inr (.inl _)) => true | _ => false
/-- A makes at most qH such calls and sends at most M messages. -/
def Counted (A : Adversary T N C loads F) (qH M : ℕ) : Prop :=
  Law.Calls (isOracle T N F) (A ()) qH ∧ Law.Calls (!isOracle T N F ·) (A ()) M
/-- The adversary after the ideal key generation, first with the two seeds from one coin and then with seeds drawn apart. -/
def tied (A : Adversary T N C loads F) : IdealKeygen.Adversary F T N := (toIdeal T N C loads F).run A
def untied (A : Adversary T N C loads F) : IdealKeygen.Adversary F T N := reseeded seeds F T N (tied T N C loads F A)
/-- The MAC check, false items, the tails, and streams that are read before their coins open, for n calls and messages. -/
def checks (n : ℝ) : ℝ := 2 / P' ^ 3 + 2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 ^ (-138.9 : ℝ) + 3 * n / P' ^ 12
/-- The price of hints, shifts and the rounding of Γ, on the chance x after the ideal key generation. -/
def price (x : ℝ) : ℝ :=
  Real.exp (2 ^ (-13.4 : ℝ)) * (Real.exp (640 * 2 ^ (-11.87 : ℝ)) * (x + 2 ^ (-133.3 : ℝ))) ^ (639 / 640 : ℝ)
/-- A forger after key generation gives a forger after the ideal key generation. -/
def ToIdeal : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → Counted T N C loads F A qH M →
  forge T N C loads F A ≤ checks (qH + M) + price (forgeTied seeds F T N C (fun _ _ _ _ _ => True) (tied T N C loads F A))
/-- The test before the reduction's choice always passes, so no program has to run it. -/
def Chooses : Prop := ∀ P, ∀ x ∈ (prepare P).support,
  (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed
/-- The calls and messages of that forger. Its work is not counted. It inverts real matrices of size up to 61,440 and draws
from Klein's sampler, also in the sampler that it names, which takes about 2 ^ 51 products of exact reals (estimated). It
runs the test loads as given, once for each honest party. It draws the table's seed given ρ, and the first coin given both
seeds, which takes one inverse modulo 2 ^ 256. -/
def Costs : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F) (qH M : ℕ),
  Counted T N C loads F A qH M → ∀ B ∈ [tied T N C loads F A, untied T N C loads F A], ∀ y,
    Law.Calls (IdealKeygen.isOracle F T N) (B y) (qH + 3 * M) ∧ Law.Calls (!IdealKeygen.isOracle F T N ·) (B y) (M + 1)
/-- Down to the problems of the signing claim, for an evaluator that does not read the table's seed and that meets the
premise of the ideal key generation. -/
def Unforgeable : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Blind E → IdealKeygen.Correct E ε → Counted T N C loads F A qH M →
  let B := untied T N C loads F A
  forge T N C loads F A ≤ checks (qH + M) + price (bound (calls (qH + 3 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.machinery F T N C B) (IdealKeygen.core F T N C B))
/-- For up to 2 ^ 256 calls and messages the checks cost 2 ^ (-130.5), and the price is about half a bit at 2 ^ (-128). -/
def Figures : Prop := (∀ n : ℝ, n ≤ 2 ^ 256 → checks n ≤ 2 ^ (-130.5 : ℝ)) ∧ price (2 ^ (-128 : ℝ)) ≤ 2 ^ (-127.49 : ℝ)
end Graupel.Keygen.Whole
