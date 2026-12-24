import Common.Ladder.Statement.Published
/-! # The step to the published form of SelfTargetMSIS, with calls counted on the support

The claims of `Statement/OneOracle`, for the same solver `toOne`, where calls are counted on the branches of positive probability, for any answers (`Law.Calls`).
Premise and conclusion both use this count, so the solver that is named is `toOne B` itself, with no cut as in `Statement/Pruned`. The hash is a random oracle, the matrix
is uniform, and the solvers are classical, since the reduction keeps a table of the hash.

**Not counted.** Running time and the size of the table (two entries of 256 bytes for a call) are not counted. One draw of the reduction is exact and has no program: in `merged`, an
answer that SampleInBall maps to a given challenge. It conditions on an event of chance about `2^-225.3`, so plain rejection would cost as much as a generic attack. By reading, it can be made by undoing the
49 steps of SampleInBall from the last to the first, where each step picks its place uniformly among the nonzero ones, by placing rejected bytes as in one fresh
run that ends, and by drawing the 15 spare sign bits and the unread bytes. `Common.BallInverse.claim` (`Quantum/Lift/Statement/BallInverse`) has a program for
this recipe at challenges of weight 49, whose mass at each point is at least `1 - 2⁻⁴⁰⁰` times that of the exact draw, and `Statement/UniformDraws` joins it to this step.

**The price** `oracleLoss n` is `(n + 2)² / 2³⁸⁴ + (n + 3) / 2⁴⁰⁰`. It is near `2⁻²⁵⁶` at `2⁶⁴` calls, `2⁻¹²⁸` at `2¹²⁸` and `2⁻²⁴` at `2¹⁸⁰`, and it reaches 1 at `2¹⁹²`. The first term is for a collision
on the 48 bytes of `c~`, and it is the larger one at each count. The second term is for the 256 bytes that SampleInBall reads here, and it moves the oracle of the problem alone. The verifier of a game keeps the
cap, and the step to a verifier that reads on costs at most about `n / 2⁴⁰⁰` more for `n` calls (by reading), which no bound includes. -/
noncomputable section
namespace Common.Ladder

/-- **One oracle.** This holds at each norm bound of at least 1, for a solver with at most `n` calls of the hash. The answers of the one oracle have the distribution of SampleInBall on 256 uniform bytes. -/
def OneOracleOnSupport : Prop := ∀ (ζ n : ℕ) (B : Rho × Mat → Vec 6 Fq → P World.Target), 1 ≤ ζ →
  (∀ a t, Law.Calls (fun _ => true) (B a t) n) →
  World.rom.stmsis ζ ζ B ≤ stmsisOne ballLaw ζ (toOne B) + (n + 2) ^ 2 / 2 ^ 384 ∧
  ∀ A t, Law.Calls (fun _ => true) (toOne B A t) (n + 2)
/-- The oracle of the published problem may be taken uniform on the challenges of weight 49. -/
def UniformBallOnSupport : Prop := ∀ (ζ n : ℕ) B, (∀ A t, Law.Calls (fun _ => true) (B A t) n) →
  stmsisOne ballLaw ζ B ≤ stmsisOne uniformBall ζ B + (n + 1) / 2 ^ 400
/-- **The published form.** A solver of ML-DSA-65's form with two calls gives a solver of the published form, whose oracle is uniform on the challenges of weight 49. -/
def PublishedOnSupport : Prop := (∀ (n : ℕ) (B : Rho × Mat → Vec 6 Fq → P World.Target), (∀ a t, Law.Calls (fun _ => true) (B a t) n) →
    World.rom.stmsis65 B ≤ stmsisPublished (toOne B) + oracleLoss n ∧ ∀ A t, Law.Calls (fun _ => true) (toOne B A t) (n + 2)) ∧
  oracleLoss (2 ^ 128) ≤ 1.001 / 2 ^ 128 ∧ oracleLoss (2 ^ 181) ≤ 1 / 2 ^ 21 ∧ 1 ≤ oracleLoss (2 ^ 192)
end Common.Ladder
