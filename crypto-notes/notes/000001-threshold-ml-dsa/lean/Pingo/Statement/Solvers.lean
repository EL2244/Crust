import Pingo.Statement.Whole
import Pingo.Statement.Programs
import Common.Ladder.Statement.Pruned

/-! # Pingo: the calls of the solvers, against the protocol with its engine

**What is counted.** The only oracle of a key-only forger is the hash of FIPS 204, and the claims count its calls on each path. The
protocol's own hashes (digests, twist, pads, covers, locks, folding, views and the chain) are tables of the forger. No claim counts their
entries, or the reads of known bits. The bound is built from all calls of oracles, so it has slack. For an adversary with at most `q` calls of
oracles, `m` steps of honest parties, `w` attempts counted at each start and `a` counted once for each list of step 2, it is
`q + m + 2¹² (w + a + m + 1) + (2²⁴ + 66) a`, with a pick loop of `2¹⁸` rounds. At `m ≤ 2⁸⁰`, `w ≤ 2⁷⁷` and `a ≤ 2⁷²` this is at most `q + (15/14) 2⁹⁶`.

**The forgers.** The claims with exact draws run `forger`, or `forgerLooped` if they write the loop. The claims under the integer
programs run `fixedForger` or `fixedLooped`. In front of the test stands a step that takes the sample of MLWE. The last clause of
`Ramp.Embeds` counts the calls of the reduction in `Ramp`. The two programs `planting` call no hash by reading, and `rounded` and `normalForm`
are chances of acceptance, for which no count can be stated. Claims with a pick loop of another length get no count of their solvers here.

**The loop is not priced.** A tilted draw calls no oracle, so the count holds for any such draw, at any depth `k` and any number `n` of trials. At
`2⁷²` attempts the work of the trials passes the calls that the forger adds. By hand it is `2¹⁰⁰` to `2¹¹²` products in the mean at the listed
depths (`Statement/Written`), and it grows as `2^k`. -/
noncomputable section
namespace Pingo
open Common Common.Threshold Coin Scores JointTest

/-- The bound on the calls of a key-only forger that runs an adversary with the counts `N`. -/
def Budget.forging (N : Budget) : ℕ := N.relayed.calls + (64 * (2 ^ 18 + 1) + 2) * N.a

/-- The forger `B` makes at most `Q` calls of the hash, the test in the solvers of MLWE four more, and the solver of SelfTargetMSIS three
more. That solver gives one for the published form, with at most `Q + 5` calls of that problem's one oracle, at the price `oracleLoss (Q + 3)`.
This count is for the solver with the branches of chance zero cut off (`prune`). The cut may be hard to compute, and it changes no chance
(`Ladder.PruneIsIdle`). -/
def Counted {K : Type} (B : K → (Rho × Mat) × Vec 6 Fq → Common.P (Bytes × Sig)) (Q : ℕ) : Prop :=
  (∀ o key, Law.Calls (fun _ => true) (B o key) Q) ∧ (∀ o a t, Law.Calls (fun _ => true) (accepting B o a t) (Q + 4)) ∧
  ∀ known, let S := solving known B; let S' := Ladder.toOne fun a t => prune (S a t)
    (∀ a t, Law.Calls (fun _ => true) (S a t) (Q + 3)) ∧ (∀ A t, (S' A t).Calls (fun _ => true) (Q + 5)) ∧
    World.rom.stmsis65 S ≤ Ladder.stmsisPublished S' + Ladder.oracleLoss (Q + 3)

/-- **With exact draws**, for the tilted draw as one step and as a loop. -/
def SolverCallsLooped : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget) (k n : ℕ), Γ.row ∈ rows → N.Covers A →
  Counted (forger C h some (relay C A) N.relayed (2 ^ 18)) N.forging ∧
  Counted (forgerLooped C h some (relay C A) N.relayed (2 ^ 18) k n) N.forging
/-- **Under the integer programs**, the same. -/
def SolverCallsFixed : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget) (k n : ℕ), Γ.row ∈ rows → N.Covers A →
  Counted (fixedForger C h some (relay C A) N.relayed (2 ^ 18)) N.forging ∧
  Counted (fixedLooped C h some (relay C A) N.relayed (2 ^ 18) k n) N.forging
/-- **The price of the published form**, which no bound on forgery includes. At the caps it is at most `1.001 · 2⁻¹²⁸` for `q ≤ 2¹²⁸`, far under the
free part `2⁻⁹¹` of the figures. At the count for a budget of `2⁷²` attempts the term is above `2⁻¹⁹²`, the floor of `y`, also for `q = 0`, where it is under
`2⁻¹⁹¹`. This is the term at the worst case, and no lower bound on the loss. -/
def PublishedPrice : Prop := ∀ N : Budget, N.m ≤ 2 ^ 80 → N.w ≤ 2 ^ 77 → N.a ≤ 2 ^ 72 →
  14 * N.forging ≤ 14 * N.q + 15 * 2 ^ 96 ∧ (N.q ≤ 2 ^ 128 → Ladder.oracleLoss (N.forging + 3) ≤ 1.001 / 2 ^ 128) ∧
  (N.a = 2 ^ 72 → 1 / 2 ^ 192 < Ladder.oracleLoss (N.forging + 3)) ∧ (N.q = 0 → Ladder.oracleLoss (N.forging + 3) < 1 / 2 ^ 191)
end Pingo
