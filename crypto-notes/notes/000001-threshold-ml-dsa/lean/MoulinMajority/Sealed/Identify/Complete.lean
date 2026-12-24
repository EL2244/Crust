import MoulinMajority.Sealed.Identify.Statement
/-! # Identification under the sealed layer: a failure before the commit point leaves a finding

Within the budget of `Sealed/Layer`, a batch of the coordinator of `Identify/Coordinator` that fails before its commit point leaves a finding,
but for two chances in each batch, which sum to at most 2^-22.88: a dealt source or coin that stops an honest run, and a row of the
audit outside its bound. To the first come the terms of `Sealed/Statement`, since streams of honest pairs must stay hidden until the
first salt. To the second comes a term for calls at that salt before it is sent. One search for a hash of 192 bytes with two inputs
is added once. After the commit point each finding is nonempty by construction. A load or phase that stops with no finding, a phase that
ends with no signature, a spoiled attempt and a batch that gets no request are not counted here: `Identify/Ends` and `Identify/Signs` say what a load or phase with no finding gives.
The event is one empty finding in the whole life, so the bound is 0.14 at 2^20 batches and void at 2^23.

The gains v bound the coordinator and the cheaters as one program that gets each salt by a call. The terms of each batch count n times, for
the cap n on batches. `Identify/Alone` states the bound for the cheaters alone, classical or quantum. `CountedOpened` counts the
calls and steps of this program, where each salt is one step. `Witness/ReplayStatement` has a run that ends in an empty finding, at a table
whose streams are 0. The other limits are those of `Identify/Statement`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Common Common.Threshold
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The calls of oracles among the calls of that program. -/
def marked : Threshold.Move (layered D) ⊕ Shot G → Bool := Sum.elim Threshold.Move.isOracle fun _ => false
/-- The chance of a zero source or of a coin in the set that the check refuses. -/
def sourceChance : ℝ := 2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8
/-- The chance that a row of the audit fails on true messages. -/
def rowChance : ℝ := 1.00001 * 80 * Real.exp (-(2 * 8027 / 500))
def Silent (y : RunSummary G) : Prop := ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty
/-- The bound for gains v. -/
def FailureGivesFinding : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Grows v → v.Bounds marked (B.opened dec n) → Common.Sends marked (B.opened dec n) M →
  let c := n₀ + own G M
  odds dec B n Silent ≤ max 0 (v.search 1 c (1 / 2 ^ 513)) + n * ((√(sourceChance + addedTerm v G c M) + rootTerm v G c M) ^ 2 +
    (√(rowChance + v.freshE 1 c 1 (1 / 2 ^ 512)) + v.freshX 1 c 1 (1 / 2 ^ 512)) ^ 2)
/-- The bound for a classical program with q calls. -/
def FailureGivesFindingClassical : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) (n : ℕ) n₀ M₀ S₀ M (q : ℕ),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → (∀ z, Law.Calls marked (B.opened dec n z) q) → Common.Sends marked (B.opened dec n) M →
  let c := n₀ + own G M
  odds dec B n Silent ≤ (q + c) / 2 ^ 513 + n * (1 / 2 ^ (22.88 : ℝ) + addedTerm (.counted q) G c M + (q + c) / 2 ^ 512)
/-- If each answer of the cheaters makes at most q calls and m other moves, the program makes a bounded number of each in a round. -/
def CountedOpened : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n q m,
  (∀ x s, Law.Calls Threshold.Move.isOracle (B.act x s) q) → (∀ x s, Law.Calls (!·.isOracle) (B.act x s) m) →
  (∀ z, Law.Calls marked (B.opened dec n z) (rounds n * (4 * G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11 + 5 * q))) ∧
    Common.Sends marked (B.opened dec n) (rounds n * (2 * G.n + 5 * (m + 1)))
end MoulinMajority.Sealed.Identify
