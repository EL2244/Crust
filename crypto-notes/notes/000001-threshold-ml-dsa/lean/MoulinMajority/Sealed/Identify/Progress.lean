import MoulinMajority.Sealed.Identify.Batch
import MoulinMajority.Live.Hints.Fails
/-! # Identification under the sealed layer: few phases miss

A miss is a phase in the coordinator's log, so with no finding, that holds the least attempt of its batch that is not void and gives no valid signature for it.
In the specification a miss is an attempt. Here it is a phase, which counts also if it signs with another attempt.
The last of n batches has no phase, so k misses on one message cost C(n - 1, j) ρ^j / C(k, j) for each j ≤ k, where ρ bounds the chance that an attempt fails on the draws of `Live/Attempt`. The cheaters may supply
draws, copy processes within the budget, run sessions of their own, stop phases and pick keys, attempts and requests. To the bound come the terms of the layer, a term for each run whose
dithers are not typical, ε for each start of a key generation, two collisions and a term for guessed salts. `ProgressProved` takes ρ = 1 - 2^-16 from `Live/Hints`. The value
0.672 rests on the computed premise on hints of `Live/Attempt`.

Limits. The claim bounds misses. It does not say that a phase starts or ends, it is not joined to the bound on failed sets, and so it is no claim that a signature comes. The cheaters pick
each request: no request, another message or a list without the least attempt gives no finding and no miss, and so does a batch whose attempts are all void. A miss counts only in a batch whose 2 f + 1 rounding parties, its least parties, are
honest. At an odd threshold these are all its signers outside the wide mode, and in a plain batch they are the dealers. So this is a claim on honest rounding parties under a hostile
network, supplied draws and copies, and it is void for each batch with a cheater among them. False rounding that passes the audit is outside. `Identify/Refusals` bounds refused attempts beside any cheaters.
The ratio of binomials counts the subsets of j batches that all miss, and n counts all batches, also those that fail with a finding. One session outside the budget voids the event. One attempt counts in each batch, so the
bound gives no rate. The message is fixed before the game. The coordinator and the cheaters are one classical program, and there is no quantum form. The bound is void once k is at most ρ (n - 1):
at ρ = 0.672 and n = 129 it is 2^-26 for 120 misses, 2^-20 for 112 and void for 86. Beside 49 or 967 other batches it is 2^-20 for 218 or 2,417 misses. These are the caps on failed sets
of `Identify/Statement` at 17 of 25 and 86 of 128, which hold only if at most N - T parties cheat, are late or refuse, and the claims are not joined. The figures are those of `ProgressFigures`, at 128 machines and
2^48 steps, and no run shows more than one miss. At ρ = 1 - 2^-16 it falls under 1/2 for k = n - 1 from about 45,500 batches on (computed), and it is 2^-11 beside 49 other batches at
n = 2^23 + 1 and beside 967 at n = 2^27 + 1, where the floor below leads.
At the proved values the bound is never under 2^-20 for each start of a key generation, which is 2^-12 at 256 starts and void at 2^20. The coordinator's rule takes the least
members and, while there is no dispute pair, changes its set on a finding alone. So one cheater among them that leaves no finding can void the event for the whole life. The term for dithers is 2^-27 at 2^48 steps, where it leads in the figure for 120 misses, and 2^-19 at 2^56 steps. The verifier is the internal one with 55 hints. The row is the small one. Key runs and phases of three or four rounds are outside. The other
limits are those of `Identify/Statement` and `Identify/Ends`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room answered)
open MoulinMajority.Correct (offset assemble)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The lists accept attempt τ, and the stock verifier accepts the signature that Identify/Signs forms from them. -/
def Outcome.valid (τ : ℕ) : Outcome G → X Prop
  | .load .. => pure False
  | .phase t _ p part ts m got => do
    let A ← call (Ora.a p.key.rho); let mu ← answered (.spend p.key A m)
    let wt (τ : ℕ) := (ts.idxOf? τ).map fun n => enc' 14 fun k => (got.getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k
    let pick ← answered (.offsets t.row A mu wt)
    let live := ts.filter (pick · ≠ none); let taken := live.filter fun τ => (got.getD 4 0 (live.idxOf τ)).1 = 1
    let (some y, some w) := (pick τ, wt τ) | pure False
    let σ := assemble (p.key.pk A) w y ((fun k : Fin (5 * 256) => (got.getD 5 0 (1280 * taken.idxOf τ + k)).2) + offset y.k + (part τ).1)
    let ok ← KeyOnly.accepts hash 55 (p.key.pk A) m σ
    pure (τ ∈ taken ∧ ok)
/-- The least attempt of the batch that is not void. -/
def firstLive (q : Party G → Desk G V) (t : Task G) (c : Party G → ℕ) : Option ℕ := (List.range 32).find? (toldAt q t c · ≠ none)
/-- A miss on the message m: a phase on m, in a batch with honest rounding parties, that holds the least attempt of its batch that is not void, and gives
no valid signature for it. Another attempt of the phase may sign. -/
def Outcome.misses (q : Party G → Desk G V) (m : Bytes) : Outcome G → X Prop
  | .load .. => pure False
  | e@(.phase t c _ _ ts msg _) => (firstLive q t c).elim (pure False) fun τ => (fun ok => msg = m ∧ Rounds t ∧ τ ∈ ts ∧ ¬ ok) <$> e.valid τ
/-- The chance of at least k misses on m in the log, within the budget. -/
def missing (dec : Reader G) (B : Cheaters D) (n : ℕ) (m : Bytes) (k : ℕ) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt
  (fun y g => (fun l => k ≤ l.countP (decide ·) ∧ Budget g.log) <$>
    (y.1.2.mapM (Outcome.misses (fun i => (g.state i).2) m)).via fun z => .ask (.inl z) .ret) (B.kept dec n)
/-- The least honest party starts a key generation. -/
def startsKey : Move G → Bool | .start j t => decide (t.IsLeader j ∧ t.cap.1 = 0) | _ => false
/-- The bound over ideal channels, for subsets of j among k batches that miss, N moves, R starts of runs and r starts of key generation. -/
def missBound (G : Setup) (n k j N R r : ℕ) (ρ ε : ℝ) : ℝ := blameError G +
  samplerFactor G * (n.choose j * (ρ + (N + 1) / 2 ^ 368) ^ j / k.choose j + R / 2 ^ 82 + r * (ε + 1 / 2 ^ 198 + N / 2 ^ 241))
/-- The whole bound: that over ideal channels, the terms of the layer, two collisions, and guessed salts. -/
def progressError (G : Setup) (n k j q n₀ M₀ S₀ r M : ℕ) (ρ ε : ℝ) : ℝ := let c := n₀ + own G M; let v := Gains.counted q
  missBound G (n - 1) k j (q + c + moves M₀ M) (S₀ + min G.n 128 * M) r ρ ε + addedTerm v G c M + (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) +
    n * G.maxRuns / 2 ^ 512
/-- If an attempt fails with chance at most ρ, for all but a share ε of matrices and keys, then k misses among at most n batches cost this bound, for each j ≤ k. -/
def Progress : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) m n k j q n₀ M₀ S₀ r M (ρ ε : ℝ), G.Ok → j ≤ k →
  Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reads D dec → Reported D → 0 < ρ → 0 ≤ ε → Live.FailsFit (.ofReal ρ) (.ofReal ε) →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.kept dec n z) q) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  missing dec B n m k ≤ progressError G n k j q n₀ M₀ S₀ r M ρ ε
/-- With no computed premise: an attempt succeeds with chance at least 2^-16, for all but a share 1.001 · 2^-20 of matrices and keys. -/
def ProgressProved : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) m n k j q n₀ M₀ S₀ r M, G.Ok → j ≤ k →
  Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reads D dec → Reported D →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.kept dec n z) q) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  missing dec B n m k ≤ progressError G n k j q n₀ M₀ S₀ r M (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20)
/-- The bound among 128 machines, at 2^128 calls, 2^48 steps and 256 starts of key generation. -/
def ProgressFigures : Prop := ∀ G : Setup, G.n = 128 → G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 →
  let e (n k j : ℕ) := progressError G n k j (2 ^ 128) (2 ^ 40) (2 ^ 40) (2 ^ 20) 256 (2 ^ 48)
  e 33 32 32 0.672 (1 / 2 ^ 40) ≤ 1 / 2 ^ 18 ∧ e 129 120 104 0.672 (1 / 2 ^ 40) ≤ 1 / 2 ^ 26 ∧ e 129 112 80 0.672 (1 / 2 ^ 40) ≤ 1 / 2 ^ 20 ∧
    (∀ j ≤ 86, 1 ≤ e 129 86 j 0.672 (1 / 2 ^ 40)) ∧ e 268 218 118 0.672 (1 / 2 ^ 40) ≤ 1 / 2 ^ 20 ∧ e 3385 2417 436 0.672 (1 / 2 ^ 40) ≤ 1 / 2 ^ 20 ∧
    e (2 ^ 20 + 1) (2 ^ 20) (2 ^ 20) (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20) ≤ 1 / 2 ^ 11 ∧ e (2 ^ 23 + 1) (2 ^ 23 - 49) (2 ^ 22) (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20) ≤ 1 / 2 ^ 11 ∧
    e (2 ^ 27 + 1) (2 ^ 27 - 967) (2 ^ 26) (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20) ≤ 1 / 2 ^ 11
end MoulinMajority.Sealed.Identify
