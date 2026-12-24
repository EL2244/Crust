import MoulinMajority.Sealed.Identify.BatchForms
/-! # Identification under the sealed layer: few attempts are refused

A refusal is a phase in the coordinator's log, so with no finding, that holds the least attempt of its batch that is not void, and whose lists do not accept it: no challenge passes
the filter, or the rejection test refuses. Among at most n batches, k refusals on one message cost C(n - 1, j) / C(k, j) times about 0.6178^j for each j ≤ k, where 0.6178 is a proved cap on the chance of a refusal
on the draws of `Live/Attempt`, a part of the 0.622 printed there. This holds beside at most f cheaters in each committee, who may deal, round and sign, in plain and packed batches, with no computed premise. So cheaters who
leave no finding cannot raise the chance that these attempts are refused above this cap, by false dealt values, products or noise. The cap is not tight: the specification computes that an
honest attempt fails with chance 0.42, so a rise from there is not excluded. To the bound come the terms of the layer, 2^-198 and the calls over 2^241 for each
start of a key generation, two collisions and a term for guessed salts.

Limits. An accepted attempt need not give a valid signature: false rounding that passes the audit can spoil it with no finding, and `Identify/Progress` bounds this only for honest rounding
parties. The claim does not say that a phase starts or ends. The cheaters pick each request: no request, another message or a list without the least attempt gives no finding and no refusal.
Void attempts are never refusals, and no claim here bounds them beside cheaters. The ratio of binomials counts the subsets of j batches that all refuse, and n counts all batches, also those that
fail with a finding. The bound is 2^-22 for 32 refusals in 33 batches, 2^-16 for 104 in 129 and void for 79 in 129, as for each k up to 0.6178 (n - 1). It stays above 1/2 up to 85 in 129 (computed). Beside 49 or 967 other batches it is 2^-20
for 176 or 1,922 refusals. These are the caps on failed sets of `Identify/Statement` at 17 of 25 and 86 of 128, which hold only if at most N - T parties cheat, are late or refuse. The two claims are not
joined, and without that premise the cheaters can keep k where the bound is void. The figures are those of `RefusalFigures`, and no run shows more than one refusal. One attempt counts in each batch, so it gives no rate. The message is fixed before the game. One session outside the budget voids the event. The cheaters are
classical, and there is no quantum form. The collision on 48 bytes makes the bound void near 2^192 calls. `Witness/RefuseStatement` has a run with a refusal. The row is the small one.
Key runs and phases of three or four rounds are outside. The other limits are those of `Identify/Statement` and `Identify/Ends`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room answered)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V : Type} {D : Form G V}

/-- Attempt τ has a pick, and the lists accept it. -/
def Outcome.takes (τ : ℕ) : Outcome G → X Prop
  | .load .. => pure False
  | .phase t _ p _ ts m got => do
    let A ← call (Ora.a p.key.rho); let mu ← answered (.spend p.key A m)
    let wt (τ : ℕ) := (ts.idxOf? τ).map fun n => enc' 14 fun k => (got.getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k
    let pick ← answered (.offsets t.row A mu wt)
    let live := ts.filter (pick · ≠ none)
    pure (τ ∈ live.filter fun τ => (got.getD 4 0 (live.idxOf τ)).1 = 1)
/-- A refusal on the message m: a phase on m holds the least attempt of its batch that is not void, and its lists do not accept this attempt. -/
def Outcome.refuses (q : Party G → Desk G V) (m : Bytes) : Outcome G → X Prop
  | .load .. => pure False
  | e@(.phase t c _ _ ts msg _) => (firstLive q t c).elim (pure False) fun τ => (fun ok => msg = m ∧ τ ∈ ts ∧ ¬ ok) <$> e.takes τ
/-- At least k refusals on m in the log, within the budget. -/
def refusals (m : Bytes) (k : ℕ) : Goal (layered D) (Logged G) := fun y g => (fun l => k ≤ l.countP (decide ·) ∧ Budget g.log) <$>
  (y.1.2.mapM (Outcome.refuses (fun i => (g.state i).2) m)).via fun z => .ask (.inl z) .ret
/-- The bound over ideal channels, for n batches, subsets of j among k that refuse, N moves and r starts of key generation. -/
def refuseBound (G : Setup) (n k j N r : ℕ) : ℝ := blameError G +
  samplerFactor G * (n.choose j * (0.6178 + (N + 1) / 2 ^ 368) ^ j / k.choose j + r * (1 / 2 ^ 198 + N / 2 ^ 241))
/-- The whole bound. The last of n batches has no phase. -/
def refusalError (G : Setup) (n k j q n₀ M₀ r M : ℕ) : ℝ := let c := n₀ + own G M; let v := Gains.counted q
  refuseBound G (n - 1) k j (q + c + moves M₀ M) r + addedTerm v G c M + (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) + n * G.maxRuns / 2 ^ 512
/-- Beside any cheaters within the bound of their committee, k refusals among at most n batches cost this bound, for each j ≤ k. -/
def FewRefusals : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) m n k j q n₀ M₀ S₀ r M, G.Ok → j ≤ k →
  Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reads D dec → Reported D →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.kept dec n z) q) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (refusals m k) (B.kept dec n) ≤ refusalError G n k j q n₀ M₀ r M
/-- The bound for cheaters that are one classical program with q calls and m moves. -/
def FewRefusalsAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (A : Rogue D) msg n k j q n₀ M₀ S₀ r m, let M := m + coordMoves G n
  G.Ok → j ≤ k → Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reads D dec → Reported D →
  (∀ z, Law.Calls Turn.isOracle (A z) q) → Common.Sends Turn.isOracle A m →
  (model D).adv (.random (Oracle.law G)) G.corrupt (refusals msg k) (underKept dec n A) ≤ refusalError G n k j (q + coordCalls G n) n₀ M₀ r M
/-- The bound among 128 machines, at 2^128 calls, 2^48 steps and 256 starts of key generation. -/
def RefusalFigures : Prop := ∀ G : Setup, G.n = 128 → G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 →
  let e (n k j : ℕ) := refusalError G n k j (2 ^ 128) (2 ^ 40) (2 ^ 40) 256 (2 ^ 48)
  e 33 32 32 ≤ 1 / 2 ^ 22 ∧ e 129 128 128 ≤ 1 / 2 ^ 88 ∧ e 129 120 108 ≤ 1 / 2 ^ 51 ∧ e 129 112 87 ≤ 1 / 2 ^ 30 ∧ e 129 104 66 ≤ 1 / 2 ^ 16 ∧ (∀ j ≤ 79, 1 ≤ e 129 79 j) ∧
    e 226 176 97 ≤ 1 / 2 ^ 20 ∧ e 2890 1922 359 ≤ 1 / 2 ^ 20
end MoulinMajority.Sealed.Identify
