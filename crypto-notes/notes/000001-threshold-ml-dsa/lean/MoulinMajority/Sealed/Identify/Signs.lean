import MoulinMajority.Sealed.Identify.Ends
import MoulinMajority.Sealed.Identify.Opens
import MoulinMajority.Sealed.Identify.Forms
/-! # Identification under the sealed layer: an accepted attempt of a phase with no finding has the true response

For each online phase in the log of `Identify/Ends` and each attempt that its lists accept, the signature is formed from these lists, the pool and
the public part of the nonce, as in `Model/Correct`. The response is y plus the offset plus c s1, for a valid key s through the stored shares and the nonce
y through the honest points, and the stock verifier accepts if the attempt is short. The error is that of key consistency in the
set-up, which `blameError` bounds, and the two terms for collisions of `Identify/Statement`. No budget is needed, and no hardness assumption enters. The claim
is also stated for cheaters that are one program, classical or quantum, as in `Identify/Alone`.

At 128 machines, 2^56 steps and 2^64 runs in the caps, the whole error for 2^128 classical calls is under 2^-128 with one key in the caps, where the collision on 48 bytes leads,
and between 2^-123 and 2^-122 with 2^23 keys, where the set-up leads. It is void at 2^193 classical calls. The quantum bound for one program is about 2^-60 at the figures of `Identify/Alone` (computed).

Limits, beside those of `Identify/Ends`. Each kept key is reported on each path of the set-up. No claim here says that an attempt is accepted or short, so a life in which
each phase ends with no finding and no signature meets the claims of this file. `Identify/Progress` bounds such phases on one fixed message, if they hold the least attempt of their batch and the rounding parties are honest. `Short` reads s2, t0 and the nonce. The verifier is Verify_internal on the message as named. Lists 1, 4 and 5, counted from 0,
are those of the commitments, the verdicts and the responses. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Shares answered)
open MoulinMajority.Correct (Short offset assemble)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V : Type} {D : Form G V}

/-- If the lists accept attempt τ, its response is the true one under a valid key, and its signature is valid if the attempt is short. -/
def Outcome.signs (st : Party G → Shares G) (q : Party G → Desk G V) (τ : ℕ) : Outcome G → X Prop
  | .load .. => pure True
  | .phase t c p part ts m got => do
    let A ← call (Ora.a p.key.rho); let mu ← answered (.spend p.key A m)
    let wt (τ : ℕ) := (ts.idxOf? τ).map fun n => enc' 14 fun k => (got.getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k
    let pick ← answered (.offsets t.row A mu wt)
    let live := ts.filter (pick · ≠ none); let taken := live.filter fun τ => (got.getD 4 0 (live.idxOf τ)).1 = 1
    let (some y, some w) := (pick τ, wt τ) | pure True
    let σ := assemble (p.key.pk A) w y ((fun k : Fin (5 * 256) => (got.getD 5 0 (1280 * taken.idxOf τ + k)).2) + offset y.k + (part τ).1)
    let ok ← KeyOnly.accepts hash 55 (p.key.pk A) m σ
    let nonce := both (fun k => (whole q t c (.nonce τ) k).2) + part τ
    pure (τ ∈ taken → ∃ s, Through st A p.key s ∧ σ.z = nonce.1 + offset y.k + scale y.c (modq s.1) ∧ (Short A s nonce y σ → ok))
abbrev Logged (G : Setup) := (RunSummary G × List (Outcome G)) × List (Read G)
/-- Some entry of the log fails the test. -/
def faulty (test : Config (layered D) → Outcome G → X Prop) : Goal (layered D) (Logged G) := fun y g =>
  (fun l => ∃ P ∈ l, ¬ P) <$> (y.1.2.mapM (test g)).via fun z => .ask (.inl z) .ret
/-- The test on all 32 attempts. -/
def allSign (g : Config (layered D)) (e : Outcome G) : X Prop :=
  (fun l => ∀ τ, l τ) <$> each 32 fun τ => e.signs (fun i => (g.state i).1.1) (fun i => (g.state i).2) τ
/-- Each accepted attempt of a phase with no finding has the true response, and a valid signature if it is short. -/
def EndsSign : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec → Reported D → Grows v →
  v.Bounds Threshold.Move.isOracle (B.kept dec n) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (faulty allSign) (B.kept dec n) ≤
    blameError G + (v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512))
/-- The claim for cheaters that are one program with caps. -/
def EndsSignAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, G.Ok → Reads D dec → Reported D → Capped A m v →
  let c := own G (m + coordMoves G n) + coordCalls G n
  (model D).adv (.random (Oracle.law G)) G.corrupt (faulty allSign) ((coordinating call (fun _ => sample (unif Dig)) (keptCode dec n)).run A) ≤
    blameError G + (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512))
/-- The figures of the header. -/
def SignFigures : Prop := ∀ G : Setup, G.n = 128 → G.maxRuns ≤ 2 ^ 64 →
  let e (q : ℕ) := blameError G + ((Gains.counted q).collide 1 (own G (2 ^ 56)) (1 / 2 ^ 384) + (Gains.counted q).collide 1 (own G (2 ^ 56)) (1 / 2 ^ 512))
  (G.maxKeys = 1 → 1 / 2 ^ 129 ≤ e (2 ^ 128) ∧ e (2 ^ 128) ≤ 1 / 2 ^ 128) ∧ (G.maxKeys = 2 ^ 23 → 1 / 2 ^ 123 ≤ e (2 ^ 128) ∧ e (2 ^ 128) ≤ 1 / 2 ^ 122) ∧ 1 ≤ e (2 ^ 193)
/-- The log costs no call and no step, and the code under one program is the coordinator's code once the log is dropped. -/
def KeptTied : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n z, (∀ (B : Cheaters D) o q, Law.Calls o (B.kept dec n z) q ↔ Law.Calls o (B.joined dec n z) q) ∧
  (fun y => (y.1, y.2.read)) <$> coordCode dec n z = (fun y => (y.1.1, y.2)) <$> keptCode dec n z
end MoulinMajority.Sealed.Identify
