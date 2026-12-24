import MoulinMajority.Sealed.Identify.Ends
import MoulinMajority.Sealed.Identify.Opens
import MoulinMajority.Sealed.Identify.Witness.RunStatement
/-! # A run whose log holds a load and a phase that signs

At chosen oracles and draws, the coordinator with the log of `Identify/Ends` leads the run of `Witness/RunStatement`. The log holds a load with a ready batch and a
phase with six lists. The lists accept attempt 0, the attempt is short, its response is the true one under a key through the stored shares, and the stock verifier accepts the
signature that `formed` makes from the lists. `Witness/EndsForms` shows that
`Identify/Signs` tests this signature. So the events of both files speak of entries that occur.

Limits. The three parties are honest, and the batch is plain with one attempt in the phase. In the proof the matrix, the key, the nonce and the public part are 0 and H
is constant, so each short response is valid. The hashes, tags, seals and seed hashes of the layer are constant too, so the run does not show that coordinator and
parties hash alike. It bounds no chance from below, beyond 0. No run here stops early or has a corrupt signer, and there is no control. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (types answered)
open MoulinMajority.Correct (Short offset assemble)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The matrix, the pick and the signature of attempt τ, whether the lists accept it, and the verdict of the stock verifier. -/
def formed (t : Task G) (p : ReadyBatch) (part : ℕ → Both Fq) (ts : List ℕ) (m : Bytes) (got : List Vals) (τ : ℕ) : X (Option (Mat × Pick × Sig × Prop × Prop)) := do
  let A ← call (Ora.a p.key.rho); let mu ← answered (.spend p.key A m)
  let wt (τ : ℕ) := (ts.idxOf? τ).map fun n => enc' 14 fun k => (got.getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k
  let pick ← answered (.offsets t.row A mu wt)
  let live := ts.filter (pick · ≠ none); let taken := live.filter fun τ => (got.getD 4 0 (live.idxOf τ)).1 = 1
  let (some y, some w) := (pick τ, wt τ) | pure none
  let σ := assemble (p.key.pk A) w y ((fun k : Fin (5 * 256) => (got.getD 5 0 (1280 * taken.idxOf τ + k)).2) + offset y.k + (part τ).1)
  let ok ← KeyOnly.accepts hash 55 (p.key.pk A) m σ
  pure (some (A, y, σ, τ ∈ taken, ok))
/-- The log holds a ready load and a phase with six lists, whose attempt 0 is accepted and short and has the true response and a valid signature. -/
def Logs : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (r : Request (types G Unit)) (o : (z : Oracle G) → Oracle.Ans G z),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Reads D dec ∧ Reported D ∧ ∃ y ∈ (fixed o ((model D).play G.corrupt ((calm D a r).kept dec 2))).support,
    ∃ t c p part m got A pick σ, y.1.1.2 = [.load t c p.key (some p), .phase t c p part [0] m got] ∧ got.length = 6 ∧ p.key ∈ y.2.log.pub.1 ∧
      fixed (fun z => o (.inl z)) (formed t p part [0] m got 0) = .pure (some (A, pick, σ, True, True)) ∧
      let nonce := both (fun k => (whole (fun i => (y.2.state i).2) t c (.nonce 0) k).2) + part 0
      ∃ s, Through (fun i => (y.2.state i).1.1) A p.key s ∧ σ.z = nonce.1 + offset pick.k + scale pick.c (modq s.1) ∧ Short A s nonce pick σ
end MoulinMajority.Sealed.Identify
