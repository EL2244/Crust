import MoulinHelped.Witness.Specs.WitSpec
/-! # A fast phase of four rounds gives a signature that verifies

The witness chooses the table of the oracles and the draws, and bounds no chance from below. In its run the dealt
values and the nonce are 0, so the products are 0 there, and Complete covers all honest values. A corrupt signer's
four messages are values that the witness picks. -/
open Common MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
variable {G : Setup}

def hubOf (u : Vals) : OutputShares := fun n => if n = .part then u else 0

/-- Two signers and a helper, with no corrupt party or with one corrupt signer, reach a state in which a fast phase is signed,
the sum of round 4 is the response on the honest parties' points, and the signature formed from it passes the verifier. -/
def ShortVerifies (bad : Bool) : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (no : ℕ) (y : Party G × KeyInfo × Vals)
    (K τ : ℕ) (d : Transcript G) (m mu : Bytes) (pool : ReadyBatch) (x : ℕ → Moulin.Fp) (p : Pick) (u : Vals) (h : Party G)
    (msg : ℕ → Party G → Vals) (rw rx ry : Vals) (o : Party G → OutputShares),
  let s := z.2.1; let key := y.2.1; let t : Task G := tb key K
  let c : ℕ → Option Chal := fun τ' => if τ' = τ then some p.c else none
  let sum (k : ℕ) (F : OutputShares → Vals) : Vals := ∑ j ∈ t.signers, msg k j + F (hubOf u)
  let v := sum 3 fun o => ((sentShut t h c [τ] rx ry).body o).sum
  let σ : Sig := ⟨p.ct, fun k => (((v k).1.val : ℕ) : Fq) + More.dy z.1 d (2816 * candidateOf t (d.reply 3) τ + k) +
    (rounded t x 0).1 k + Chain.shiftOf p.k k, fun _ => false⟩
  Duo G ∧ (if bad then #G.corrupt = 1 ∧ G.corrupt ⊆ t.signers else G.corrupt = ∅) ∧ Reached g z ∧ s.stored[no]? = some y ∧ key.committee = 0 ∧ t.Ok ∧ d.task = t ∧
  (∃ r ∈ d.past.head?, r.request = ([τ], m) ∧ r.fast = true) ∧ (key.keyNo, d, m, mu) ∈ s.sessions ∧ s.Signed d ∧
  (∃ a ∈ s.runs, ∃ q : ReadyBatch, a.party ∉ t.signers ∧ a.transcript.task = t ∧ a.result = some (some q) ∧ q.A = pool.A ∧ q.maskedKey = pool.maskedKey ∧
    a.own.2 .part = u ∧ a.own.2 = o a.party) ∧
  (∀ j ∈ t.signers \ G.corrupt, ∃ a ∈ s.runs, ∃ r₁ r₂ r₃ : Broadcast G, a.party = j ∧ a.own.2 = o j ∧ a.transcript = ⟨t, r₃ :: r₂ :: r₁ :: d.past⟩ ∧
    r₁.sum = rw ∧ r₂.sum = rx ∧ r₃.sum = ry ∧ a.log.map (·.2.sum) = [msg 3 j, msg 2 j, msg 1 j, msg 0 j] ∧
    a.log.map (·.1) = [sentShut t j c [τ] rx ry, sentAcc t j c [τ] rx, sentGv t pool.maskedKey c [τ] [τ] rw, sentW pool.A [τ] (pool.on [τ])] ∧
    (j, a.transcript) ∈ s.fast.marks.map (·.1)) ∧
  (∀ j ∈ t.signers \ G.corrupt, ∃ b ∈ z.1.peerRun d j, 3 ≤ b.log.length ∧ ∃ κ ∈ b.result, κ.revealed τ = some x) ∧
  fixed g (pickOffset t.row hash pool.A mu (enc' 14 fun k => (rw k).2 + pool.on [τ] τ k)) = PMF.pure (some p) ∧
  rw = sum 0 (fun o => ((sentW (G := G) pool.A [τ] (pool.on [τ])).body o).sum) ∧
  rx = sum 1 (fun o => ((sentGv t pool.maskedKey c [τ] [τ] rw).body o).sum) ∧
  ry = sum 2 (fun o => ((sentAcc t h c [τ] rx).body o).sum) ∧ (let S := secretOf t.parties t.f o
    ∀ k : Fin (5 * 256), (((v k).1.val : ℕ) : Fq) = (S (.nonce τ) k).2 + scale p.c (fun k => (S .key k).2) k) ∧
  ∀ onMu, More.Gives g onMu (.forged no m σ) s false ∧
    More.Gives g onMu (.forged no m σ) { s with sessions := s.sessions.filter (· ≠ (key.keyNo, d, m, mu)) } true
end MoulinHelped.Fast.Witness
