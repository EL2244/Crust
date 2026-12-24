import MoulinHelped.Adaptive.Witness.Rounds
/-! # A fall inside a batch, before the deposit and four rounds

Paths, tables and places are as in `Witness/Spec`, and the run and its limits are those of `Witness/Rounds`. In the proof the adversary sends the honest
messages of the fallen party in the batch, and the rounded values sum to 0, so its rounding message is not tested. The pad of each share of the deposit is 0. In the proof T = 2, so once a signer has fallen one signer
is left, whose pad is 0 under all streams. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables Accepted Refused offset Picked)

/-- All parties of the batch deal and round. Any of them, j, signer or helper, falls in the batch I with a helper, f = T - 1 and a key other than 0, when each party has sent its message of
round 3 of the batch and none has passed the commit point. The fall shows its share of the key and its streams. No run before a commit point
begins after it, and at z₁ the others have passed the commit point of I and hold the ready batch and their points. The points o j of the
fallen party are the shown share, the outputs and the pad of the batch on the shown streams, and its share of the deposit on these. The claim does not tie them to the shown
received parts and dithers. Then the other signers sign in four rounds, round by round, under any streams π and with no named pad, and each passes its test.
The adversary adds the messages of j, if it is a signer, as its steps on these points with no pad. The replies are the sums with the coordinator's term, which holds the share of j if it is a helper.
The last such sum, with the public part of the nonce and the offset, is the response of σ, and Verify refuses it without the coordinator's term. The clauses on σ are those of Signs. The
output names the share of a party that never fell, and the caps hold. It does not win, and it wins with the record of sessions emptied. -/
def SignsAfterFallInBatch : Prop := ∃ (G : Setup) (g : Tables) (xs : List (Act G)) (z₀ : Stand G) (S : Finset (Party G)) (key : KeyInfo) (s : Pair)
  (c : ℕ → Vals) (K : Size) (τ : ℕ) (msg : Bytes) (D : Transcript G) (I : SessionId G) (T : Table G) (κ : PrepResult G) (pool : ReadyBatch)
  (o : Party G → OutputShares) (x : ℕ → Moulin.Fp) (p : Pick) (σ : Sig),
  let t : Task G := .batch S key K; let pk := key.pk (g (Ora.a key.rho))
  let nonce := through G.point S (o · (.nonce τ)) 0; let y : Vec 5 Fq := fun i => (nonce i).2
  G.Fit ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ HoldsBut g z₀ ∅ key s c ∧ s.1 ≠ 0 ∧ D.task = t ∧ t.holders = S ∧ t.rounders = S ∧ #t.signers = t.f + 1 ∧ D.sid = some I ∧ κ.revealed τ = some x ∧
  (∀ i ∈ S, ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.task = t ∧ a.transcript.sid = some I ∧ a.transcript.past.length = 2 ∧ a.wait.isSome) ∧
  I ∉ z₀.w.committed.map (·.1) ∧ z₀.w.tables.lookup I = some T ∧ σ.ct = p.ct ∧
  #{i | p.c i ≠ 0} = 49 ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ∧
  Accepted g pk msg σ ∧ (∀ m ≠ msg, Refused g pk m σ.ct σ.z) ∧ (∀ v ∈ [y + scale p.c (modq s.1), y, scale p.c (modq s.1)], Refused g pk msg σ.ct (σ.z - v)) ∧
  (∃ j ∈ t.dealers, j ∈ t.rounders ∩ t.signers) ∧ (∃ j ∈ t.dealers, j ∈ t.rounders \ t.signers) ∧ ∀ j ∈ t.dealers, j ∈ t.rounders → ∃ (shown : Shown G) (ys : List (Act G)) (z₁ : Stand G) (ready : Party G → ℕ),
    let pub (i : ℕ) := told z₁.w D (2816 * candidateOf t (D.reply 3) τ + i) + (flat (rounded t x 0) i : ℤ)
    let rest : Vec 5 Fq := fun i => pub i + offset p.k i
    z₀.answer (.fall j) = pure (some shown, z₀.without j) ∧ (∃ v, (key, v) ∈ shown.stored ∧ o j .key = cut (2944, 1280) v) ∧ (I, fun i => (T j i, T i j)) ∈ shown.rows ∧
    (∃ held : PartyState G, (held.streams = fun i => (T j i, T i j)) ∧ (∀ u, u ≠ .key → u ≠ .pad → u ≠ .part → o j u = κ.out j held u) ∧
      o j .pad = padOver j S held.streams .online ∧ o j .part = depositShare t j pool (o j)) ∧
    Path g (z₀.without j) ys z₁ ∧ z₁.w.runs.length = z₀.w.runs.length ∧ I ∈ z₁.w.committed.map (·.1) ∧ z₁.s.sessions = [] ∧
    (∀ i ∈ S.erase j, (∃ a ∈ z₁.w.peerRun D i, a.result = some κ) ∧
      ∃ a ∈ z₁.s.runs[ready i]?, a.party = i ∧ a.transcript = D ∧ a.own.2 = o i ∧ a.result = some (some pool)) ∧
    Picked g t.row pk msg (enc' 14 (imageOf pk.A fun i => (nonce i).2 + pub i)) p ∧ σ.z = y + scale p.c (modq s.1) + rest ∧
    ∀ π : ℕ → Table G, ∃ (run : Party G → ℕ) (r₁ r₂ r₃ : Broadcast G) (l : List (Party G × ℕ)) (z : Stand G) (f : ℕ → Outgoing G OutputShares)
      (m : ℕ → Party G → Vals) (no : ℕ), let b : Session G := ⟨D, pool, τ, msg, ready, run, r₁, r₂, r₃⟩
      l.Pairwise (·.2 ≤ ·.2) ∧ Path g z₁ (l.map fun y => b.send y.1 y.2 0) z ∧ z.falls = [j] ∧ (∀ k < 4, z.links.lookup (b.round k) = some (π k) ∧
        Says g (fastSigning t j pool [τ] msg) (b.replies k) (f k) ∧ (j ∈ t.signers → m k j = (f k).shown (term t j (f k) (o j)))) ∧
      (∀ i ∈ t.signers.erase j, (i, b.round 3) ∈ z.s.fast.marks.map (·.1) ∧
        ∃ a ∈ z.s.runs[run i]?, a.party = i ∧ a.transcript = b.round 3 ∧ a.log.map (·.2.sum) = [m 3 i, m 2 i, m 1 i, m 0 i]) ∧
      (∀ k < 3, ((b.replies 3).getD k {}).sum = ∑ i ∈ t.signers, m k i + coordinatorTerm t o (f k)) ∧
      σ.z = opened (∑ i ∈ t.signers, m 3 i + coordinatorTerm t o (f 3)) + rest ∧ Refused g pk msg σ.ct (opened (∑ i ∈ t.signers, m 3 i) + rest) ∧
      (∃ e ∈ z.s.stored[no]?, e.2.1 = key) ∧ z.Counts (.forged no msg σ) ∧ ∀ onMu,
        fixed g (stock false onMu (.forged no msg σ) z) = .pure false ∧ fixed g (stock false onMu (.forged no msg σ) { z with s.sessions := [] }) = .pure true
end MoulinHelped.Adaptive.Witness
