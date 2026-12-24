import MoulinHelped.Adaptive.Witness.Midway
/-! # Falls, the deposit and sessions of four rounds

A batch names T signers. Its other holders are helpers, and each sends the coordinator one message, its share of the deposit, once the batch is ready.
Paths, tables and places are as in `Witness/Spec`. In the definitions the rounds of a session are counted from 0, so that round k follows k replies.

The run that signs is that of the static witness for four rounds with a key other than 0. It has three parties with T = 2 and f = 1, two
signers and one helper, and a batch that is not packed. Each party holds s1, the shared part of the nonce, the MAC keys and the masks whole. So the response
tests only that the Lagrange weights sum to 1, and the carry follows from the response. The claims say nothing of the MAC keys and masks. In the proof each of their
coordinates is 1, but for three coordinates of one mask, which are 0, and the MACs are not tested. The pads of the deposit are 0, and the coordinator's
term in the last round is 1 at each place. The other limits of the run that signs in `Witness/Spec` hold too. The streams for the pads of the
rounds are free. Once a signer has fallen one signer stands, so its pad is the named one alone. A fall inside a batch is in `Witness/InBatch`.

No witness has a packed batch, two falls in one session, two sessions at once past their first message, more than one attempt in a session
that signs, a fall on false replies, a fall in a key generation before four rounds, a fall between the commit point of a batch and its deposit,
six rounds to a signature beside a helper, two helpers, or a batch with a holder outside the 2f + 1 dealers. No control drops a pad in the first two rounds, none
has a false w or v or a false deposit before the last round, and four rounds are played at three parties with one fall alone. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open MoulinHelped.Correct (Tables Accepted Refused offset Picked)
variable {G : Setup}

/-- A move of a four-round session: the ready batch c opens a session on attempts and a message, or run c gets a reply. The adversary names
the pad x. -/
def roundMove (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (x : Vals) : Act G :=
  .move (.online (y.elim (fun o => .fastSign c o.1 o.2 x) (.fastNext c · x)))
/-- What the party says on such a move. -/
def roundSaid {c : ℕ} {x : Vals} : (y : List ℕ × Bytes ⊕ Broadcast G) → (roundMove c y x).Reply → Response G | .inl _, r | .inr _, r => r
/-- The additive share of signer j in the sum of the step f of the task t, on the points o and before the pads. -/
def term (t : Task G) (j : Party G) (f : Outgoing G OutputShares) (o : OutputShares) : Vals := (f.body (additiveShares t j o)).sum

/-- By definition, a fall of a signer shows its streams for each transcript on which the game has drawn streams, also where it has not sent.
On each path, an opening of a four-round session or a reply to one gives silence, zeros with no padded message, or a padded message v
less the places that stay with the sender. In the last case the sender is the party of run c, with its points and its transcript after this
move. Take any later state. The game still holds the streams π of this transcript, and what a fall of the sender would show there holds v, the
sender's points and its streams in π. The message v is the sender's additive share on these points, plus the pad from these streams over the signers that stood
at the move, plus the named pad. -/
def ShowsPads : Prop :=
  (∀ (G : Setup) (z : Stand G) j d π, j ∈ d.task.signers → z.links.lookup d = some π → (z.history j).pads.lookup d = some fun i => (π j i, π i j)) ∧
  ∀ (G : Setup) (g : Tables) xs ys (z z' z'' : Stand G) c y x r, Path g .init xs z →
  (r, z') ∈ (fixed g (z.answer (roundMove c y x))).support → Path g z' ys z'' →
  (z'.s.fast.marks = z.s.fast.marks ∧ (roundSaid y r = .quiet ∨ roundSaid y r = .sent { sum := 0 })) ∨
  ∃ a ∈ z'.s.runs, ∃ f π v, let d := a.transcript; let shown := z''.history a.party; let row (i : Party G) := (π a.party i, π i a.party)
    (∃ a₀ ∈ z.s.runs[c]?, a₀.party = a.party ∧ a₀.own = a.own ∧
      d = ⟨a₀.transcript.task, y.elim (fun o => { request := o, fast := true }) id :: a₀.transcript.past⟩) ∧
    roundSaid y r = .sent { sum := f.shown v } ∧ a.log.head? = some (f, { sum := f.shown v }) ∧ z'.s.fast.marks = ((a.party, d), v) :: z.s.fast.marks ∧
    z'.links.lookup d = some π ∧ z''.links.lookup d = some π ∧ shown.pads.lookup d = some row ∧ (d, v) ∈ shown.formed ∧ a.own ∈ shown.online ∧
    v = term d.task a.party f a.own.2 + padOver a.party (d.task.signers \ z.fallen) row .online + x
/-- On each path a fallen party says nothing more, and no move at it changes the state. A start at it is refused. Its runs before a commit
point are silent on each reply and abort, and its runs after one on each reply and each opening, in six rounds or in four, and they show no next step. -/
def FallEndsRounds : Prop := ∀ (G : Setup) (g : Tables) xs (z : Stand G), Path g .init xs z →
  (∀ j ∈ z.fallen, ∀ t, z.answer (.move (.start j t)) = pure (.quiet, z)) ∧
  (∀ c, (∀ a ∈ z.w.runs[c]?, a.party ∈ z.fallen) →
    (∀ r p, z.answer (.move (.reply c r p)) = pure (.quiet, z)) ∧ z.answer (.move (.abort c)) = pure (.quiet, z)) ∧
  ∀ c, (∀ a ∈ z.s.runs[c]?, a.party ∈ z.fallen) →
    (∀ r p, z.answer (.move (.online (.next c r p))) = pure (.quiet, z)) ∧ (∀ ts m, z.answer (.move (.online (.sign c ts m))) = pure (.quiet, z)) ∧
    (∀ y x, ∃ r, z.answer (roundMove c y x) = pure (r, z) ∧ roundSaid y r = .quiet) ∧ ∀ r, z.answer (.move (.online (.peek c r))) = pure (.other, z)

/-- On each path, take a reply that makes the batch of run c ready. The party keeps its share of the deposit, which is its padded share of the
products on the points that it holds. A helper sends this share, and a signer says nothing. At any later state a fall of the party would show
these points with the pad and the share. Outside the 2f + 1 dealers the share is the pad alone. The claim does not tie the pad to the shown streams. -/
def ShowsDeposit : Prop := ∀ (G : Setup) (g : Tables) xs ys (z z' z'' : Stand G) c r p (y : Response G), Path g .init xs z →
  (y, z') ∈ (fixed g (z.answer (.move (.online (.next c r p))))).support → Path g z' ys z'' → (∀ a ∈ z.s.runs[c]?, a.result = none) →
  ∀ a ∈ z'.s.runs[c]?, ∀ pool, a.result = some (some pool) → let t := a.transcript.task
    a.own.2 .part = depositShare t a.party pool a.own.2 ∧ (y = if a.party ∈ t.signers then .quiet else .sent { sum := a.own.2 .part }) ∧
    a.own ∈ (z''.history a.party).online

/-- The steps p send f after the replies rs, at the table g. -/
inductive Says (g : Tables) : PostCommit G Unit → List (Broadcast G) → Outgoing G OutputShares → Prop
  | now (f k) : Says g (.send f k) [] f
  | later {f k r rs f'} : Says g (k r 0) rs f' → Says g (.send f k) (r :: rs) f'
  | ask {x k y rs f} (s s' : State G) (a) : fixed g (s.serve a x) = .pure (y, s') → Says g (k y) rs f → Says g (.ask x k) rs f
/-- A four-round session on one attempt: the transcript and the result of its batch, the attempt, the message, the numbers of each party's
runs for the batch and for the session, and the three replies. -/
structure Session (G : Setup) where (batch : Transcript G) (pool : ReadyBatch) (τ : ℕ) (msg : Bytes) (ready run : Party G → ℕ) (r₁ r₂ r₃ : Broadcast G)
variable (b : Session G)
/-- The first k replies. -/
def Session.replies (k : ℕ) : List (Broadcast G) := [b.r₁, b.r₂, b.r₃].take k
/-- The transcript of round k. -/
def Session.round (k : ℕ) : Transcript G :=
  ⟨b.batch.task, (b.replies k).reverse ++ { request := ([b.τ], b.msg), fast := true } :: b.batch.past⟩
/-- The move that makes signer i send in round k, with the named pad x. -/
def Session.send (i : Party G) (k : ℕ) (x : Vals) : Act G := match k with
  | 0 => roundMove (b.ready i) (.inl ([b.τ], b.msg)) x | 1 => roundMove (b.run i) (.inr b.r₁) x
  | 2 => roundMove (b.run i) (.inr b.r₂) x | _ => roundMove (b.run i) (.inr b.r₃) x
/-- The streams for round k that a fall has shown, or 0 if no signer had reached this round or the party is a helper. -/
def Session.row (shown : Shown G) (k : ℕ) : Party G → PairStreams × PairStreams := (shown.pads.lookup (b.round k)).getD 0
/-- The pad of signer i for its pair with the fallen party j in round k, read from the shown streams. -/
def Session.named (shown : Shown G) (j i : Party G) (k : ℕ) : Vals := padOver i {i, j} (fun _ => (b.row shown k i).swap) .online
/-- The coordinator's term in the sum of the step f: the step on the sum of the helpers' shares of the deposit. -/
def coordinatorTerm (t : Task G) (o : Party G → OutputShares) (f : Outgoing G OutputShares) : Vals :=
  (f.body fun x => if x = .part then ∑ i ∈ t.holders \ t.signers, o i .part else 0).sum
/-- At z₀ each holder has the ready batch and the points o. The session runs round by round with no named pad, up to the state z₁ where each
signer has sent n messages and those of B one more. Then j falls, a signer or a helper, and the other signers go on to their fourth message at z. If names is set,
the adversary names for each of them the pad of its pair with j, read from the shown streams, and else it names no pad. The game draws the
streams π k for round k. If j is a signer, its message m k j is its step f k on the shown points under the pad from the shown streams, and
it is the message that j sent, if it sent one. The three replies are the sums of the messages and the coordinator's term. -/
structure Session.Across (names : Bool) (g : Tables) (z₀ : Stand G) (o : Party G → OutputShares) (j : Party G) (n : ℕ) (B : Finset (Party G)) (π : ℕ → Table G)
    (z₁ z : Stand G) (f : ℕ → Outgoing G OutputShares) (m : ℕ → Party G → Vals) : Prop where
  ready : ∀ i ∈ b.batch.task.holders, ∃ a ∈ z₀.s.runs[b.ready i]?, a.party = i ∧ a.transcript = b.batch ∧ a.own.2 = o i ∧ a.result = some (some b.pool)
  path : ∃ (l l' : List (Party G × ℕ)) (shown : Shown G), (l ++ l').Pairwise (·.2 ≤ ·.2) ∧ Path g z₀ (l.map fun y => b.send y.1 y.2 0) z₁ ∧
    (∀ i ∈ b.batch.task.signers, ∀ k < 4, (i, b.round k) ∈ z₁.s.fast.marks.map (·.1) ↔ k < n ∨ k = n ∧ i ∈ B) ∧
    z₁.answer (.fall j) = pure (some shown, z₁.without j) ∧ (∃ e ∈ shown.online, e.2 = o j) ∧
    Path g (z₁.without j) (l'.map fun y => b.send y.1 y.2 (if names then b.named shown j y.1 y.2 else 0)) z ∧
    (j ∈ b.batch.task.signers → (∀ k < 4, m k j = (f k).shown (term b.batch.task j (f k) (o j) + padOver j b.batch.task.signers (b.row shown k) .online)) ∧
      let sent := if j ∈ B then n + 1 else n
      sent ≠ 0 → ∃ a ∈ z₁.s.runs[b.run j]?, a.party = j ∧ a.log.map (·.2.sum) = ((List.range sent).map (m · j)).reverse)
  falls : z.falls = [j]
  links : ∀ k < 4, z.links.lookup (b.round k) = some (π k)
  steps : ∀ k < 4, Says g (fastSigning b.batch.task j b.pool [b.τ] b.msg) (b.replies k) (f k)
  sent : ∀ i ∈ b.batch.task.signers.erase j, ∃ a ∈ z.s.runs[b.run i]?, a.party = i ∧ a.transcript = b.round 3 ∧ a.log.map (·.2.sum) = [m 3 i, m 2 i, m 1 i, m 0 i]
  sums : ∀ k < 3, ((b.replies 3).getD k {}).sum = ∑ i ∈ b.batch.task.signers, m k i + coordinatorTerm b.batch.task o (f k)
/-- A sum of the fourth round, read as integers and reduced mod q. -/
def opened (v : Vals) : Vec 5 Fq := fun i => ((v i).1.val : Fq)
/-- A batch with a helper under a key other than 0 is ready at each party, and no session is open. The committee has f = T - 1, so all signers but one may fall.
Under any streams, any party j of the batch, signer or helper, falls between any two messages of a session that runs round by round on true
sums: when each signer has sent n messages and those of B one more. If B holds all signers but j, the fall of a signer closes the round, and if n = 3 and B
holds all signers, it comes after the last round. By definition, the fall of a helper changes no message,
since the pads of the rounds run over signers alone.

The last sum with the coordinator's term, the public part of the nonce and the offset is the response of σ, and Verify refuses it without the
coordinator's term or without the signers' messages. This response is y + c s1 plus the public part and the offset, where y is the value at 0 of the parties' points of the nonce, and the other clauses on σ are those of Signs. Read as integers, the last sum adds up the
signers' shares of y + c s1 under their Lagrange weights, each read as an integer below q. It reaches q at some place, so it shows a carry.
The accept bit at the returned test value is 1. The output names the share of a party that never fell, and the caps hold. It does not win.
It wins with the record of sessions or of padded messages emptied, and, if j is a signer that never began the session, with the fall taken off the record.

Three controls on the shown streams of a signer j follow, each under some streams. In the first two the fall closes the third or the fourth round of a run
that signs, and the sum takes the message of j with no pad. After the third round each other signer then fails its test and says zeros.
After the fourth round Verify refuses the short response under all hints. In the last control j alone has sent its fourth message and the
adversary names no pad. Verify refuses the response, which is valid once the pads are added. -/
def SignsAcrossRound : Prop := ∃ (G : Setup) (g : Tables) (xs : List (Act G)) (z₀ : Stand G) (S : Finset (Party G)) (key : KeyInfo) (s : Pair)
  (c : ℕ → Vals) (K : Size) (τ : ℕ) (msg : Bytes) (D : Transcript G) (o : Party G → OutputShares) (x : ℕ → Moulin.Fp) (p : Pick) (σ : Sig),
  let t : Task G := .batch S key K; let T := t.signers; let pk := key.pk (g (Ora.a key.rho))
  let nonce := through G.point S (o · (.nonce τ)) 0; let y : Vec 5 Fq := fun i => (nonce i).2
  let pub (i : ℕ) := told z₀.w D (2816 * candidateOf t (D.reply 3) τ + i) + (flat (rounded t x 0) i : ℤ)
  let rest : Vec 5 Fq := fun i => pub i + offset p.k i
  let lifted (i : Party G) (k : Fin (5 * 256)) : ℕ := ((weightIn T i).2 * ((o i (.nonce τ) k).2 + scale p.c (fun k => (o i .key k).2) k)).val
  G.Fit ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ HoldsBut g z₀ ∅ key s c ∧ s.1 ≠ 0 ∧ z₀.s.sessions = [] ∧ D.task = t ∧ t.holders = S ∧ T ≠ S ∧ #T = t.f + 1 ∧
  (∀ i ∈ S, ∃ a ∈ z₀.w.peerRun D i, ∃ κ ∈ a.result, κ.revealed τ = some x) ∧
  Picked g t.row pk msg (enc' 14 (imageOf pk.A fun i => (nonce i).2 + pub i)) p ∧ σ.ct = p.ct ∧ σ.z = y + scale p.c (modq s.1) + rest ∧
  #{i | p.c i ≠ 0} = 49 ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ∧
  Accepted g pk msg σ ∧ (∀ m ≠ msg, Refused g pk m σ.ct σ.z) ∧ (∀ v ∈ [y + scale p.c (modq s.1), y, scale p.c (modq s.1)], Refused g pk msg σ.ct (σ.z - v)) ∧
  (∃ k, q ≤ ∑ i ∈ T, lifted i k) ∧
  (∀ j ∈ S, ∀ n < 4, ∀ B ⊆ T, ∀ π, ∃ (b : Session G) (z₁ z : _) (f : _) (m : _) (no : ℕ), b.batch = D ∧ b.τ = τ ∧ b.msg = msg ∧ b.Across true g z₀ o j n B π z₁ z f m ∧
      let last := ∑ i ∈ T, m 3 i + coordinatorTerm t o (f 3)
      σ.z = opened last + rest ∧ (∀ v ∈ [∑ i ∈ T, m 3 i, coordinatorTerm t o (f 3)], Refused g pk msg σ.ct (opened v + rest)) ∧
      (∀ k : Fin (5 * 256), (last k).1.val = ∑ i ∈ T, lifted i k) ∧
      ∑ e ∈ range 120 with Admitted t.row (b.r₂.sum 0).1 e, (through G.point S (o · (.noise τ)) 0 (1 + e)).1 = 1 ∧
      (∃ e ∈ z.s.stored[no]?, e.2.1 = key) ∧ z.Counts (.forged no msg σ) ∧
      ∀ onMu, let verdict (y : Stand G) := fixed g (stock false onMu (.forged no msg σ) y)
        verdict z = .pure false ∧ verdict { z with s.sessions := [] } = .pure true ∧ verdict { z with s.fast.marks := [] } = .pure true ∧
        (j ∈ T → n = 0 → j ∉ B → verdict { z with falls := [] } = .pure true)) ∧
  ∀ j ∈ T, (∀ n ∈ [2, 3], ∃ (π : _) (b : Session G) (z₁ z : _) (f : _) (m : _), b.batch = D ∧ b.τ = τ ∧ b.msg = msg ∧
      b.Across true g z₀ o j n (T.erase j) π z₁ z f m ∧ σ.z = opened (∑ i ∈ T, m 3 i + coordinatorTerm t o (f 3)) + rest ∧
      let bare := ∑ i ∈ T.erase j, m n i + (f n).shown (term t j (f n) (o j)) + coordinatorTerm t o (f n)
      if n = 3 then Refused g pk msg σ.ct (opened bare + rest) else ∀ i ∈ T.erase j, ∀ x,
        ∀ r ∈ (fixed g ((z₁.without j).answer (roundMove (b.run i) (.inr { sum := bare }) x))).support, roundSaid _ r.1 = .sent { sum := 0 }) ∧
    ∃ (π : _) (b : Session G) (z₁ z : _) (f : _) (m : _), b.batch = D ∧ b.τ = τ ∧ b.msg = msg ∧ b.Across false g z₀ o j 3 {j} π z₁ z f m ∧
      let last := ∑ i ∈ T, m 3 i + coordinatorTerm t o (f 3)
      σ.z = opened (last + ∑ i ∈ T.erase j, b.named (z₁.history j) j i 3) + rest ∧ Refused g pk msg σ.ct (opened last + rest)
end MoulinHelped.Adaptive.Witness
