import MoulinHelped.Adaptive.Statement
import MoulinHelped.Witness.Spec.NonzeroKey
/-! # Witnesses for the game with falls for helped Moulin

These claims show that the game with falls can be played and won, and that the premises of its bounds can be met at real sizes. A table is
a fixed choice of all answers of the oracles. A path is a list of acts at one table, where each reply and next state is a possible
outcome. Paths choose the table, the draws and the acts, which need not be computable from the replies, so they bound no chance from
below. A place is an index in the list of stored shares, and degree f means at most f.

Five tests have a control here that is seen to fail: the bound of f falls, the test that the named share's holder never fell, the cap on key
generations, the rule on signed messages and the limit of 55 hints. The control on the cap on attempts is in `Witness/Attempts`, and the control on the tag test is in `Witness/Tags`. The caps on batches and resharings, the rule on names in a resharing and the rule that partners keep the streams of a
fallen party before a commit point have none. No claim shows that a key whose shares all lie at fallen parties passes no further commit point.

Falls inside key generations, batches and resharings are in `Witness/Midway`, and falls of signers and helpers beside sessions of four rounds
are in `Witness/Rounds` and `Witness/InBatch`. The paths that the proofs build for this file and for `Witness/Midway` make no move of four
rounds, and their batches have no helper. Where three parties form the only committee, T = 3 and f = 1. The resharings have two
committees of three parties with T = 2 and f = 1.

The runs behind the paths are those of the static witnesses. With three parties the polynomials through the key may be constant, so that
each party may hold the key whole, unless a claim says otherwise. In the run that signs, each half of the key has one coefficient 1, each party
holds s1 and the shared part y of the nonce whole, y is short where a real batch deals it uniform mod q, both masks mod P and the sum of the rounded values are 0, so that key and nonce open mod P, and
no hint is used. H is constant but for three points, and the matrix is a multiple of the identity on five rows, so Verify reads only the parity of
a short response. With 128 parties the matrix and the key are 0 and H is constant, so each short response is valid, and no batch runs. The tag key may be 0
unless a claim says otherwise. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open MoulinHelped.Correct (Tables Accepted Refused offset Picked)
variable {G : Setup} {α : Type}

/-- The acts xs can lead from z to z' at the table g. -/
inductive Path (g : Tables) : Stand G → List (Act G) → Stand G → Prop
  | nil (z : Stand G) : Path g z [] z
  | cons (x : Act G) (z : Stand G) (r : x.Reply) (y : Stand G) (xs : List (Act G)) (z' : Stand G) :
      (r, y) ∈ (fixed g (z.answer x)).support → Path g y xs z' → Path g z (x :: xs) z'
/-- The parties of l fall in turn. It gives what each fall shows. -/
def fallAll (l : List (Party G)) : Prog (Act G) Act.Reply (List (Option (Shown G))) := l.mapM fun j => call (Act.fall j)
/-- One committee of 128 parties with T = 64 and f = 63, so that all signers but one may fall, with the largest caps of the claims on keys,
batches and attempts, and with 2^64 runs and resharings. -/
def large : Setup := ⟨128, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun _ => 0, fun j => j.val + 1, fun _ => 64, fun _ => .c32, fun _ => 63⟩
/-- The values v hold the secret s with its autocorrelation, and each tag is the tag key times its block. The tag key is free and may be 0. -/
def Tagged (r : Row) (s : Pair) (v : Vals) : Prop :=
  cut (2944, 1280) v = keyAndGram r s ∧ byCoef (369, 81) (fun b => shareBlock v b * tagKey v - tagAt v b) = 0
/-- Each member of the key's committee has stored one share of the key. The shares lie on the polynomials c of degree f through the
secret s with its tags, and s is in range and has the image t. -/
def Holds (g : Tables) (z : Stand G) (key : KeyInfo) (s : Pair) (c : ℕ → Vals) : Prop :=
  Finds (g (Ora.a key.rho)) key.t s ∧ Tagged (G.params key.committee).row s (c 0) ∧
  ∀ j ∈ G.members key.committee, ∀ v, (j, key, v) ∈ z.s.stored ↔ v = curve (G.f key.committee) c (G.point j)

/-! ## Falls -/
/-- A member falls while fewer than f members of its committee have fallen, and once f have fallen the game refuses and nothing changes.
On each path at most f members of a committee fall. At 128 parties 63 falls pass and the next is refused. -/
def FallsBounded : Prop :=
  (∀ (G : Setup) (z : Stand G) (j : Party G), G.Bears z.fallen → j ∉ z.fallen → let n := #(G.members (G.committee j) ∩ z.fallen)
    (n < G.f (G.committee j) → z.answer (.fall j) = pure (some (z.history j), z.without j) ∧ (z.without j).fallen = insert j z.fallen) ∧
    (n = G.f (G.committee j) → z.answer (.fall j) = pure (none, z))) ∧
  (∀ (G : Setup) g xs (z : Stand G), Path g .init xs z → G.Bears z.fallen) ∧
  large.Fit ∧ ∀ l : List (Party large), l.Nodup → l.length = 64 → ∃ r z, (fallAll l).serve Stand.answer .init = pure (r, z) ∧
    r.map (·.isSome) = List.replicate 63 true ++ [false] ∧ z.falls = l.take 63
/-- A fall shows each share that the party stored and its points in each run after a commit point. For each table and each key that
passes the key test, three parties can make this key, and a fall then shows the party's point of the polynomials through the key. -/
def ShowsShare : Prop :=
  (∀ (G : Setup) (z : Stand G) (j : Party G), (∀ key v, (key, v) ∈ (z.history j).stored ↔ (j, key, v) ∈ z.s.stored) ∧
    ∀ a ∈ z.s.runs, a.party = j → a.own ∈ (z.history j).online) ∧
  ∃ G : Setup, G.Fit ∧ G.n = 3 ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
    ∃ xs z key c, Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ G.members key.committee = univ ∧ ∀ j, ∃ shown y,
      z.answer (.fall j) = pure (some shown, y) ∧ (key, curve (G.f key.committee) c (G.point j)) ∈ shown.stored
/-- On such a path the share of each party wins at its own place while the party stands, and by the test that the holder never fell it does not win there
once the party has fallen. At another place it may still win on this path. ThiefNeedsLastFall has a path where it wins at no place. -/
def ShownShareIsNoWin : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ (xs : _) (z : Stand G) (key : KeyInfo) (c : _), Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ (G.members key.committee).Nonempty ∧
    ∀ j ∈ G.members key.committee, ∃ no v, z.s.stored[no]? = some (j, key, v) ∧ Path g z [.fall j] (z.without j) ∧
      ∀ o ∈ [Win.shareModP no (both fun k => (v k).1), .shareModQ no fun k => (v k).2], ∀ onMu,
        fixed g (stock true onMu o z) = .pure true ∧ fixed g (stock true onMu o (z.without j)) = .pure false
/-- What a run with the transcript d and the private parts o holds, read from what a fall shows and from the set F of parties that fell before. -/
def heldFrom (F : Finset (Party G)) (shown : Shown G) (d : Transcript G) (o : Private G × (ℕ → Pair)) : PartyState G :=
  ⟨fun i => (o.1.named i).getD (if i ∈ F then 0 else (d.sid.bind (shown.rows.lookup ·)).getD 0 i), o.1.received, o.2⟩
/-- A fall shows all that each run of the party holds before its commit point. No claim is made on the messages. In the model each is computed
from this and from the replies. -/
def ShowsAll : Prop := ∀ (G : Setup) (z : Stand G) (a : PrepRun G), a ∈ z.w.runs → a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers →
  a.own ∈ (z.history a.party).prep ∧ @World.own (Bad.of z.fallen) G z.w a = heldFrom z.fallen (z.history a.party) a.transcript a.own
/-- A fact on values, outside the game: the points of the fallen members lie on polynomials of degree f through each secret. -/
def FewPointsFitAll : Prop := ∀ (G : Setup) (F : Finset (Party G)) (ρ : ℕ) (c : ℕ → Vals) (v : Vals), G.Fit → G.Bears F →
  ∃ c' : ℕ → Vals, c' 0 = v ∧ ∀ j ∈ G.members ρ ∩ F, curve (G.f ρ) c' (G.point j) = curve (G.f ρ) c (G.point j)

/-! ## Signing across a fall -/
/-- The sum of what the rounding parties told the coordinator in round 3 of the session of d. -/
def told (w : World G) (d : Transcript G) (n : ℕ) : Fq :=
  ∑ i ∈ d.task.rounders, (w.peerRun d i).elim 0 fun a => a.log.reverse[2]?.elim 0 fun y => (y.2.toCoordinator n).2
/-- Party i holds the points o and has sent n messages of the signing session that opens with the transcript d. The last one gives the
coordinator v. -/
def Sent (s : State G) (d : Transcript G) (i : Party G) (n : ℕ) (o : OutputShares) (v : Vals) : Prop := ∃ a ∈ s.runs, a.party = i ∧ a.own.2 = o ∧
  a.transcript.task = d.task ∧ a.transcript.past.drop (n - 1) = d.past ∧ a.log.length = n ∧ ∃ y ∈ a.log.head?, y.2.toCoordinator = v
/-- Party i has sent all six messages of that session, and the last one gives the coordinator v. -/
def SentAll (s : State G) (d : Transcript G) (i : Party G) (v : Vals) : Prop := ∃ a ∈ s.runs, a.party = i ∧ a.transcript.task = d.task ∧
  a.transcript.past.drop 5 = d.past ∧ a.log.length = 6 ∧ ∃ y ∈ a.log.head?, y.2.toCoordinator = v
/-- Signer j alone has fallen, and the other parties of the batch, who hold the points o, have sent all six messages of the signing session d on attempt τ.
The response is the sum of the interpolated shares, the public part of the nonce and an offset. The interpolated shares are y + c s1, where y is
the value at 0 of their points of the nonce and c has 49 coefficients other than 0, and c t1 2^13 passes 2γ₂ at some place. Verify takes the
signature with at most 55 hints. On each other message, and less the interpolated shares, y or c s1, the response is short and Verify
refuses it under all hints. The output names the share of a party that never fell, and the caps hold. It does not win, and it wins
with the record of signing sessions emptied. The offset, the challenge hash and c are those that the protocol picks from the image of the whole nonce. -/
def Signs (g : Tables) (z : Stand G) (j : Party G) (S : Finset (Party G)) (key : KeyInfo) (s : Pair) (K : Size) (τ no : ℕ) (msg : Bytes) (d : Transcript G)
    (o : Party G → OutputShares) (σ : Sig) : Prop := ∃ (share : Party G → Vals) (x : ℕ → Moulin.Fp) (k : Fin 8192) (c : Shared.Gauss.Chal),
  let t : Task G := .batch S key K; let pk := key.pk (g (Ora.a key.rho))
  let at0 (v : Party G → Vals) : Vec 5 Fq := fun i => (through G.point (S.erase j) v 0 i).2; let y := at0 (o · (.nonce τ))
  j ∈ t.signers ∧ z.falls = [j] ∧ d.task = t ∧ (∃ r ∈ d.past.head?, r.request = ([τ], msg)) ∧ (∀ i ∈ S.erase j, Sent z.s d i 6 (o i) (share i)) ∧
  (∀ i ∈ S, ∃ b ∈ z.w.peerRun d i, ∃ κ ∈ b.result, κ.revealed τ = some x) ∧
  (σ.z = fun i => at0 share i + told z.w d (2816 * candidateOf t (d.reply 3) τ + i) + (rounded t x 0).1 i + offset k i) ∧
  Picked g t.row pk msg (enc' 14 (imageOf pk.A fun i => (through G.point (S.erase j) (o · (.nonce τ)) 0 i).2 +
    told z.w d (2816 * candidateOf t (d.reply 3) τ + i) + (flat (rounded t x 0) i : ℤ))) ⟨k, σ.ct, c⟩ ∧
  at0 share = y + scale c (modq s.1) ∧ #{i | c i ≠ 0} = 49 ∧ 523776 < size (centred (scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ∧
  Accepted g pk msg σ ∧ (∀ m ≠ msg, Refused g pk m σ.ct σ.z) ∧ (∀ v ∈ [at0 share, y, scale c (modq s.1)], Refused g pk msg σ.ct (σ.z - v)) ∧
  (∃ e ∈ z.s.stored[no]?, e.2.1 = key) ∧ z.Counts (.forged no msg σ) ∧ ∀ onMu, fixed g (stock false onMu (.forged no msg σ) z) = .pure false ∧
    fixed g (stock false onMu (.forged no msg σ) { z with s := { z.s with sessions := [] } }) = .pure true
/-- A batch under a key other than 0 is ready at each party with attempt τ unspent, and no signing session is open. Then signer j falls,
and the others sign on this batch. Party j never began the session, so the message counts as signed through its fall alone: the same
output wins if the fall is taken off the record. -/
def SignsAcrossFall : Prop := ∃ (G : Setup) (g : Tables) (xs ys : List (Act G)) (z₀ z : Stand G) (j : Party G) (S : Finset (Party G))
  (key : KeyInfo) (s : Pair) (c : ℕ → Vals) (K : Size) (τ no : ℕ) (msg : Bytes) (d : Transcript G) (o : Party G → OutputShares) (σ : Sig),
  G.Fit ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ Holds g z₀ key s c ∧ s.1 ≠ 0 ∧ z₀.s.sessions = [] ∧
  (∀ i ∈ S, ∃ a ∈ z₀.s.runs, a.party = i ∧ a.transcript = ⟨d.task, d.past.tail⟩ ∧ a.own.2 = o i ∧ ∃ p, a.result = some (some p) ∧ p.image τ ≠ none) ∧
  Path g z₀ (.fall j :: ys) z ∧ Signs g z j S key s K τ no msg d o σ ∧ (∀ y ∈ z.s.tags, ¬ (y.1 = j ∧ y.2.1 = d)) ∧
  ∀ onMu, fixed g (stock false onMu (.forged no msg σ) { z with falls := [] }) = .pure true
/-- For each n from 1 to 5, signer j falls inside a signing session, when each party has sent n of its six messages, and the others sign. -/
def SignsAcrossLateFall : Prop := ∀ n ∈ Icc 1 5, ∃ (G : Setup) (g : Tables) (xs ys : List (Act G)) (z₀ z : Stand G) (j : Party G)
  (S : Finset (Party G)) (key : KeyInfo) (s : Pair) (K : Size) (τ no : ℕ) (msg : Bytes) (d : Transcript G) (o : Party G → OutputShares) (σ : Sig),
  G.Fit ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ Finds (g (Ora.a key.rho)) key.t s ∧ s.1 ≠ 0 ∧ (∀ i ∈ S, ∃ v, Sent z₀.s d i n (o i) v) ∧
  Path g z₀ (.fall j :: ys) z ∧ z.s.runs.length = z₀.s.runs.length ∧ Signs g z j S key s K τ no msg d o σ
/-- By the definition of the verdict, a signature on the message of a signing session does not win once each signer has fallen or has sent
the first message, in six rounds or in four, and under the verdict on μ neither does one on a message with this μ. An output at the place of a party that fell never wins. -/
def SignedIsNoWin : Prop := ∀ (G : Setup) (z : Stand G) (g : Tables) (no : ℕ) (y : Party G × KeyInfo × Vals), z.s.stored[no]? = some y →
  (∀ d m mu σ, (y.2.1.keyNo, d, m, mu) ∈ z.s.sessions → (∀ i ∈ d.task.signers, i ∈ z.fallen ∨ (∃ e ∈ z.s.tags, e.1 = i ∧ e.2.1 = d) ∨ (i, d) ∈ z.s.fast.marks.map (·.1)) →
    fixed g (z.wins false (.forged no m σ)) = .pure false ∧
    ∀ m', fixed g (digest hash (y.2.1.pk (g (Ora.a y.2.1.rho))) m') = .pure mu → fixed g (z.wins true (.forged no m' σ)) = .pure false) ∧
  (y.1 ∈ z.fallen → ∀ onMu (o : Win), o.place = no → fixed g (z.wins onMu o) = .pure false)
/-- The caps at the one set F: runs count at the least holder outside F, and attempts at the least signer outside F. -/
def CappedAt (z : Stand G) (F : Finset (Party G)) : Prop := letI := Bad.of F
  (∀ t : Task G, z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) ≤ t.cap.2) ∧
  ((z.opened.filter fun y => y.2.1.IsSpender y.1).map (·.2.2)).sum ≤ G.maxAttempts
/-- A control on the cap on key generations. For each table and each key that passes the key test a path makes this key, and naming it wins, also
once the least member i has fallen. If i, before any fall, starts one more key generation than the cap allows, naming the key loses. It still
loses once i has fallen, though the caps hold at the final set. The count passes to the next party: if the second least member i' makes this start,
naming the key wins while i stands and loses once i has fallen. The caps are read at each subset of the fallen parties. After this start, with i'
and then i on the record of falls (a state off the path), they fail at {i} alone. -/
def CapsAtTheEnd : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ (xs : _) (z z' z'' : Stand G) (key : KeyInfo) (c : _) (i i' : Party G) (no : ℕ),
    let Gives (y : Stand G) (b : Bool) := ∀ onMu, fixed g (stock true onMu (.key no s) y) = .pure b
    Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ (G.members key.committee).min = some i ∧ ((G.members key.committee).erase i).min = some i' ∧
    (∃ y ∈ z.s.stored[no]?, y.1 ≠ i ∧ y.2.1 = key) ∧ Gives z true ∧ Gives (z.without i) true ∧
    Path g z [.move (.start i (.keygen key.committee))] z' ∧ z'.s = z.s ∧ Path g z' [.fall i] (z'.without i) ∧
    Gives z' false ∧ Gives (z'.without i) false ∧ CappedAt (z'.without i) {i} ∧
    Path g z [.move (.start i' (.keygen key.committee))] z'' ∧ z''.s = z.s ∧ Path g z'' [.fall i] (z''.without i) ∧
    Gives z'' true ∧ Gives (z''.without i) false ∧ (∀ F ∈ [∅, {i'}, {i, i'}], CappedAt z'' F) ∧ ¬ Stand.Capped { z'' with falls := [i', i] }
/-- The limit of 55 hints matters: on some path a forgery with more hints wins under the plain verdict and loses under the verdict of the bounds.
In the proof H is constant, so Verify takes each vector of hints. -/
def HintLimit : Prop := ∃ (G : Setup) (g : Tables) (xs : _) (z : Stand G) (no : ℕ) (m : Bytes) (σ : Sig), G.Fit ∧ Path g .init xs z ∧
  fixed g (z.wins false (.forged no m σ)) = .pure true ∧ ∀ all, fixed g (stock all false (.forged no m σ) z) = .pure false

/-! ## The game can be won -/
/-- The adversary that makes the acts xs, whatever the replies, and outputs o. -/
def script (o : α) : List (Act G) → Prog (Act G) Act.Reply α
  | [] => .ret o
  | x :: xs => .ask x fun _ => script o xs
/-- At 128 parties an adversary makes moves, then lets 63 parties fall, and forges with a chance above 0. It meets the premise of the bounds at each
count from 2^13 up to 2^258 calls and 2^90 moves. A win needs a stored key, so it was made before the falls. In the proof nothing signs, and the forgery is a guess. -/
def CanBeWon : Prop := ∃ (xs : List (Move large)) (l : List (Party large)) (o : Win),
  let A : Attacker large Win := fun _ => script o (xs.map .move ++ l.map .fall)
  (∀ n ∈ Icc (2 ^ 13) (2 ^ 258), ∀ M ∈ Icc (2 ^ 13) (2 ^ 90), CountedFalls large A n M) ∧
  Leaves (fun r => #r.2.fallen = 63) ((A ()).serve Stand.answer .init) ∧ 0 < (gameFalls (stock false false)).chance A
/-- A quantum adversary with at most one call in superposition, whose answer the proof ignores, at most 2^13 classical calls and 2^13 moves ends
with 63 falls and forges with a chance above 0. The falls come last in the proof only. -/
def CanBeWonQuantum : Prop := ∃ A : Quantum.Attacker Unit (Act large) Act.Reply Win, Sized large (2 ^ 13) ∧ A.Caps Act.isOra 1 1 1 (2 ^ 13) ∧
  Sends Act.isOra A.shadow (2 ^ 13) ∧ Leaves (fun r => #r.2.fallen = 63) ((A.shadow ()).serve Stand.answer .init) ∧
  0 < (gameFalls (stock false false)).chance A.shadow

/-! ## One fall too many -/
/-- The game's answers when each committee tolerates f + 1 falls. -/
def loose : (x : Act G) → Stand G → X (x.Reply × Stand G)
  | .fall j, z => pure (if j ∉ z.fallen ∧ ∀ ρ, #(G.members ρ ∩ insert j z.fallen) ≤ G.f ρ + 1 then (some (z.history j), z.without j) else (none, z))
  | x, z => z.answer x
/-- The thief lets the parties of l fall, reads their shares of the key, interpolates at 0 and names the result at the place no. -/
def thief (l : List (Party G)) (no : ℕ) (key : KeyInfo) : Prog (Act G) Act.Reply Win := do
  let shown ← fallAll l
  let share (j : Party G) : Vals := (((l.zip shown).lookup j).join.bind fun y => y.stored.lookup key).getD 0
  pure (.key no (both fun i => (through G.point l.toFinset share 0 i).1.valMinAbs))
/-- Take a state with no fall in which all members hold shares of a key, a member outside l has the place no, and the caps hold at l. From each such
state the thief finds the key for sure and wins when f + 1 falls pass, and the game itself refuses its last fall. Such a state is reached for each key that passes the
key test. If its polynomials are constant, one fall already gives the key. ThiefNeedsLastFall has a state where they are not. -/
def OneFallTooMany : Prop :=
  (∀ (G : Setup) (g : Tables) (z : Stand G) (key : KeyInfo) (s : Pair) c (l : List (Party G)) (no : ℕ), G.Fit → z.falls = [] → Holds g z key s c →
    l.Nodup → l.length = G.f key.committee + 1 → l.toFinset ⊆ G.members key.committee → (∃ y ∈ z.s.stored[no]?, y.1 ∉ l ∧ y.2.1 = key) →
    Stand.Capped { z with falls := l } →
    (∃ y, (thief l no key).serve loose z = pure (.key no s, y) ∧ y.falls = l ∧ ∀ onMu, fixed g (stock true onMu (.key no s) y) = .pure true) ∧
    ∃ o y, (thief l no key).serve Stand.answer z = pure (o, y) ∧ y.falls = l.dropLast) ∧
  ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
    ∃ (xs : _) (z : Stand G) (key : KeyInfo) (c : _) (l : List (Party G)) (no : ℕ), Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ l.Nodup ∧ l.length = G.f key.committee + 1 ∧
      l.toFinset ⊆ G.members key.committee ∧ (∃ y ∈ z.s.stored[no]?, y.1 ∉ l ∧ y.2.1 = key) ∧ Stand.Capped { z with falls := l }

/-! ## Falls at the start give the static game -/
/-- The state of the static game at the set of fallen parties. Its count of attempts is read from the log of opened signing sessions, and
its pads are those among the signers that stand. -/
def static (z : Stand G) : GameState G := letI := Bad.of z.fallen
  (z.w, { z.s with
    attemptsSpent := ((z.opened.filter fun y => y.2.1.IsSpender y.1).map (·.2.2)).sum
    fast.pads := z.links.map fun y => (y.1, padAmong y.2 (y.1.task.signers \ G.corrupt)) })
section
variable [Bad]
/-- The hooks of the static game with one change: the pads of a transcript are drawn at the first step on it, also if the signer's test
fails, and they are listed once. -/
def earlyHooks : Hooks G X := { realHooks with
  pad a f x s := let d := a.transcript; do
    let (v, s) ← (s.fast.pads.lookup d).elim ((fun π => let v := padAmong π (d.task.signers \ G.corrupt)
      (v, { s with fast.pads := s.fast.pads ++ [(d, v)] })) <$> sample (unif (Table G))) fun v => pure (v, s)
    pure (if f.holds (s.last a) then s.formed a f ((f.body (additiveShares d.task a.party a.own.2)).sum + v a.party + x) else (0, s)) }
/-- The static game with these hooks. -/
def earlyGame (last : α → State G → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init)) (host (mode earlyHooks fun _ _ _ => pure 0)) fun a z => last a z.2
/-- The move exceeds no cap on key generations, batches, resharings or attempts, and in a resharing it names streams with corrupt parties alone. -/
def Plain (y : GameState G) : Move G → Prop
  | .start j t => t.IsLeader j → y.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2
  | .online (.sign c ts _) | .online (.fastSign c ts _ _) => ∀ a ∈ y.2.runs[c]?, y.2.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts
  | .reply c _ p => ∀ a ∈ y.1.runs[c]?, a.transcript.task.receivers ≠ ∅ → ∀ i ∉ G.corrupt, p.named i = none
  | _ => True
/-- On each path of the static game each move is plain. -/
def PlainOn : Prog (Move G) Move.Reply α → GameState G → Prop
  | .ret _, _ => True
  | .draw _ k, y => ∀ b, PlainOn (k b) y
  | .ask x k, y => Plain y x ∧ Leaves (fun r => PlainOn (k r.1) r.2) (host (mode realHooks fun _ _ _ => pure 0) x y)
end
/-- The parties of l fall, and then the static adversary A runs. -/
def afterFalls (l : List (Party G)) (A : Adversary G α) : Attacker G α := fun _ => do
  let _ ← fallAll l; (A ()).via fun x => call (Act.move x)
/-- On a plain move the game with falls answers as the static game at the set of fallen parties, where that game draws its pads early. -/
def SameMove : Prop := ∀ (G : Setup) (z : Stand G) (x : Move G), letI := Bad.of z.fallen; Plain (static z) x →
  (fun r => (r.1, static r.2)) <$> z.answer (.move x) = host (mode earlyHooks fun _ _ _ => pure 0) x (static z)
/-- Drawing the pads at the first step on a transcript, before the test, does not change the chance under the plain verdict in the copy of the
static game. -/
def EarlyPads : Prop := ∀ (G : Setup) (C : Finset (Party G)) (A : Adversary G Win) (onMu : Bool), letI := Bad.of C
  (earlyGame (adversaryWins onMu)).chance A = (game (adversaryWins onMu)).chance A
/-- An adversary whose falls come first, and whose moves are plain, wins with the same chance as in the static game at the set of these parties. With
no fall this is the static game at the empty set. -/
def SameGame : Prop := ∀ (G : Setup) (l : List (Party G)) (A : Adversary G Win) (onMu : Bool), l.Nodup → G.Bears l.toFinset →
  letI := Bad.of l.toFinset; PlainOn (A ()) GameState.init →
    (gameFalls (Stand.wins onMu)).chance (afterFalls l A) = (game (adversaryWins onMu)).chance A
end MoulinHelped.Adaptive.Witness
