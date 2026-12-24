import MoulinHelped.Adaptive.Witness.Spec
/-! # Falls inside runs and beside a resharing

Paths, tables and places are as in `Witness/Spec`, with the limits of its runs. In the proofs each committee has three parties. Where a fall
is inside a run, one party falls, and the path then sends the messages that this party would send if it were honest. No witness has a packed batch, a
run that goes on after a fall before its first reply, several falls inside one run, the fall of a new party inside a resharing, or a fall
between a commit point and the end of a key generation, batch or resharing, where the tag test and the deposit lie. In the resharings the old party that falls deals 0.
The two claims on resharings do not tie the sum that opens the masked share to the parties' messages. `Witness/Tags` does. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open MoulinHelped.Correct (Tables Accepted Refused offset)
variable {G : Setup}

/-- Each member of the key's committee outside F has reported the key and stored its point of the polynomials c through the secret s with its tags. -/
def HoldsBut (g : Tables) (z : Stand G) (F : Finset (Party G)) (key : KeyInfo) (s : Pair) (c : ℕ → Vals) : Prop :=
  Finds (g (Ora.a key.rho)) key.t s ∧ Tagged (G.params key.committee).row s (c 0) ∧
  ∀ j ∈ G.members key.committee \ F, (j, key) ∈ z.s.reports ∧ (j, key, curve (G.f key.committee) c (G.point j)) ∈ z.s.stored
/-- For each table and each key that passes the key test: a dealer falls in the key generation I, when each member has got the deal and
has sent its message of round 3, and none has passed the commit point. The fall shows its streams with each other party. No run begins
after it. The others go on, pass the commit point of I and store shares of this key, the dealer stores none, and the caps hold. -/
def CommitsAcrossFall : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ (xs ys : List (Act G)) (z₀ z : Stand G) (j : Party G) (key : KeyInfo) (c : ℕ → Vals) (shown : Shown G) (I : SessionId G) (T : Table G),
    let t : Task G := .keygen key.committee
    Path g .init xs z₀ ∧ z₀.falls = [] ∧ z₀.w.committed = [] ∧ j ∈ t.dealers ∧
    (∀ i ∈ t.parties, ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.task = t ∧ a.transcript.sid = some I ∧ a.transcript.past.length = 2 ∧ a.wait.isSome) ∧
    z₀.answer (.fall j) = pure (some shown, z₀.without j) ∧ z₀.w.tables = [(I, T)] ∧ shown.rows = [(I, fun i => (T j i, T i j))] ∧
    Path g (z₀.without j) ys z ∧ z.falls = [j] ∧ z.w.runs.length = z₀.w.runs.length ∧ z.w.committed.map (·.1) = [I] ∧
    HoldsBut g z {j} key s c ∧ (∀ y ∈ z.s.stored, y.1 ≠ j) ∧ z.Capped
/-- A party that deals and rounds falls in the batch I under a key other than 0, when each party has sent its message of round 3, which holds
the rounded values, and none has passed the commit point. The fall shows its streams. No run before a commit point begins after it. The
others pass the commit point of I and send all six messages of a signing session on it. The response is the sum of the interpolated shares,
the public part of the nonce, with the fallen party's rounded values, and an offset. The clauses of Signs on y, c, t1 and the pick are not claimed, and in
the proof the rounded values sum to 0. Verify takes the signature, and it refuses the short response on each other message and less the
interpolated shares. The output names the share of a party that never fell, and the caps hold. -/
def SignsAfterEarlyFall : Prop := ∃ (G : Setup) (g : Tables) (xs ys : List (Act G)) (z₀ z : Stand G) (j : Party G) (S : Finset (Party G))
  (key : KeyInfo) (s : Pair) (c : ℕ → Vals) (K : Size) (τ no : ℕ) (msg : Bytes) (d : Transcript G) (I : SessionId G) (T : Table G) (shown : Shown G)
  (share : Party G → Vals) (x : ℕ → Moulin.Fp) (k : Fin 8192) (σ : Sig), let t : Task G := .batch S key K; let pk := key.pk (g (Ora.a key.rho))
  let own : Vec 5 Fq := fun i => (through G.point (S.erase j) share 0 i).2
  G.Fit ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ Holds g z₀ key s c ∧ s.1 ≠ 0 ∧ j ∈ t.dealers ∧ j ∈ t.rounders ∧
  (∀ i ∈ S, ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.task = t ∧ a.transcript.sid = some I ∧ a.transcript.past.length = 2 ∧ a.wait.isSome) ∧
  I ∉ z₀.w.committed.map (·.1) ∧ z₀.w.tables.lookup I = some T ∧
  z₀.answer (.fall j) = pure (some shown, z₀.without j) ∧ (I, fun i => (T j i, T i j)) ∈ shown.rows ∧
  Path g (z₀.without j) ys z ∧ z.falls = [j] ∧ z.w.runs.length = z₀.w.runs.length ∧ I ∈ z.w.committed.map (·.1) ∧
  d.task = t ∧ d.sid = some I ∧ (∃ r ∈ d.past.head?, r.request = ([τ], msg)) ∧ (∀ i ∈ S.erase j, SentAll z.s d i (share i)) ∧
  (∀ i ∈ S.erase j, ∃ b ∈ z.w.peerRun d i, ∃ κ ∈ b.result, κ.revealed τ = some x) ∧
  (σ.z = fun i => own i + told z.w d (2816 * candidateOf t (d.reply 3) τ + i) + (rounded t x 0).1 i + offset k i) ∧
  Accepted g pk msg σ ∧ (∀ m ≠ msg, Refused g pk m σ.ct σ.z) ∧ Refused g pk msg σ.ct (σ.z - own) ∧
  (∃ y ∈ z.s.stored[no]?, y.2.1 = key) ∧ z.Counts (.forged no msg σ)
/-- For each table and each key that passes the key test: the key moves to a new committee by a resharing from T = f + 1 old parties,
with its tags and its tag key, which is other than 0 in the extension field mod P and in that mod q. After it has ended, f old and f new
parties fall, each fall shows a share of this key, and by the rule on falls no further member of the two committees can fall. An adversary
that names the key at the place of a new party that stands still wins, so the 2f falls do not void the win. Nothing is claimed on what 2f
shares hide. In the proof the masks and pads of the resharing are 0, so each new party holds the key whole, and the tag key, the coin and the multiplier of the tag test are 1. -/
def ResharesWithFalls : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ (xs : List (Act G)) (z₀ z : Stand G) (key : KeyInfo) (S : Finset (Party G)) (ρ no place : ℕ)
  (c c' : ℕ → Vals) (l l' : List (Party G)), let key' : KeyInfo := { key with runNo := no, committee := ρ }
  (Task.reshare S key ρ).Ok ∧ #S = G.threshold key.committee ∧ #S = G.f key.committee + 1 ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ HoldsBut g z₀ ∅ key s c ∧ HoldsBut g z₀ ∅ key' s c' ∧
  IsUnit (tagKey (c 0)) ∧ c' 0 = cut (5912, 2608) (c 0) ∧
  (∀ j ∈ S ∪ G.members ρ, ∃ a ∈ z₀.s.runs, a.party = j ∧ a.transcript.task = .reshare S key ρ ∧ a.own.1 = no) ∧
  l.toFinset ⊆ S ∧ l.length = G.f key.committee ∧ l'.toFinset ⊆ G.members ρ ∧ l'.length = G.f ρ ∧
  (∃ r, (fallAll (l ++ l')).serve Stand.answer z₀ = pure (r, z) ∧ ∀ y ∈ (l ++ l').zip r, ∃ shown ∈ y.2,
    (if y.1 ∈ l then (key, curve (G.f key.committee) c (G.point y.1)) else (key', curve (G.f ρ) c' (G.point y.1))) ∈ shown.stored) ∧
  z.falls = l ++ l' ∧ (∀ j ∈ G.members key.committee ∪ G.members ρ, z.answer (.fall j) = pure (none, z)) ∧
  (∃ y ∈ z.s.stored[place]?, y.2.1 = key') ∧ ∀ onMu, fixed g (stock true onMu (.key place s) z) = .pure true
/-- For each table, each key that passes the key test and n = 1, 2: an old party falls inside a resharing from T = f + 1 old parties, when each party has got n replies
and none has passed the commit point, so no share for the new committee is stored yet. At n = 1 it has sent its deal, and at n = 2 also its commit echo. The fall shows its share of the key and
its streams in this session. No run begins after the fall, each other party passes the commit point in this session, and each new party
stores and reports a share of the same key, tags and tag key, which is other than 0 in the extension field mod P and in that mod q, under the number of this session. The caps are not claimed, and the limits of the proof are those above. -/
def ResharesAcrossFall : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) → ∀ n ∈ [1, 2],
  ∃ (xs ys : List (Act G)) (z₀ z : Stand G) (key : KeyInfo) (S : Finset (Party G)) (ρ no : ℕ) (c c' : ℕ → Vals) (j : Party G) (I : SessionId G)
    (T : Table G) (shown : Shown G), let t : Task G := .reshare S key ρ
  t.Ok ∧ #S = G.threshold key.committee ∧ #S = G.f key.committee + 1 ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ HoldsBut g z₀ ∅ key s c ∧
  IsUnit (tagKey (c 0)) ∧ c' 0 = cut (5912, 2608) (c 0) ∧ I.1 = t ∧ z₀.w.committed.length = 1 ∧
  (∀ a ∈ z₀.w.runs, a.wait.isSome → a.transcript.sid = some I) ∧ (∀ y ∈ z₀.s.stored, y.2.1.committee ≠ ρ) ∧
  (∀ i ∈ S ∪ G.members ρ, ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.sid = some I ∧ a.transcript.past.length = n ∧ a.wait.isSome) ∧
  j ∈ S ∧ z₀.answer (.fall j) = pure (some shown, z₀.without j) ∧ (key, curve (G.f key.committee) c (G.point j)) ∈ shown.stored ∧
  (I, T) ∈ z₀.w.tables ∧ (I, fun i => (T j i, T i j)) ∈ shown.rows ∧
  Path g (z₀.without j) ys z ∧ z.falls = [j] ∧ z.w.runs.length = z₀.w.runs.length ∧
  (∀ i ∈ (S ∪ G.members ρ).erase j, ∃ a ∈ z.w.runs, a.party = i ∧ a.transcript.sid = some I ∧ a.result.isSome) ∧
  (z.w.committed.map (·.1))[no]? = some I ∧ HoldsBut g z ∅ { key with runNo := no, committee := ρ } s c'
/-- The control of one fall too many on shares that differ from the key. For each table and each key that passes the key test, a path reaches
a state in which each share differs from the value at 0 in each coefficient of the key, mod P and mod q, and in which the share that a fall shows
wins at no place of this key, though the caps hold after the fall of each party of l. There the thief wins when f + 1 falls pass, and it loses in the game itself, though the caps hold after the
falls that pass. The loss is that of this thief, which reads the missing share as 0. No secrecy is claimed. -/
def ThiefNeedsLastFall : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ (xs : _) (z : Stand G) (key : KeyInfo) (c : _) (l : List (Party G)) (no : ℕ), Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧
    (∀ j ∈ G.members key.committee, let v := curve (G.f key.committee) c (G.point j)
      (∀ k < 2816, (v k).1 ≠ (c 0 k).1) ∧ (∀ k < 1280, (v k).2 ≠ (c 0 k).2) ∧ ∀ place, (∃ y ∈ z.s.stored[place]?, y.2.1 = key) →
        ∀ o ∈ [Win.shareModP place (both fun k => (v k).1), .shareModQ place fun k => (v k).2], ∀ onMu,
          fixed g (stock true onMu o (z.without j)) = .pure false) ∧
    l.Nodup ∧ l.length = G.f key.committee + 1 ∧ l.toFinset ⊆ G.members key.committee ∧ (∃ y ∈ z.s.stored[no]?, y.1 ∉ l ∧ y.2.1 = key) ∧
    (∀ j ∈ l, (z.without j).Capped) ∧ Stand.Capped { z with falls := l.dropLast } ∧ ∀ onMu,
      fixed g ((thief l no key).serve loose z >>= fun r => stock true onMu r.1 r.2) = .pure true ∧
      fixed g ((thief l no key).serve Stand.answer z >>= fun r => stock true onMu r.1 r.2) = .pure false
end MoulinHelped.Adaptive.Witness
