import GyreHelped.Links.Witness.PlayRelay
import GyreHelped.Links.Witness.PlayCount
import GyreHelped.Engine.Witness.Relay.Signed
/-! # An honest coordinator on real links

This file names what a table of the oracle gives an honest run on real links (keys, MACs, values and digests), the tables on which
the two ends of each pair hash one key (`Choice.Meets`), the coordinator of the hand-off and the three rounds (`coord`), which reads the
parties' replies, the public key and the group's public part alone, and marks on the replies of a run (`Never`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open Gyre.Online (cOf ctOf muOf)
open GyreHelped.Layer (Share KeyShare highOfPacked)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}

/-! ## What a table gives -/

namespace Choice
variable (C : Choice p L κ S) (σ : Fin S) (r : Run p)
/-- The digest of an input. -/
def digest (x : Node p) : Digest := C.plain (.hash x)
/-- The digest after a view, from the digest `d`: it takes in each input but the coins. -/
def chain {k : ℕ} (node : Digest → Input k → Node p) (d : Digest) (V : List (Input k)) : Digest :=
  V.foldl (fun d i => if i matches .coin _ then d else C.digest (node d i)) d
/-- The key that `a` hashes for its peer `b`, from the secret that it sent and the one that it decapsulated from `b`'s ciphertext. -/
def pairKey (fresh : Bool) (a b : Party p) : Key :=
  C.raw (Net.ordered fresh r a b (((net p L).link σ fresh a b).elim 0 fun x => (C.z.links x).2)
    (κ.decaps (C.z.keys ((net p L).pair σ fresh a)).2 (carried C.z σ fresh a b)))
/-- The pair key (`true`) or run key of `a` with `b`, which is a private seed if `b` is `a`. -/
def key (lasting : Bool) (a b : Party p) : Key :=
  if b = a then (if lasting then (C.own r a).1 else (C.own r a).2) else C.pairKey σ r (!lasting) a b
/-- The MAC from `a` to `b` on a text. -/
def mac (a b : Role p) (z : Text p) : Key :=
  C.raw (.tag (C.key σ r ((net p L).lasting (.inr z)) (party a) (party b)) (party a) (party b) z)
/-- The value from `a` to `b` at an input. -/
def value (a b : Role p) (y : Value p) : y.Out L :=
  C.raw (.use (C.key σ r ((net p L).lasting (.inl y)) (party a) (party b)) (party a) (party b) y)
/-- The nonce of a party. -/
def nonce (a : Role p) (x : TaskNo p ⊕ ℕ) : Digest :=
  C.raw (.nonce (C.own r (party a)).1 (party a) (unif Key).support_nonempty.some x)
/-- The two ends of each pair hash one key when each ciphertext is delivered as it was sent. -/
def Meets : Prop := ∀ fresh (a b : Role p), party a ≠ party b → C.pairKey σ r fresh (party a) (party b) = C.pairKey σ r fresh (party b) (party a)
/-- Each encapsulation between honest parties decapsulates to its secret. -/
def Opens : Prop := ∀ x, κ.decaps (C.z.keys ((net p L).host x)).2 (C.z.links x).1 = (C.z.links x).2
/-- Party `a` is linked in run `r`, with the keys that the table gives. -/
def Tied (B : Wires p L κ) (a : Role p) : Prop := ∃ l k, B.1 r (party a) = .linked l k ∧
  ∀ b : Role p, l (party b) = C.key σ r true (party a) (party b) ∧ k (party b) = C.key σ r false (party a) (party b)
end Choice

/-! ## The coordinator -/

/-- A program of the adversary. -/
abbrev Prg (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Prog (Move p L κ) Move.Reply
/-- One move. -/
def play (mv : Move p L κ) : Prg p L κ mv.Reply := call mv
/-- A call of the hash that gives digests. -/
def hashOf (x : Node p) : Prg p L κ Digest := play (.oracle (.hash x))
/-- One move for each member of a set. -/
def forEach {n : ℕ} {α : Type} (T : Finset (Fin n)) (f : Fin n → Prg p L κ α) (a : α) : Prg p L κ (Fin n → α) :=
  each n fun j => if j ∈ T then f j else pure a

/-- **An honest coordinator** of the hand-off and the three rounds, for lane `l` of group 0 of the batch named `rid` under the key named
`kid`, with the public key `pk` and the group's public part `P`. It reads the replies alone. Each holder draws a nonce; each sender
hands off; each signer gets the XOR of the MACs that the senders sent it; the coordinator's share is the senders' messages weighted at
the lane; it relays the sum of each round, reads each signer's seed from the sum of the locks, calls `G` there under the digest of the
rounds, and removes it from the packed mask. -/
def coord (H : Bytes → Out) (E : Rho → Mat) (r : Run p) (pk : Rho × Vec 6 Fq) (kid rid : Digest) (P : Pub p) (T : Finset (Fin p.N))
    (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) : Prg p L κ Sig := do
  let mu := muOf H (.of (pk.1, E pk.1) pk.2) msg
  let ns ← each p.N fun i => play (.nonce i r)
  let rq : Request p := ⟨[0], T, fun i => ((ns i).map (·.2)).getD 0, level, senders⟩
  let sent ← forEach senders (fun b => play (.handoff b.val rq)) ([], 0)
  let own : Share L p.N := Deal.handoffHeld senders (fun b => (sent b).1.headD 0) l
  let _ ← forEach T (fun i => play (.accept i r rid rq [P] (∑ b ∈ senders, (sent b).2 i))) false
  let lab ← hashOf (.label kid rid rq [P])
  let r1 ← forEach T (fun j => play (.round1 (j, r, lab, 0, l) msg)) none
  let e := own.2.2.1 + ∑ j ∈ T, (r1 j).getD 0
  let w1 := highOfPacked (P l).2 e
  let c := cOf H mu w1
  let r2 ← forEach T (fun j => play (.round2 (j, r, lab, 0, l) e)) none
  let y := (own.1, own.2.1) + ∑ j ∈ T, (r2 j).getD 0
  let psi' := y.2 - 16 • scale c pk.2
  let r3 ← forEach T (fun j => play (.round3 (j, r, lab, 0, l) y.1 psi')) none
  let locks := own.2.2.2.2 + ∑ j ∈ T, ((r3 j).getD 0).2
  let d ← hashOf (.replies (← hashOf (.reply (← hashOf (.attempt lab 0 l msg)) e)) y.1 psi')
  let G ← forEach T (fun j => play (.oracle (.lock d j (locks j)))) 0
  pure (GyreHelped.Witness.signatureOf (E pk.1) pk.2 (ctOf H mu w1) c (w1, y.1, psi') (own.2.2.2.1 + ∑ j ∈ T, (((r3 j).getD 0).1 - G j)))

/-- Nothing is spent, no holder has drawn a nonce or taken a label, and no round has been asked. -/
def Unsigned (s : State p L) : Prop :=
  s.spent = [] ∧ s.nonces = [] ∧ s.takes = [] ∧ ∀ x, s.msg1 x = none ∧ s.e2 x = none ∧ s.v3 x = none
/-- Helper `b` has spent group 0 of a batch process of its own in run `r`. -/
def Spent (s : State p L) (r : Run p) (b : Fin p.M) : Prop :=
  ∃ n x, s.batches[n]? = some x ∧ x.core.party = .inl b ∧ x.core.run = r ∧ (n, 0) ∈ s.spent

/-! ## Replies -/

/-- A mark on replies. -/
abbrev Mark (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := (mv : Move p L κ) → mv.Reply → Bool
/-- A refusal: a nonce, a hand-off, a take or a round that is answered with nothing. -/
def refused : Mark p L κ
  | .nonce .., y => Option.isNone y | .handoff .., y => List.isEmpty y.1 | .accept .., y => !y
  | .round1 .., y => Option.isNone y | .round2 .., y => Option.isNone y | .round3 .., y => Option.isNone y | _, _ => false
/-- An answer in round 3. -/
def answered3 : Mark p L κ | .round3 .., y => Option.isSome y | _, _ => false
variable (C : Choice p L κ S) (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) in
/-- On the run of the program from `u` on the table, no move gets a reply that `φ` marks. Each draw takes the value that `exec` takes. -/
def Never {α : Type} (φ : Mark p L κ) : Prg p L κ α → Both p L κ → Prop
  | .ret _, _ => True
  | .draw l k, u => Never φ (k l.support_nonempty.some) u
  | .ask mv k, u => φ mv (step C cap H E sl mv u).1 = false ∧ Never φ (k (step C cap H E sl mv u).1) (step C cap H E sl mv u).2

/-! ## Counts -/

/-- A call of the keyed oracle, or a request for more than one group. -/
def odd : Move p L κ → Bool
  | .raw _ => true | .handoff _ rq | .accept _ _ _ rq _ _ => decide (1 < rq.groups.length) | _ => false
/-- The program makes at most `n` moves, none of them odd. -/
def Tame {α : Type} (c : Prg p L κ α) (n : ℕ) : Prop := c.Calls odd 0 ∧ c.Calls (fun _ => true) n
variable (p) in
/-- A bound on the calls that the parties' code makes for one move that is not odd. -/
def unitCost : ℕ := 8 * (18 * (p.M + p.N + 1) + (p.M + p.N))

/-! ## The state before the hand-off -/

variable (C : Choice p L κ S) (σ : Fin S) (r : Run p) (E : Rho → Mat) (sl : Key.Slots L) in
/-- All parties are linked, with the keys that the table gives, and nothing is spent, taken or signed. Batch process number `b` is helper
`b`'s and has passed the batch named `rid`. Each helper and each holder keeps the draw's public key under the name `kid`, and the holders'
shares lie on polynomials of degree below `T` through the draw's `s₁` and each `σᵢ` of the keys `K`. In setting B a holder keeps what it
stored from the helpers' last messages. -/
structure Prepared (kid rid : Digest) (k : Gyre.Circuit.KeyDraw) (K : Fin p.N → Fin L.ℓ → L.F) (u : Both p L κ) : Prop where
  tied : ∀ a, C.Tied σ r u.2 a
  rest : Unsigned u.1
  batch : ∀ b : Fin p.M, ∃ x, u.1.batches[b.val]? = some x ∧ x.core.party = .inl b ∧ x.core.run = r ∧ x.rid = some rid ∧
    ∃ o, x.signAt E x.core.view = .pass o
  helper : ∀ b, ∃ o, u.1.helperKey E sl b r = some (kid, o) ∧ (o.rho, o.t) = (k.2.2, image (E k.2.2) k.key)
  holder : ∃ f : Fq → KeyShare L p.N, Parts.Low (p.T - 1) f ∧ f 0 = (modq k.key.1, fun i => Layer.sigma L (E k.2.2) k.key (K i)) ∧
    ∀ i, u.1.holderKey E sl i r = some (kid, f (helperPt i), k.2.2, image (E k.2.2) k.key)

variable (C : Choice p L κ S) (σ : Fin S) (r : Run p) (E : Rho → Mat) (sl : Key.Slots L) in
/-- All parties are linked; helper `b`'s batch process, number `b`, has passed the batch named `rid` with the outputs `outs b` of group 0; it
keeps `keys b` under the name `kid`; holder `i` keeps `kf i` and `pk` under that name, and dealt the key `K i`; and nothing is signed. -/
structure Primed (kid rid : Digest) (outs : Fin p.M → Circuit.Out p.κ Fq) (keys : Fin p.M → KeyOut p L sl)
    (kf : Fin p.N → KeyShare L p.N) (pk : Rho × Vec 6 Fq) (K : Fin p.N → Fin L.ℓ → L.F) (u : Both p L κ) : Prop where
  tied : ∀ a, C.Tied σ r u.2 a
  rest : Unsigned u.1
  batch : ∀ b : Fin p.M, ∃ x, u.1.batches[b.val]? = some x ∧ x.core.party = .inl b ∧ x.core.run = r ∧ x.rid = some rid ∧
    ∃ (h : 0 < x.core.task.val) (o : _), x.signAt E x.core.view = .pass o ∧ o ⟨0, h⟩ = outs b
  helper : ∀ b, u.1.helperKey E sl b r = some (kid, keys b)
  holder : ∀ i, u.1.holderKey E sl i r = some (kid, kf i, pk)
  own : ∀ i, ((u.1.keyProc (keyDealer i) r).map (·.key)).getD 0 = K i
end GyreHelped.Links.Witness
