import MoulinHelped.Sealed.OnBytes.Proof.Eight
import MoulinHelped.Sealed.OnBytes.Proof.Eval
import MoulinHelped.Sealed.OnBytes.Proof.NodesRounds
import MoulinHelped.Sealed.OnBytes.Proof.Nodes
import MoulinHelped.Sealed.Proof.Inner.Top
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

/-! ## Runs at a fixed table -/
abbrev Fix (G : Setup) := (z : Cell G ⊕ Ora) → Below G z
abbrev Seen (G : Setup) := List ((Hashed G ⊕ Party G × Source) × Dig)
abbrev Under (G : Setup) := GameState G × Shelf G
variable (g : Fix G)
abbrev ora : Oracles := fun z => g (.inr z)
abbrev base (x : Point G) : x.Ans := g (.inl (.base x))
/-- Each value of the table has a chance above 0. -/
def Sound : Prop := ∀ z, g z ∈ (belowLaw G z).support
/-- Code of party i over ideal seals. It draws nothing. -/
abbrev lefts (i : Party G) (p : Steps G α) (s : Mid G) : α × Mid G := runs g true true true i p s
/-- Code of the books over the game. -/
def rights (p : Calls G α) (σ : Under G) : PMF (α × Under G) := fixed g (p.serve (lazyHost false) σ)
def acts (p : Act D α) (b : Books D) (σ : Under G) : PMF ((α × Books D) × Under G) := rights g (p.run b) σ

/-! ## What a party truly holds -/
variable (K : Keys G)
def runKey (i j : Party G) (rid : Dig) : Dig :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then base g (.keyed (K.1 (pairOf i j)) (.run rid (pairOf i j))) else g (.inl (.key rid (pairOf i j)))
def streams (i : Party G) (rid : Dig) (j : Party G) : PairStreams × PairStreams :=
  (base g (.streams (runKey g K i j rid) i j), base g (.streams (runKey g K i j rid) j i))
/-- The streams in the game: the last part holds the pads of the deposit among honest parties, and 0 toward corrupt ones. -/
def lined (i : Party G) (rid : Dig) (j : Party G) : PairStreams × PairStreams := let y := streams g K i rid j
  if j ∈ G.corrupt then (update y.1 .online 0, update y.2 .online 0) else
    (if i < j then update y.1 .online (g (.inl (.lane rid (i, j)))) else y.1, if j < i then update y.2 .online (g (.inl (.lane rid (j, i)))) else y.2)
/-- The part of a pad that comes from corrupt parties. -/
def known (i : Party G) (v : Dig) (S : Finset (Party G)) : Vals := ((others S i).map fun j =>
  let y : Lane := if j ∈ G.corrupt then base g (.keyed (K.1 (pairOf i j)) (.pad v (pairOf i j))) else 0
  if i < j then nth y else -nth y).sum
def seeds (x : Sown G) : Fin 64 → Dig := g (.inl (.seeds x.i x.s x.th))
def dithers (x : Sown G) (salt : Dig) : Fin 64 → Pair := fun c => ditherAt x.i (base g (.dither (seeds g x c) x.rid salt x.i c))
def mark (l : Label) (i j : Party G) (v : Dig) : Mark :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then base g (.keyed (K.1 (pairOf i j)) (.mark l i j v)) else g (.inl (.mark l i j v))
def echo (i j : Party G) (v : Dig) (e : Tagged) : Mac :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then base g (.keyed (K.1 (pairOf i j)) (.echo i j v e)) else g (.inl (.echo i j v e))
def sum (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : Mark := total ((others S i).map fun j => mark g K l j i v)
/-- Answers to the inner steps: oracles, the streams κ, the tags τ, and the tests ok. -/
def answers (o : Oracles) (κ : Party G → PairStreams × PairStreams) (τ : Party G → Vals → Mac) (ok : Party G → Vals → Mac → Bool) :
    (x : Need G) → x.Ans
  | .ora z => o z | .stream _ j out => if out then (κ j).1 else (κ j).2 | .tag _ j _ _ e => τ j e | .check _ j _ _ e y => ok j e y
/-- True streams, and all tests pass. -/
def calm (i : Party G) (rid : Dig) : (x : Need G) → x.Ans := answers (ora g) (streams g K i rid) (fun _ _ => 0) fun _ _ _ => true
/-- The replies from round 2 on with their private parts, newest first. -/
abbrev Hist (G : Setup) := List (Broadcast G × (Bool → Party G → Vals))
variable (D) (recs : Shares G) (t : Task G) (x : Sown G)
def coinsAt (H : Hist G) (r : Broadcast G) : Sessions.Coins G := if H = [] ∧ x.i ∈ t.rounders then fun _ => dithers g x r.sid else 0
/-- The answer and the memory of party x.i after the replies H. A reply that names a request ends the batch. -/
def batchAt : Hist G → Out G × Memory G
  | [] => Hop.eval (calm g K x.i x.rid) (Sessions.step (V := V) D.level x.i (mine recs x.i) 0 {} 0 (.inl (.other (.task t))))
  | e :: H => if e.1.request.1 ≠ [] then ((.quiet, 0), {}) else Hop.eval (calm g K x.i x.rid) (Sessions.step (V := V) D.level x.i (mine recs x.i) (coinsAt g t x H e.1) (batchAt H).2 0 (.inr (.reply e.1 e.2 0)))
def msgAt (H : Hist G) : Message G := bodyOf (batchAt D g K recs t x H).1.1
def Sent (H : Hist G) : Prop := ∃ b, (batchAt D g K recs t x H).1.1 = .sent b
/-- The part of the term that the pads with corrupt holders give, and the ready load with the whole term. -/
def owedAt (g : Fix G) (K : Keys G) (t : Task G) (i : Party G) (rid : Dig) (a : Phase G) : Vals := a.result.join.elim 0 fun p =>
  depositShare a.transcript.task i p (Pi.single .pad (known g K i (base g (.hash (.deposit rid (slotted p.maskedKey)))) t.holders))
def armed (g : Fix G) (K : Keys G) (t : Task G) (i : Party G) (rid : Dig) (a : Phase G) : Phase G := { a with
  own := update a.own .part (a.result.join.elim 0 fun p => depositShare a.transcript.task i p (update a.own .pad
    (padOver i t.holders (lined g K i rid) .online + known g K i (base g (.hash (.deposit rid (slotted p.maskedKey)))) t.holders))) }
/-- The message after H, where the last one is the deposit. -/
def wordAt (H : Hist G) : Message G := let m := (batchAt D g K recs t x H).2
  if ready m then (if x.i ∈ t.signers then {} else { sum := (m.phases 0).elim 0 fun a => (armed g K t x.i x.rid a).own .part }) else msgAt D g K recs t x H
def Says (H : Hist G) : Prop := Sent D g K recs t x H ∨ ready (batchAt D g K recs t x H).2
def echoAt (m : Memory G) : Finset (Party G) := if ready m then ∅ else echoOf m
/-- The run whose tags a sealed message carries. The deposit carries none. -/
def faceIn (m : Memory G) : Face G := if ready m then {} else faceOf m 0
/-- The tags of i on the message y and the hash v. -/
def tagsOn (i : Party G) (v : Dig) (f : Face G) (y : Message G) : Party G → Mac :=
  if i ∈ f.echo then fun j => echo g K i j v (D.wire.said f i (y.entry j)) else 0
/-- The values that a tag covers. -/
def back (W : Wire G) : Tagged → Vals | .inl y => W.untagged y | .inr e => e
theorem back_said (W : Wire G) (f j e) : back W (W.said f j e) = e := by unfold Wire.said; split_ifs with c; exacts [c, rfl]
/-- The bytes of the inner message after H, on the hash v. -/
def bytesAt (H : Hist G) (v : Dig) : Bytes := let y := wordAt D g K recs t x H
  ({ t := t, source := x.s, nonce := x.nonce, past := H.map (·.1) } : Proc G).bytes x.i D y (seeds g x)
    (tagsOn D g K x.i v (faceIn (batchAt D g K recs t x H).2) y)
def disclosed : Bytes := disclosure ((places t x.i).map (seeds g x)) ((partners t x.i).map fun j => runKey g K x.i j x.rid)
/-- The load a with the attempts of spent removed from its pool. -/
def spend (spent : ℕ → Prop) (a : Phase G) : Phase G :=
  { a with result := a.result.map (Option.map fun p => { p with image := fun τ => if spent τ then none else p.image τ }) }
/-- The reply that the entries x form in the run b after the step s. -/
def shape (b : Phase G) (s : Outgoing G OutputShares) (x : Party G → Vals) : Broadcast G × (Bool → Party G → Vals) :=
  if s.spread then ({}, fun b => if b then 0 else x) else if s.lists then ({ list := x, aux := (D.wire.listed (faceAt b) x).map (·.val) }, 0) else ({}, 0)
theorem formed_eq {b : Phase G} {s} (hd : b.log.head? = some s) (x) : formed D (faceAt b) x = shape D b s.1 x := by
  have : (faceAt b).spread = s.1.spread ∧ (faceAt b).lists = s.1.lists := by simp only [faceAt, hd, and_self]
  rw [formed, shape, this.1, this.2]
/-- The online phase on ts and msg from the ended load a, after the entries X, newest first. -/
def phaseAt (o : Oracles) (t : Task G) (a : Phase G) (ts : List ℕ) (msg : Bytes) : List (Party G → Vals) → Out G × Phase G
  | [] => Hop.eval (answers o 0 (fun _ _ => 0) fun _ _ _ => true) (proceed t
      ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
      (a.result.join.elim .fail fun pool => (fun _ => none) <$> signing a.transcript.task a.party pool ts msg))
  | e :: X => let b := (phaseAt o t a ts msg X).2
      let y := b.log.head?.elim ({}, 0) fun s => shape D b s.1 e
      let r := Hop.eval (answers o 0 (fun _ _ => 0) fun _ _ _ => true) (replyAfter t ⟨none, fun _ => some b⟩ 1 b y.1 y.2 0)
      (r.1, (r.2.phases 1).getD b)
/-- The common parts of these replies. -/
def commons (o : Oracles) (t : Task G) (a : Phase G) (ts : List ℕ) (msg : Bytes) : List (Party G → Vals) → List (Broadcast G)
  | [] => []
  | e :: X => ((phaseAt D o t a ts msg X).2.log.head?.elim {} fun s => (shape D (phaseAt D o t a ts msg X).2 s.1 e).1) :: commons o t a ts msg X
/-- The four-round phase on ts and msg from the ended load a, once it has sent its message after the sums Y, newest first. -/
def quickAt (o : Oracles) (a : Phase G) (ts : List ℕ) (msg : Bytes) : List Vals → Option (Phase G)
  | [] => a.result.join.bind fun p => match Hop.eval o (Sessions.asked ((fun _ => none) <$> fastSigning a.transcript.task a.party p ts msg)) with
    | .send f k => some ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [(f, {})], some k, none⟩
    | _ => none
  | y :: Y => (quickAt o a ts msg Y).bind fun b => b.wait.bind fun k => match Hop.eval o (Sessions.asked (k { sum := y } 0)) with
    | .send f k' => some { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := some k', log := (f, {}) :: b.log }
    | _ => none
def stepOf (b : Phase G) : Step := b.log.head?.elim .other (·.1.step)
/-- The last message of b before its pad. -/
def bodyAt (b : Phase G) : Vals := b.log.head?.elim 0 fun f => (f.1.body (additiveShares b.transcript.task b.party b.own)).sum
def maskedOf (a : Phase G) : ℕ → Moulin.Fp := a.result.join.elim 0 (·.maskedKey)
def lastOf (m : Memory G) (k : ℕ) : Option (Finset (Party G) × Bool × Bool × Message G) := match m.phases k, m.batch with
  | some a, _ => a.log.head?.map fun y => (y.1.echo, y.1.lists, y.1.spread, y.2)
  | none, some a => if k = 0 then a.log.head?.map fun y => (y.1.echo, y.1.lists, y.1.spread, y.2) else none
  | none, none => none

/-! ## Hashes tie a party to its history -/
variable {D}
inductive Tied (seen : Seen G) (t : Task G) (x : Sown G) : Dig → Hist G → Prop
  | first (nonces : Nonces G) list : nonces x.i = x.nonce → (.inr (x.i, x.s), x.nonce) ∈ seen → (.inl (.rid t nonces), x.rid) ∈ seen →
      (.inl (.view x.rid {} list), x.th) ∈ seen → Tied seen t x x.th []
  | next {v H} r h tags sum own (list : Listing G) v' : Tied seen t x v H → (.inl (.part h tags ⟨sum, some v, x.i, own⟩), list x.i) ∈ seen → (.inl (.view v r list), v') ∈ seen →
      Tied seen t x v' ((r, h) :: H)
/-- The hash v of an online phase that starts at v₀ follows from the common parts l. -/
inductive Led (seen : Seen G) (v₀ : Dig) : Dig → List (Broadcast G) → Prop
  | first : Led seen v₀ v₀ []
  | next {v l} r v' : Led seen v₀ v l → (.inl (.next v r), v') ∈ seen → Led seen v₀ v' (r :: l)
/-- The context v of a four-round phase that starts at v₀ follows from the sums Y. -/
inductive Summed (seen : Seen G) (v₀ : Dig) : Dig → List Vals → Prop
  | first : Summed seen v₀ v₀ []
  | next {v Y z} step masked y v' : Summed seen v₀ v Y → (.inl (.context v step masked y z), v') ∈ seen → Summed seen v₀ v' (y :: Y)
abbrev Apart (seen : Seen G) : Prop := Heard.Apart seen
/-- The log holds the values of the table. -/
def True' (seen : Seen G) : Prop := ∀ a ∈ seen, a.2 = a.1.elim (fun x => base g (.hash x.raw)) fun y => g (.inl (.nonce y.1 y.2))
/-- u is the hash before v. -/
def Before (seen : Seen G) (u v : Dig) : Prop := ∃ r list, (.inl (.view u r list), v) ∈ seen

/-! ## A shadow -/
/-- The run a' follows the same steps as a, and its last step is the same. -/
structure Like {H O Q β : Type} {R : Q → Type} (a a' : Run G H O Q R β) : Prop where
  (party : a'.party = a.party) (transcript : a'.transcript = a.transcript) (wait : a'.wait = a.wait) (result : a'.result = a.result)
  (head : a'.log.head?.map (·.1) = a.log.head?.map (·.1)) (len : a'.log.length = a.log.length)
structure Shade (m m' : Memory G) : Prop where
  batch : m.batch = none ∧ m'.batch = none ∨ ∃ a a', m.batch = some a ∧ m'.batch = some a' ∧ Like a a' ∧ a'.own.received = a.own.received
  phases : ∀ k, m.phases k = none ∧ m'.phases k = none ∨ ∃ a a', m.phases k = some a ∧ m'.phases k = some a' ∧ Like a a'
/-- The two processes differ in secrets alone. -/
def Shadow (a a' : Proc G) : Prop := a' = { a with memory := a'.memory, quick := a'.quick } ∧ Shade a.memory a'.memory ∧
  ∀ k, (a'.quick k).isSome = (a.quick k).isSome

/-! ## The runs of the game -/
def rooted (r₁ : Broadcast G) (d : Transcript G) : Transcript G := ⟨d.task, d.past.dropLast ++ [r₁]⟩
def firstReply (root : Root G) (rid : Dig) : Broadcast G := { nonces := root, sid := rid }
def sidOf (t : Task G) (root : Root G) (rid : Dig) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (root j) else none, rid)
/-- The same outputs, but for the pad and the term of the deposit. -/
def Same (o o' : OutputShares) : Prop := ∀ x, x ≠ .pad → x ≠ .part → o' x = o x
/-- The run a' of the game after the commit point holds what a holds. -/
structure Late (r₁ : Broadcast G) (a : Phase G) (a' : OnlineRun G) : Prop where
  (seat : a'.party = a.party) (dg : a'.transcript = rooted r₁ a.transcript) (own : Same a.own a'.own.2) (head : a'.log.head? = a.log.head?)
  (wait : a'.wait = a.wait) (kept : a'.result.join = a.result.join)
/-- The runs p of the game hold the memory m of a batch of t, less the spent attempts, with the streams κ and their pad. -/
def Mirror (z : GameState G) (r₁ : Broadcast G) (t : Task G) (κ : Party G → PairStreams × PairStreams) (spent : ℕ → Prop) (p : Base G) (m : Memory G) : Prop :=
  match m.phases 0, m.batch with
  | none, some a => p.load = none ∧ ∃ a' ∈ z.1.runs[p.no]?, a'.party = a.party ∧ a'.transcript = rooted r₁ a.transcript ∧
      a'.log.head? = a.log.head? ∧ a'.wait = a.wait ∧ z.1.own a' = { a.own with streams := κ } ∧ (a'.transcript.sid.bind (z.1.tables.lookup ·)).isSome
  | some a, _ => ∃ c ∈ p.load, ∃ a' ∈ z.2.runs[c]?, Late r₁ (spend spent a) a' ∧ a'.own.2 .pad = padOver a.party t.holders κ .online ∧
      ∀ pool ∈ a.result.join, a'.own.2 .part = depositShare a.transcript.task a.party pool a'.own.2 ∧ p.term = if a.party ∈ t.signers then 0 else a'.own.2 .part
  | none, none => False
/-- The transcript under which the game logs the tags of the last message in m, and whether it lies after the commit point. -/
def tagAt (z : GameState G) (r₁ : Broadcast G) (m : Memory G) (j : Party G) (y : Message G) : Prop := match m.phases 0, m.batch with
  | some a, _ => (j, rooted r₁ a.transcript, y.entry) ∈ z.2.tags
  | none, some a => (j, rooted r₁ a.transcript, y.entry) ∈ z.1.tags
  | none, none => False
/-- Run n of the game waits where the four-round run b waits, with the term less d, and its last padded message is y. -/
def Waits (z : GameState G) (r₁ : Broadcast G) (b : Phase G) (n : ℕ) (d y : Vals) : Prop := ∃ a' ∈ z.2.runs[n]?, a'.party = b.party ∧
  a'.transcript = rooted r₁ b.transcript ∧ Same b.own a'.own.2 ∧ b.own .part = a'.own.2 .part + d ∧
  (∃ k ∈ z.2.fast.waits.lookup n, b.wait = some fun r l => (fun _ => none) <$> k r l) ∧ z.2.fast.marks.lookup (b.party, a'.transcript) = some y
end MoulinHelped.Sealed.OnBytes.Core
