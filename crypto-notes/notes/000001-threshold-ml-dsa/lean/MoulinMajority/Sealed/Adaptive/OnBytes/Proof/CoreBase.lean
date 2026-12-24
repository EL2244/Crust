import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Eight
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Eval
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesRounds
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Nodes
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesSource
import MoulinMajority.Adaptive.Proof.LightReads
import MoulinMajority.Sealed.Adaptive.Proof.Inner.All
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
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
abbrev lefts (i : Party G) (p : Steps G α) (s : Mid G) : α × Mid G := runs g true true i p s
/-- The game at the parties that have fallen so far, with no log of openings. A fall is refused and leaves a mark on the shelf. -/
def hostAt : (x : Call G) → Under G → Low G (x.Ans × Under G)
  | .inl (.move x, o), s => (fun r => (r.1.1, r.2, s.2)) <$> moveAt (lowHooks G) (fed false s.2 o) x s.1
  | .inl (.fall j, _), s => pure (none, s.1, { s.2 with fallen := s.2.fallen ++ [j, j] })
  | .inr x, s => (fun r => (r.1, s.1, r.2)) <$> up (x.under false s.2)
/-- Code of the books over the game. -/
def rights (p : Calls G α) (σ : Under G) : PMF (α × Under G) := fixed g (p.serve hostAt σ)
def acts (p : Deed D α) (b : Books D) (σ : Under G) : PMF ((α × Books D) × Under G) := rights g (p.run b) σ

/-! ## What a party truly holds -/
variable (K : Keys G)
omit K in
def runKey (_ : Keys G) (i j : Party G) (rid : Dig) : Dig := g (.inl (.key rid (pairOf i j)))
def streams (i : Party G) (rid : Dig) (j : Party G) : PairStreams × PairStreams :=
  (base g (.streams (runKey g K i j rid) i j), base g (.streams (runKey g K i j rid) j i))
def seeds (x : Sown G) : Fin 64 → Dig := g (.inl (.seeds x.i x.s x.th))
def dithers (x : Sown G) (salt : Dig) : Fin 64 → Pair := fun c => ditherAt x.i (base g (.dither (seeds g x c) x.rid salt x.i c))
omit K in
def mark (_ : Keys G) (l : Label) (i j : Party G) (v : Dig) : Mark := g (.inl (.mark l i j v))
omit K in
def echo (_ : Keys G) (i j : Party G) (v : Dig) (e : Tagged) : Mac := g (.inl (.echo i j v e))
def sum (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : Mark := total ((others S i).map fun j => mark g K l j i v)
/-- Answers to the inner steps: oracles, the streams κ, the tags τ, and the tests ok. -/
def answers (o : Oracles) (κ : Party G → PairStreams × PairStreams) (τ : Party G → Vals → Mac) (ok : Party G → Vals → Mac → Bool) :
    (x : Need G) → x.Ans
  | .ora z => o z | .stream _ j out => if out then (κ j).1 else (κ j).2 | .tag _ j _ _ e => τ j e | .check _ j _ _ e y => ok j e y
/-- True streams, and all tests pass. -/
def calm (i : Party G) (rid : Dig) : (x : Need G) → x.Ans := answers (ora g) (streams g K i rid) (fun _ _ => 0) fun _ _ _ => true
variable (D) (recs : Shares G) (t : Task G) (x : Sown G)
def coinsAt (H : Hist G) (r : Broadcast G) : Sessions.Coins G := if H = [] ∧ x.i ∈ t.rounders then fun _ => dithers g x r.sid else 0
/-- The answer and the memory of party x.i after the replies H. A reply that names a request ends the batch. -/
def batchAt : Hist G → Out G × Memory G
  | [] => Hop.eval (calm g K x.i x.rid) (Sessions.step (V := V) D.level x.i (mine recs x.i) 0 {} 0 (.inl (.other (.task t))))
  | e :: H => if e.1.request.1 ≠ [] then ((.quiet, 0), {}) else Hop.eval (calm g K x.i x.rid) (Sessions.step (V := V) D.level x.i (mine recs x.i) (coinsAt g t x H e.1) (batchAt H).2 0 (.inr (.reply e.1 e.2 0)))
def msgAt (H : Hist G) : Message G := bodyOf (batchAt D g K recs t x H).1.1
def Sent (H : Hist G) : Prop := ∃ b, (batchAt D g K recs t x H).1.1 = .sent b
/-- The tags of i on the message y and the hash v. -/
def tagsOn (i : Party G) (v : Dig) (f : Face G) (y : Message G) : Party G → Mac :=
  if i ∈ f.echo then fun j => echo g K i j v (D.wire.said f i (y.entry j)) else 0
/-- The values that a tag covers. -/
def back (W : Wire G) : Tagged → Vals | .inl y => W.untagged y | .inr e => e
theorem back_said (W : Wire G) (f j e) : back W (W.said f j e) = e := by unfold Wire.said; split_ifs with c; exacts [c, rfl]
/-- The bytes of the inner message after H, on the hash v. -/
def bytesAt (H : Hist G) (v : Dig) : Bytes := let y := msgAt D g K recs t x H
  ({ t := t, source := x.s, nonce := x.nonce, past := H.map (·.1) } : Proc G).bytes x.i D y (seeds g x)
    (tagsOn D g K x.i v (faceOf (batchAt D g K recs t x H).2 0) y)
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
abbrev Apart (seen : Seen G) : Prop := Heard.Apart seen
/-- The log holds the values of the table. -/
def True' (seen : Seen G) : Prop := ∀ a ∈ seen, a.2 = a.1.elim (fun x => base g (.hash x.raw)) fun y => g (.inl (.nonce y.1 y.2))
/-- u is the hash before v. -/
def Before (seen : Seen G) (u v : Dig) : Prop := ∃ r list, (.inl (.view u r list), v) ∈ seen

/-! ## A shadow -/
/-- The run a' follows the same steps as a, and its last step is the same. -/
structure Like {H O Q β : Type} {R : Q → Type} (a a' : Run G H O Q R β) : Prop where
  (party : a'.party = a.party) (transcript : a'.transcript = a.transcript) (wait : a'.wait = a.wait) (result : a'.result = a.result)
  (head : a'.log.head?.map (·.1) = a.log.head?.map (·.1))
structure Shade (m m' : Memory G) : Prop where
  batch : m.batch = none ∧ m'.batch = none ∨ ∃ a a', m.batch = some a ∧ m'.batch = some a' ∧ Like a a' ∧ a'.own.received = a.own.received
  phases : ∀ k, m.phases k = none ∧ m'.phases k = none ∨ ∃ a a', m.phases k = some a ∧ m'.phases k = some a' ∧ Like a a'
/-- The two processes differ in secrets alone. -/
def Shadow (a a' : Proc G) : Prop := a' = { a with memory := a'.memory } ∧ Shade a.memory a'.memory

/-! ## The runs of the game -/
def rooted (r₁ : Broadcast G) (d : Transcript G) : Transcript G := ⟨d.task, d.past.dropLast ++ [r₁]⟩
def firstReply (root : Root G) (rid : Dig) : Broadcast G := { nonces := root, sid := rid }
/-- The run a' of the game after the commit point holds what a holds. -/
structure Late (r₁ : Broadcast G) (a : Phase G) (a' : OnlineRun G) : Prop where
  (seat : a'.party = a.party) (dg : a'.transcript = rooted r₁ a.transcript) (own : a'.own.2 = a.own) (head : a'.log.head? = a.log.head?)
  (wait : a'.wait = a.wait) (kept : a'.result.join = a.result.join)
/-- The runs p of the game hold the memory m of a batch, less the spent attempts. -/
def Mirror (z : GameState G) (r₁ : Broadcast G) (spent : ℕ → Prop) (p : Base G) (m : Memory G) : Prop := match m.phases 0, m.batch with
  | none, some a => p.load = none ∧ ∃ a' ∈ z.1.runs[p.no]?, a'.party = a.party ∧ a'.transcript = rooted r₁ a.transcript ∧
      a'.log.head? = a.log.head? ∧ a'.wait = a.wait ∧ Light.Near a.transcript.task (z.1.own a') a.own ∧ (a'.transcript.sid.bind (z.1.tables.lookup ·)).isSome
  | some a, _ => ∃ c ∈ p.load, ∃ a' ∈ z.2.runs[c]?, Late r₁ (spend spent a) a'
  | none, none => False
/-- The run of the game with the number no has passed the commit point, and holds what the batch held. -/
def Stayed (w : World G) (r₁ : Broadcast G) (no : ℕ) (b : Option (Batch G)) : Prop := ∀ a ∈ b, ∃ a' ∈ w.runs[no]?, a'.party = a.party ∧
  a'.transcript = rooted r₁ a.transcript ∧ a'.result.isSome ∧ Light.Near a.transcript.task (w.own a') a.own ∧ (a'.transcript.sid.bind (w.tables.lookup ·)).isSome
/-- The mirror, with the run before the commit point. -/
def Twin (z : GameState G) (r₁ : Broadcast G) (spent : ℕ → Prop) (p : Base G) (m : Memory G) : Prop :=
  Mirror z r₁ spent p m ∧ ((m.phases 0).isSome → Stayed z.1 r₁ p.no m.batch)
/-- The transcript under which the game logs the tags of the last message in m, and whether it lies after the commit point. -/
def tagAt (z : GameState G) (r₁ : Broadcast G) (m : Memory G) (j : Party G) (y : Message G) : Prop := match m.phases 0, m.batch with
  | some a, _ => (j, rooted r₁ a.transcript, y.entry) ∈ z.2.tags
  | none, some a => (j, rooted r₁ a.transcript, y.entry) ∈ z.1.tags
  | none, none => False

/-! ## Caps, for each set of parties that may fall, and the shelf -/
/-- The runs of kind k at the least party outside F. -/
abbrev ledBy (F : Finset (Party G)) (k : ℕ) (w : World G) : ℕ := ledAt F k w
/-- The most batches that are led outside any set, if key generations and resharings keep their caps. -/
def leads (w : World G) : ℕ :=
  if ∀ F, ledBy F 0 w ≤ G.maxKeys ∧ ledBy F 2 w ≤ G.maxReshares then univ.sup fun F => ledBy F 1 w else G.maxBatches + 1
/-- The attempts that the replies of a run name. -/
def named (a : OnlineRun G) : ℕ := (a.transcript.past.map (·.request.1.length)).sum
def spentBy (F : Finset (Party G)) (s : State G) : ℕ :=
  ((s.runs.filter fun a => Batched a.transcript.task ∧ @Task.IsLeader (Bad.of F) G a.transcript.task a.party).map named).sum
/-- The most attempts that are named at the least signer outside any set. -/
def spent (s : State G) : ℕ := univ.sup fun F => spentBy F s
/-- The shelf knows the fallen parties F, holds true keys, and has shown each listed key with a fallen end. -/
structure Stocked (g : Fix G) (F : List (Party G)) (u : Shelf G) : Prop where
  (fallen : u.fallen = F) (keys : ∀ y ∈ u.keys, y.2.2 = g (.inl (.key y.1 y.2.1)))
  out : ∀ rid p, u.Listed rid p → p.1 ≤ p.2 → Opened F p → ∃ y ∈ u.keys, (y.1, y.2.1) = (rid, p)
/-- The shelf has shown more true keys, and lists the same. -/
structure Grown (g : Fix G) (u u' : Shelf G) : Prop where
  (fallen : u'.fallen = u.fallen) (listed : u'.listed = u.listed) (sub : u.keys ⊆ u'.keys)
  keys : ∀ y ∈ u'.keys, y ∈ u.keys ∨ y.2.2 = g (.inl (.key y.1 y.2.1))
theorem Grown.refl {g : Fix G} (u : Shelf G) : Grown g u u := ⟨rfl, rfl, List.Subset.refl _, fun _ => .inl⟩
theorem Grown.trans {g : Fix G} {u u' u'' : Shelf G} (h : Grown g u u') (h' : Grown g u' u'') : Grown g u u'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, List.Subset.trans h.3 h'.3, fun y m => (h'.4 y m).elim (h.4 y) .inr⟩
theorem Grown.lists {g : Fix G} {u u' : Shelf G} (h : Grown g u u') {rid p} : u'.Listed rid p ↔ u.Listed rid p := by
  rw [Shelf.Listed, Shelf.Listed, h.listed]
theorem Stocked.grown {g : Fix G} {F} {u u' : Shelf G} (h : Stocked g F u) (h' : Grown g u u') : Stocked g F u' :=
  ⟨h'.1.trans h.1, fun y m => (h'.4 y m).elim (h.2 y) id, fun rid p a b c => let ⟨y, m, e⟩ := h.3 rid p (h'.lists.1 a) b c; ⟨y, h'.3 m, e⟩⟩
/-- The table of a session holds the true streams of its listed pairs. -/
def Tabled (g : Fix G) (u : Shelf G) (z : GameState G) (t : Task G) (root : Root G) (rid : Dig) : Prop :=
  ∀ T ∈ z.1.tables.lookup (sidOf t root rid), ∀ a b, u.Listed rid (pairOf a b) → T a b = base g (.streams (g (.inl (.key rid (pairOf a b)))) a b)
/-- The listed parties under rid are parties of t, and hold all that stand. -/
def Lists (u : Shelf G) (t : Task G) (rid : Dig) : Prop := ∃ S, u.listed.lookup rid = some S ∧ S ⊆ t.parties ∧ t.parties \ G.corrupt ⊆ S
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
