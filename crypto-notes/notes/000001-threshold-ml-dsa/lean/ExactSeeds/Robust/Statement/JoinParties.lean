import ExactSeeds.Robust.Statement.JoinSetup
/-! # The robust signer with batches in rounds and runs on points

`N = 3f + 1` holders share a key of ML-DSA-65. The adversary corrupts a set `C` of at most `f` of them at the start, and runs the coordinator and
the network. Honest parties draw salts, form names and run batches with tallies, locks and openings. A party that becomes ready keeps
its points, the name, the replies and the last digest of the batch, and in the same act it closes the attempts and drops the parts that
give no output. Requests name attempts and gates by last digest and index. Runs, tallies and audits work on the party's own points, with
masks and blinds under labels that hold the name of the batch. A party refuses a request if the run may read a sharing that it does not
hold (L2). It proves an account on its own points, and forms statement and summary from the descriptions of its wires. Each holder answers
a summary from its seeds and its points of the key alone. Each party keeps its own memory and numbers its batches itself.

**What stays ideal.**
* One key with the standard's distribution, held in all slots. The adversary names the points of a set `C⁺` of `f` holders that holds `C`.
* Streams stand in place of seeds, the keys `k_B` and a PRF. The adversary names all known streams once, with one table for each program of
  a batch. Hidden streams are uniform, and only honest code reads them. Signatures on summaries are ideal.
* Batches, their tallies and locks, runs and accounts call random oracles apart from each other and from `H`, with classical calls.
* Salts are uniform, and no memory is copied or rolled back.

**Departures from `proofs/exact-robust.md`.** Those in the headers of `RobustTools/Statement/{Batches, BatchSimulator}`, `SlotBatch/Statement/Design` and
`Robust/Statement/Parties` stand, but for these: masks and blinds of runs stand under the name of their batch, the last digest comes from the chain of the batch, parties test (L2), a
summary reads descriptions, and the rules on items, fails and restarts guard batches and openings. From `Robust/Statement/Protocol` only the
rules on items, runs and audits are used. Rule (L2) of `proofs/exact-on-slots.md` also lets a party stop at the round that needs a sharing, which is not modelled. Items
are named without slots, and requests name whole digests. The last digest is the one on which a party commits, where the specification also
chains over commit and reveal. The known masks, blinds and words of runs and the masks of accounts are one table for all requests and
statements, so their offsets must not depend on the request, as they do in the specification. The batch has a form that the specification
does not have: no leaders, no turns of dealers, and all columns of a family entered together. A batch packs places only on all slots and among all holders. An opening shows what a party
holds of the batch as the header of `RobustTools/Statement/Batches` lists it, in place of the claims of section 3. Accounts on rounds of batches, key disputes
and signed values are left out. A party
may open a batch, and show its pads and its entry, also after it has given the batch up or has restarted. Erased wires stay in a party's
books, and only accounts and the game read them. A message counts as signed once `2f + 1 - |C ∩ O|` honest members of `O` have started one
request on it, under any layouts. A pair counts as given once an honest party has entered Release in a run that all honest online parties
have started, with the response that their points fix. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common
open SeedEngine (Sets)
open RobustTools (Extra Checks veil wordPiece)
open Shares (Rg Wire)
open Engine (Mem Sight Seen front memory wires cells Capped)
open Protocol (Item topsIn)
open scoped BigOperators

/-- The code of runs takes a rule for ideal batches as a parameter. The parties here read none. -/
def noRule : Rule := ⟨Unit, Unit, fun _ _ => pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)

/-! ## The memory of a party -/

/-- A batch that a party has joined: the input, the number of its salt, the name, the request, the replies that it has taken, and its result. -/
structure Book where (x : J.E.Name) (run : ℕ) (rid : J.E.Dg) (req : BatchReq Γ.N) (said : List J.E.Msg) (out : Option J.E.Result)
/-- What a party keeps of runs, audits and accounts, as in `Engine.Mem`. -/
structure Notes where
  (tasks : Bool → List (Option G.Sight)) (ended : List (Refusal Γ × G.Dg × G.Seen)) (trail : List G.Said)
  (proved : G.Dg → Option (Option G.accounts.Talk)) (signed : G.Dg → Prop)
/-- The number of salts drawn, the batches, the state of items and runs, and these notes. -/
structure Party where (salts : ℕ) (books : List J.Book) (mind : Local Γ) (notes : Notes (G := G))
variable {J}
def Notes.start : Notes (G := G) := ⟨fun _ => [], [], [], fun _ => none, ⊥⟩
/-- The number of a batch on which the party is ready, from its name or from its last digest. -/
def byName (books : List J.Book) (rid : J.E.Dg) : Option ℕ := books.findIdx? fun B => B.rid = rid ∧ B.out ≠ none
def byDigest (books : List J.Book) (g : G.Dg) : Option ℕ := books.findIdx? fun B => B.out.map (J.digest ·.digest) = some g
/-- An item or attempt, from the last digest of its batch and its index. -/
def item (books : List J.Book) (x : G.Dg × ℕ) : Option Name := (·, x.2) <$> byDigest books x.1
/-- The request for a run in the party's own numbers. -/
def own (books : List J.Book) (r : G.Named) : Option (Request Γ) := do
  let find (x : G.Tag) := item books (x.1, x.2.val)
  pure ⟨r.msg, r.O, ← r.attempts.mapM find, ← r.gates.mapM find, r.slot, r.gateSlot⟩
/-- What the order of acts of a run reads. -/
def mem {ρ : Rule} (books : List J.Book) (n : Notes (G := G)) : G.Mem ρ :=
  { Mem.start G ρ with
    reqs := books.map (·.req), digest := fun b => books[b]?.bind (·.out.map (J.digest ·.digest)), tasks := fun au _ => n.tasks au
    ended := fun _ => n.ended, trail := fun _ => n.trail }
/-- The notes after an act of party `i`. -/
def Notes.after {ρ : Rule} (n : Notes (G := G)) (i : G.H) (m : G.Mem ρ) : Notes (G := G) :=
  { n with tasks := (m.tasks · i), ended := m.ended i, trail := m.trail i }
/-- The points of the party: on the key, and on the sharings of the batches on which it is ready. -/
def points (books : List J.Book) (key : G.Wires) : G.Wires := fun c w =>
  match Shares.Wire.batch c w with
  | none => key c w
  | some b => (books[b]?.bind (·.out)).elim 0 fun o => J.spread (fun s x => (o.held s x).elim 0 (·.point)) c w
/-- The party holds each sharing that a run on the request `x` with the layouts `l` may read. -/
def Admits (books : List J.Book) (x : Request Γ) (l : List G.Lay) : Prop :=
  ∀ c w t, Needs x ((mem (ρ := noRule) books Notes.start).first x l (Classical.arbitrary _)) c w t →
    ∃ b ∈ Shares.Wire.batch c w, ∃ B ∈ books[b]?, ∃ o ∈ B.out, ∃ y ∈ J.address c w, o.held (ring c) (y, J.slot t) ≠ none
/-- The label of an attempt with the last digest `g`: the name of its batch. -/
def label (books : List J.Book) (g : G.Dg) : G.Dg := ((byDigest books g).bind (books[·]?)).elim g (J.digest ·.rid)
def labelled (books : List J.Book) (t : G.Streams) : G.Streams :=
  { t with mask := fun x => t.mask (label books x.1, x.2), blind := fun x => t.blind ((label books x.1.1, x.1.2), x.2) }
/-- The point on a sharing of an output, from its description and its public term. -/
def Book.described (B : J.Book) (h : J.Hold) (c : Rg) (w : Wire c) (t : G.Sl) : G.P c := Option.getD (dflt := 0) do
  let _ ← B.out
  let P := (← J.X.parse B.x).prog
  let u ← P.out (ring c) (← J.address c w, J.slot t)
  let e := P.replies (B.said.map (⟨·, 0, 0, 0⟩))
  pure (h.small c ((G.slots c).a t, fun U z => J.into c (u.wire.piece (J.sets U) ((z.1 P).src B.rid (J.sets U)) (fun _ _ => none) e)) +
    J.into c (u.wire.const e))
/-- The store of a holder, read from descriptions as the books of a prover give them. Words are described at the point of their sender. -/
def unfold (books : List J.Book) (h : J.Hold) : G.Store where
  wire c w t := match Shares.Wire.batch c w with
    | none => h.key c w t
    | some b => books[b]?.elim 0 (·.described h c w t)
  mask x
    | .plain c y, s => h.small c ((G.slots c).a s, fun U z => G.up c (z.2.2.mask (label books x.1, x.2) U (.plain c y)))
    | .level au c n m, s => h.whole c ((G.slotsK c).a s, fun U z => z.2.2.mask (label books x.1, x.2) U (.level au c n m))
    | .opened au c n, s => h.whole c ((G.slotsK c).a s, fun U z => z.2.2.mask (label books x.1, x.2) U (.opened au c n))
  blind x c i s := h.whole c ((G.slotsK c).a s, fun U z => z.2.2.blind ((label books x.1.1, x.1.2), x.2) c i U)
  word r g c e P σ j := match e with
    | .level n m => h.whole c ((G.ptsK c).x j, fun U z => wordPiece (G.slotsK c) P σ (z.2.2.word r g c (.level n m)) j U)
    | .opened s => h.whole c ((G.ptsK c).x j, fun U z => wordPiece (G.slotsK c) P σ (z.2.2.word r g c (.opened s)) j U)
    | .packed n => h.small c ((G.pts c).x j, fun U z => wordPiece (G.slots c) P σ (z.2.2.word r g c (.packed n)) j U)
    | .summed n => h.small c ((G.pts c).x j, fun U z => wordPiece (G.slots c) P σ (z.2.2.word r g c (.summed n)) j U)
    | .bare y => h.small c ((G.pts c).x j, fun U z => wordPiece (G.slots c) P σ (z.2.2.word r g c (.bare y)) j U)
  tally g c P j := h.whole c ((G.ptsK c).x j, fun U z => wordPiece (G.slotsK c) P {0} (z.2.2.tally g c) j U)
/-- An account of party `j` on the items `l`, where `prove` gives the message. It ends with the message and the new notes, or with a refusal. -/
def account {Q : Type} {R : Q → Type} (oracle : (z : J.Hash) → Prog Q R z.Ans) (pk : Online.Key) (books : List J.Book) (n : Notes (G := G))
    (j : G.H) (l : G.Items ℕ) (prove : G.Dg → G.accounts.Statement → Prog Q R (Option G.accounts.Talk)) :
    Prog Q R (Option (Option G.accounts.Talk) × Notes (G := G)) :=
  let m : G.Mem noRule := mem books n
  let S := m.claim pk.1.2 pk.2 j l
  if n.trail ≠ [] ∧ (∀ c, ∀ y ∈ l c, m.Has pk.2 j c y) ∧ Capped S then do
    let st : G.Dg ← oracle (.claim j (fun c => (l c).filterMap fun y => n.trail[y.1]?.map (·.u.g, y.2)) fun c => pullClaim (unfold books) (S c))
    match n.proved st with
    | some t => pure (some t, n)
    | none => do
      let t ← prove st S
      let n := { n with proved := update n.proved st (some t) }
      match t with
      | some t' => do
        let sm : G.Dg ← oracle (.summary ⟨j, st, fun c v => Checks.delta S t' c (unfold books v.1, Engine.masks j st S c v.2)⟩)
        pure (some t, { n with signed := update n.signed sm True })
      | none => pure (some t, n)
  else pure (none, n)

/-! ## The acts of honest parties -/

variable (J)
/-- What the adversary asks. A party's batches, runs and audits are counted from 0. `fail` lets a party give up a batch. -/
inductive Ask
  | fix (table : J.E.Program → J.E.Table) (marks : J.extra.Marks) (streams : G.Streams) (key : G.H → G.Wires)
  | draw (i : G.H)
  | start (i : G.H) (x : J.E.Name)
  | root (i : G.H) (b : ℕ) (g : J.E.Dg)
  | list (i : G.H) (b : ℕ) (l : J.E.H → J.extra.tallies.Entry × J.extra.Salt)
  | round (i : G.H) (b : ℕ) (e : J.E.Str)
  | ready (i : G.H) (b : ℕ) (pre : J.E.H → J.extra.Seed)
  | opens (i : G.H) (b : ℕ)
  | pads (i : G.H) (b r : ℕ)
  | entry (i : G.H) (b : ℕ)
  | fail (i : G.H) (b : ℕ)
  | approve (i : G.H) (msg : Bytes)
  | run (i : G.H) (r : G.Named)
  | audit (i : G.H) (l : List (G.Dg × ℕ))
  | reply (i : G.H) (au : Bool) (n : ℕ) (e : G.Msg) (root : Option G.Dg) (list : Option (G.H → G.Shown))
  | account (j : G.H) (l : G.Items ℕ)
  | answer (l : G.H) (x : J.Summary)
  | closeRun (i : G.H) (n : ℕ)
  | closeAttempt (i : G.H) (x : G.Dg × ℕ)
  | drop (i : G.H) (k : Item) (x : G.Dg × ℕ)
  | restart (i : G.H)
/-- What an ask shows. -/
inductive Answer
  | refused | done | stopped | batch (a : J.extra.Answer) | sent (m : G.Packet) (h : Option G.Dg) | revealed (m : G.Shown)
  | proved (t : Option G.accounts.Talk) | value (y : (c : Rg) → G.K c)
/-- An answer of the code of runs. -/
def Answer.of {ρ : Rule} : G.Answer ρ → J.Answer
  | .plain .done => .done | .stopped => .stopped | .sent m h => .sent m h | .revealed m => .revealed m | _ => .refused
/-- The known streams of runs with the points of `C⁺` on the key, the parties, and the seats of the tallies of runs. -/
structure State where (known : Option (G.Streams × (G.H → G.Wires))) (party : G.H → J.Party) (tally : G.tallies.State)
def State.start : J.State := ⟨none, fun i => ⟨0, [], (Robust.State.start ()).party i, Notes.start⟩, .start _⟩
/-- The calls of the adversary: the oracles of batches, of their tallies and locks, of runs and of accounts, and asks. -/
abbrev Calls := ((J.E.Hash ⊕ J.extra.Hash) ⊕ G.Hash ⊕ J.Hash) ⊕ J.Ask
abbrev Answers : J.Calls → Type :=
  Two (Two (Two (SeedEngine.Setting.Hash.Ans J.E) fun _ => J.E.Dg) (Two Engine.Hash.Ans Hash.Ans)) fun _ => J.Answer
/-- The streams of batches, which only an answer on a summary reads. -/
abbrev Tables := (J.E.Program → J.E.Table) × J.extra.Marks
/-- Honest code calls the batches, reads their streams, or calls the oracles of runs and accounts. -/
abbrev Inner := (J.extra.Call ⊕ Unit) ⊕ G.Hash ⊕ J.Hash
abbrev Told : J.Inner → Type := Two (Two (Extra.Call.Ans J.extra) fun _ => J.Tables) (Two Engine.Hash.Ans Hash.Ans)
abbrev Code := Prog J.Inner J.Told
variable {J}
def engine (c : J.extra.Call) : J.Code (Extra.Call.Ans J.extra c) := call (R := J.Told) (.inl (.inl c))
def tables : J.Code J.Tables := call (R := J.Told) (.inl (.inr ()))
def oracle (z : G.Hash) : J.Code z.Ans := call (R := J.Told) (.inr (.inl z))
def oracle' (z : J.Hash) : J.Code z.Ans := call (R := J.Told) (.inr (.inr z))
/-- The books after a reply that the party has taken. -/
def Book.hears (B : J.Book) (e : J.E.Str) : J.extra.Answer → J.Book
  | .round .. | .commit _ => Option.getD (dflt := B) do
    let P := (← J.X.parse B.x).prog
    pure { B with said := B.said ++ [P.keep (B.said.length + 1) (← J.X.read P (B.said.length + 1) e)] }
  | _ => B

section Host
variable (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (streams : J.State → G.H → G.Streams)
/-- The rules on items and runs, on a state that holds the requests and the memory of party `i` alone. What they note for the game over ideal
batches is dropped, so of the key they read `t` only. -/
def rules (i : G.H) (reqs : List (BatchReq Γ.N)) (x : Robust.Ask Γ noRule) (p : Local Γ) : J.Code (Robust.Answer noRule × Local Γ) :=
  (fun y => (y.1, y.2.party i)) <$> memory (G := G) noRule 0 (fun z => pure (H z)) a s x
    { Robust.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p }
/-- The points of holder `i` on the key. They follow from the key and the named points of `C⁺`. -/
def State.key (st : J.State) (i : G.H) : G.Wires := fun c w =>
  if Shares.Wire.batch c w = none then wires (Shares.Wire.value a.2 s (Held.empty noRule)) (st.known.elim 0 (·.2)) i c w else 0
/-- The store of party `i`. -/
def State.store (st : J.State) (i : G.H) : G.Store := Engine.store (points (st.party i).books (st.key a s i)) (streams st i) i
/-- What party `i` computes in a run or an audit, from its own store. -/
def side (st : J.State) (i : G.H) : G.Side noRule J.Inner J.Told (Local Γ × G.tallies.State) :=
  let h := st.store a s streams i
  let code {α : Type} (p : G.tallies.Code α) : J.Code α := p.via fun z => oracle (.tally z)
  { rules y x := (fun r => (r.1, r.2, x.2)) <$> rules H a s i ((st.party i).books.map (·.req)) y x.1
    sends _ _ u _ x := pure (u.message a.2 (image a.2 s) i h, x)
    commits _ _ u y x := if x.2.Open u.g i (u.frame y) then
      (fun r => (r.1, x.1, r.2)) <$> code (x.2.commitTo u.g i (u.frame y) (u.entry a.2 y i h)) else pure (none, x)
    reveals _ g root x := pure ((x.2.reveal g i root).1, x.1, (x.2.reveal g i root).2)
    passes _ g E x := (fun r => (r.1, x.1, r.2)) <$> code (x.2.test g False i E)
    proves _ _ _ _ x := pure (none, x)
    answers _ _ _ _ x := pure (0, x) }
def State.put (st : J.State) (i : G.H) (p : J.Party) : J.State := { st with party := update st.party i p }
/-- Party `i` takes an ask by the order of acts of runs. -/
def acts (st : J.State) (i : G.H) (x : G.Ask noRule) : J.Code (J.Answer × J.State) :=
  let p := st.party i
  (fun y => (.of J y.1, { st.put i { p with mind := y.2.2.1, notes := p.notes.after i y.2.1 } with tally := y.2.2.2 })) <$>
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s) (side H a s streams st i)
      (.inr x) (mem p.books p.notes, p.mind, st.tally)
/-- Party `i` ends its batch `b`, ready with a result or with none. -/
def ends (st : J.State) (i : G.H) (b : ℕ) (B : J.Book) (out : Option J.E.Result) : J.Code J.State := do
  let p := st.party i
  let steps := .verdict i b out.isSome :: out.elim [] fun o => unused i b B.req (J.gives B.x o.shown)
  let mind ← steps.foldlM (fun m x => Prod.snd <$> rules H a s i (p.books.map (·.req)) x m) p.mind
  pure (st.put i { p with mind := mind, books := p.books.set b { B with out := out } })
/-- The honest parties. `streams` gives the streams that a party reads in runs, and `hid` the hidden streams for accounts and answers. -/
def host : (x : J.Calls) → J.State → J.Code (J.Answers x × J.State)
  | .inl (.inl z), st => (·, st) <$> engine (.inl z)
  | .inl (.inr (.inl z)), st => (·, st) <$> oracle z
  | .inl (.inr (.inr z)), st => (·, st) <$> oracle' z
  | .inr ask, st =>
    let no : J.Code (J.Answer × J.State) := pure (.refused, st)
    let waits (i : G.H) (b : ℕ) := (st.party i).mind.joined b = some true
    let book (i : G.H) (b : ℕ) (k : J.Book → J.Code (J.Answer × J.State)) := (st.party i).books[b]?.elim no k
    let waiting (i : G.H) (b : ℕ) (k : J.Book → J.Code (J.Answer × J.State)) := if waits i b then book i b k else no
    let goes (i : G.H) (b : ℕ) (B B' : J.Book) : J.extra.Answer → J.Code (J.Answer × J.State)
      | .stop => (.batch .stop, ·) <$> ends H a s st i b B none
      | y => pure (.batch y, st.put i { st.party i with books := (st.party i).books.set b B' })
    let t := hid.mix (st.known.elim hid (·.1))
    match ask with
    | .fix table marks known key =>
      if st.known = none then (fun _ => (.done, { st with known := some (known, key) })) <$> engine (.inr (.fix table marks)) else no
    | .draw i => do
      match ← engine (.inr (.draw (J.holder i))) with
      | .salt (some g) => pure (.batch (.salt (some g)), st.put i { st.party i with salts := (st.party i).salts + 1 })
      | _ => no
    | .start i x =>
      let p := st.party i
      (J.request x p.books.length (byName p.books)).elim no fun r => do
        match ← rules H a s i (p.books.map (·.req) ++ [r]) (.join i p.books.length) p.mind with
        | (.done, mind) =>
          match ← engine (.inr (.start (J.holder i) x ())) with
          | .started rid h =>
            pure (.batch (.started rid h), st.put i { p with mind := mind, books := p.books ++ [⟨x, p.salts, rid, r, [], none⟩] })
          | _ => no
        | _ => no
    | .root i b g => waiting i b fun B => engine (.inr (.root (J.holder i) B.run g)) >>= goes i b B B
    | .list i b l => waiting i b fun B => engine (.inr (.list (J.holder i) B.run l)) >>= goes i b B B
    | .round i b e => waiting i b fun B => do
      let y ← engine (.inr (.reply (J.holder i) B.run e))
      goes i b B (B.hears e y) y
    | .ready i b pre => waiting i b fun B => do
      match ← engine (.inr (.ready (J.holder i) B.run pre)) with
      | .done => do
        match ← engine (.inr (.result (J.holder i) B.run)) with
        | .result out => (if out.isSome then .done else .stopped, ·) <$> ends H a s st i b B out
        | _ => no
      | _ => no
    | .opens i b => book i b fun B => do
      match ← engine (.inr (.open (J.holder i) B.run)) with
      | .opened o => (.batch (.opened o), ·) <$> if waits i b then ends H a s st i b B none else pure st
      | _ => no
    | .pads i b r => book i b fun B => (.batch ·, st) <$> engine (.inr (.pads (J.holder i) B.run r))
    | .entry i b => book i b fun B => (.batch ·, st) <$> engine (.inr (.entry (J.holder i) B.run))
    | .fail i b => waiting i b fun B => (.stopped, ·) <$> ends H a s st i b B none
    | .approve i msg => acts H a s streams st i (.plain (.approve i msg))
    | .run i r => (own (st.party i).books r).elim no fun x =>
      if Admits (st.party i).books x r.lays then acts H a s streams st i (.start i x r.lays) else no
    | .audit i l => (l.mapM (item (st.party i).books)).elim no fun l => acts H a s streams st i (.audit i l)
    | .reply i au n e root list => acts H a s streams st i (.reply i au n e root list)
    | .account j l =>
      let p := st.party j
      (fun y => (y.1.elim .refused .proved, st.put j { p with notes := y.2 })) <$>
        account oracle' (a, image a.2 s) p.books p.notes j l fun g S => Checks.prove S (fun r g e => oracle' (.fold r g e))
          (fun c => (st.store a s streams j, Engine.masks j g S c (cells t j c))) g
    | .answer l y => if st.known ≠ none ∧ l ∉ G.corrupt ∧ y.Admitted then do
        let sm : G.Dg ← oracle' (.summary y)
        if y.j ∈ G.corrupt ∨ (st.party y.j).notes.signed sm then do
          let z ← tables
          pure (.value fun c => y.Δ c (hold (st.key a s l) (z.1, z.2, t) l, cells t l c) +
            veil (G.ptsK c) ((G.slotsK c).a 0) y.j (t.veil y.j sm c) l, st)
        else no
      else no
    | .closeRun i n => acts H a s streams st i (.plain (.closeRun i n))
    | .closeAttempt i x => (item (st.party i).books x).elim no fun x => acts H a s streams st i (.plain (.closeAttempt i x))
    | .drop i k x => (item (st.party i).books x).elim no fun x => acts H a s streams st i (.plain (.drop i k x))
    | .restart i => acts H a s streams st i (.plain (.restart i))
end Host
end Setup
end ExactSeeds.Robust.Join
