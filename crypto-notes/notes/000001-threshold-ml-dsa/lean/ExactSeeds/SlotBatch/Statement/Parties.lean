import ExactSeeds.SlotBatch.Statement.Setup
/-! # The signer with batches and runs on slots

This is the game of `Joined.Statement.Parties`, whose header describes it and lists what stays ideal. These points are new.
* At a pass a party keeps a point for each sharing that its batch gives out, with the slot in its address. Of the key it holds the
  sharings that the set-up names. The adversary names the points of `C⁺` on each sharing.
* The request for a run names the slots in which it reads its wires. **A party refuses a request if some round of the run, under any of
  its attempts and gates, may read a sharing that the party does not hold** (L2). The file proofs/exact-on-slots.md also lets a party stop at the round that needs
  the sharing, which this code does not model.
* The engine refuses a batch that carries a part from another slot than that of its address (`Prep.Design.Carried`). The rules on items
  name parts without slots, so two sharings of a part count as one, and a batch that names a part for two attempts is refused.
* Places of runs may be packed, and the streams of runs hold covers.

A message counts as signed as in `Joined`, also if the approvers were given different slots for it. A pair counts as given if its response is
the value that the points of the honest online parties fix, on any slots that all of them hold. The departures in the headers of
`Statement.Design` and `SlotRuns.Statement.Parties` hold here too, except that the last digest and the labels of masks and blinds are those of
proofs/exact-on-slots.md, and parties test (L2). -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Rg Wire Engine)
open SlotRuns.Engine (Mem Sight Seen front memory message toward wires)
open Protocol (Local Item challenges topsIn)
open SeedEngine.Setting (Call real)
open scoped BigOperators

/-- The code of runs takes a rule for ideal batches as a parameter. The parties here read none. -/
def noRule : Rule := ⟨Unit, Unit, fun _ _ => pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)

/-! ## The memory of a party -/

/-- A batch that a party has joined: the input, the number of its salt, the name, the request, and what the pass gave. -/
structure Book where (x : J.E.Name) (run : ℕ) (rid : J.E.Dg) (req : BatchReq Γ.N) (out : Option J.E.Result)
/-- The number of salts drawn, the batches, the state of items and runs, and the views of open runs. -/
structure Party where (salts : ℕ) (books : List J.Book) (mind : Local Γ.N) (sights : List (Option (Bool × G.Sight)))
variable {J}
/-- The number of a batch that the party has passed, from its name or from its last digest. -/
def byName (books : List J.Book) (rid : J.E.Dg) : Option ℕ := books.findIdx? fun B => B.rid = rid ∧ B.out ≠ none
def byDigest (books : List J.Book) (g : G.Dg) : Option ℕ := books.findIdx? fun B => B.out.map (J.digest ·.digest) = some g
/-- An item or attempt, from the last digest of its batch and its index. -/
def item (books : List J.Book) (x : G.Dg × ℕ) : Option Name := (·, x.2) <$> byDigest books x.1
/-- The request for a run in the party's own numbers. -/
def own (books : List J.Book) (r : G.Named) : Option (RunReq Γ.N) := do
  let find (x : G.Tag) := item books (x.1, x.2.val)
  pure ⟨r.msg, r.O, r.S, ← r.attempts.mapM find, ← r.gates.mapM find, r.again⟩
/-- What the order of acts of a run reads: requests, last digests and open runs. -/
def Party.mem (p : J.Party) : G.Mem noRule :=
  { Mem.start G noRule with
    reqs := p.books.map (·.req), digest := fun b => p.books[b]?.bind (·.out.map (J.digest ·.digest)), runs := fun _ => p.sights }
/-- The points of the party: on the key, and on the sharings of the batches that it has passed. -/
def points (books : List J.Book) (key : G.Wires) : G.Wires := fun c w =>
  match Wire.batch c w with
  | none => key c w
  | some b => (books[b]?.bind (·.out)).elim 0 fun o => J.spread (fun s x => (o.held s x).elim 0 (·.point)) c w
/-- The party holds the sharing of the wire in the slot `t`. -/
def Holds (books : List J.Book) (c : Rg) (w : Wire c) (t : G.Sl) : Prop :=
  match Wire.batch c w with
  | none => J.keyed c w t
  | some b => ∃ B ∈ books[b]?, ∃ o ∈ B.out, ∃ x ∈ J.address c w, o.held (ring c) (x, J.slot t) ≠ none
/-- The party holds each sharing that a run on the request `x` with the slots `l` may read. -/
def Admits (books : List J.Book) (x : RunReq Γ.N) (l : G.Plan) : Prop :=
  let m : G.Mem noRule := { Mem.start G noRule with reqs := books.map (·.req) }
  ∀ c w t, (m.first x l (Classical.arbitrary _)).Needs c w t → Holds books c w t
/-- For an attempt with the last digest `g`, masks and blinds are read under the name of its batch. -/
def labelled (books : List J.Book) (t : G.Streams) : G.Streams :=
  let name (g : G.Dg) : G.Dg := ((byDigest books g).bind (books[·]?)).elim g (J.digest ·.rid)
  { t with mask := fun x => t.mask (name x.1, x.2), blind := fun x => t.blind (name x.1, x.2) }

/-! ## The acts of honest parties -/

variable (J)
/-- What the adversary asks. A party's batches and runs are counted from 0. -/
inductive Ask
  /-- Names the known streams of batches and of runs, and the points of `C⁺` on the key. -/
  | fix (table : J.E.Program → J.E.Table) (streams : G.Streams) (key : G.H → G.Wires)
  | draw (i : G.H)
  | start (i : G.H) (x : J.E.Name)
  | join (i : G.H) (b : ℕ) (y : J.E.Mac)
  | round (i : G.H) (b : ℕ) (e : J.E.Str)
  | verdict (i : G.H) (b : ℕ) (y : J.E.Ver)
  /-- The party gives up a batch. -/
  | fail (i : G.H) (b : ℕ)
  | approve (i : G.H) (msg : Bytes)
  | run (i : G.H) (r : G.Named)
  | approved (i : G.H) (n : ℕ) (y : G.Mac)
  | reply (i : G.H) (n : ℕ) (e : G.Msg) (y : Option G.Ver)
  | closeRun (i : G.H) (n : ℕ)
  | closeAttempt (i : G.H) (x : G.Dg × ℕ)
  | drop (i : G.H) (k : Item) (x : G.Dg × ℕ)
  | restart (i : G.H)
/-- What an ask shows. -/
inductive Answer
  | refused | done | stopped | salt (g : J.E.Dg) | named (rid : J.E.Dg) (macs : J.E.H → J.E.Mac) | batch (m : J.E.Sent)
  | macs (m : G.H → G.Mac) | sent (m : G.Sent)
/-- An answer of the code of runs. -/
def Answer.of {ρ : Rule} : G.Answer ρ → J.Answer
  | .plain .done => .done | .stopped => .stopped | .macs m => .macs m | .sent m => .sent m | _ => .refused
/-- The known streams of runs with the points of `C⁺` on the key, and the parties. -/
structure State where (known : Option (G.Streams × (G.H → G.Wires))) (party : G.H → J.Party)
def State.start : J.State := ⟨none, fun i => ⟨0, [], (Protocol.State.start ()).party i, []⟩⟩
/-- The calls of the adversary: the oracle of batches, the oracle of runs, and asks. -/
abbrev Calls := (J.E.Hash ⊕ G.Hash) ⊕ J.Ask
abbrev Answers : J.Calls → Type := Two (Two (SeedEngine.Setting.Hash.Ans J.E) Engine.Hash.Ans) fun _ => J.Answer
/-- Honest code calls the engine and the oracle of runs. -/
abbrev Code := Prog (J.E.Call ⊕ G.Hash) (Two (Call.Ans J.E) Engine.Hash.Ans)
variable {J}
def engine (c : J.E.Call) : J.Code (Call.Ans J.E c) := call (R := Two (Call.Ans J.E) Engine.Hash.Ans) (.inl c)
def oracle (z : G.Hash) : J.Code z.Ans := call (R := Two (Call.Ans J.E) Engine.Hash.Ans) (.inr z)

section Host
variable (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair) (streams : J.State → G.H → G.Streams)
/-- The rules on items and runs, on a state that holds the requests and the memory of party `i` alone. What they note for the game
over ideal batches is dropped, so of the key they read `t` only. -/
def rules (i : G.H) (reqs : List (BatchReq Γ.N)) (x : Protocol.Ask Γ.N noRule) (p : Local Γ.N) :
    J.Code (Protocol.Answer noRule × Local Γ.N) :=
  (fun y => (y.1, y.2.party i)) <$> memory noRule C 0 (fun z => pure (H z)) a s x
    { Protocol.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p }
/-- The points of holder `i` on the sharings of the key that the holders keep. They follow from the key and the named points of `C⁺`. -/
def keyPoints (named : G.H → G.Wires) (i : G.H) : G.Wires := fun c w t =>
  if J.keyed c w t then wires (Wire.value a.2 s (Held.empty noRule)) named (some i) c w t else 0
/-- The points of holder `i`. -/
def State.points (st : J.State) (i : G.H) : G.Wires :=
  Setup.points (st.party i).books (keyPoints (J := J) a s (st.known.elim 0 (·.2)) i)
/-- What party `i` computes in a run, from its own points and streams. -/
def side (st : J.State) (i : G.H) :
    G.Side noRule (J.E.Call ⊕ G.Hash) (Two (Call.Ans J.E) Engine.Hash.Ans) (Local Γ.N) :=
  let t := streams st i
  let w := st.points a s i
  { rules := rules (J := J) H C a s i (st.party i).mem.reqs
    macs _ _ u p := pure (fun v => if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then t.mac u.g i v else 0, p)
    admits _ _ u y p := pure (y = ∑ j ∈ u.req.S.erase i, t.mac u.g j i, p)
    passes _ _ u y p := pure (∀ c, u.Tests (image a.2 s) c → y c + toward a.2 (image a.2 s) w t u i i c = 0, p)
    sends _ _ u _ p := pure (message a.2 (image a.2 s) w t u i, p) }
def State.put (st : J.State) (i : G.H) (p : J.Party) : J.State := { st with party := update st.party i p }
/-- Party `i` takes an ask by the order of acts of runs. -/
def acts (st : J.State) (i : G.H) (x : G.Ask noRule) : J.Code (J.Answer × J.State) :=
  let p := st.party i
  (fun y => (.of J y.1, st.put i { p with mind := y.2.2, sights := y.2.1.runs i })) <$>
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s) (side H C a s streams st i)
      (.inr x) (p.mem, p.mind)
/-- Party `i` ends its batch `b`, with the result of a pass or with none. -/
def ends (st : J.State) (i : G.H) (b : ℕ) (B : J.Book) (out : Option J.E.Result) : J.Code (J.Answer × J.State) := do
  let p := st.party i
  let steps := .verdict i b out.isSome :: out.elim [] fun o => unused i b B.req (J.gives B.x o.shown)
  let mind ← steps.foldlM (fun m x => Prod.snd <$> rules H C a s i p.mem.reqs x m) p.mind
  pure (if out.isSome then .done else .stopped, st.put i { p with mind := mind, books := p.books.set b { B with out := out } })
/-- The honest parties, where `streams` gives the streams that a party reads in runs. Calls to the oracles pass on. -/
def host : (x : J.Calls) → J.State → J.Code (J.Answers x × J.State)
  | .inl (.inl z), st => (·, st) <$> engine (.hash z)
  | .inl (.inr z), st => (·, st) <$> oracle z
  | .inr ask, st =>
    let no : J.Code (J.Answer × J.State) := pure (.refused, st)
    let waiting (i : G.H) (b : ℕ) (k : J.Book → J.Code (J.Answer × J.State)) :=
      if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim no k else no
    let sends (i : G.H) (b : ℕ) (B : J.Book) : J.E.Sent → J.Code (J.Answer × J.State)
      | .stop => ends H C a s st i b B none
      | m => pure (.batch m, st)
    match ask with
    | .fix table known key =>
      if st.known = none then (fun _ => (.done, { st with known := some (known, key) })) <$> engine (.fix table) else no
    | .draw i => do
      match ← engine (.draw (J.holder i)) with
      | some g => pure (.salt g, st.put i { st.party i with salts := (st.party i).salts + 1 })
      | none => no
    | .start i x =>
      let p := st.party i
      (J.request x p.books.length (byName p.books)).elim no fun r => do
        match ← rules H C a s i (p.mem.reqs ++ [r]) (.join i p.books.length) p.mind with
        | (.done, mind) =>
          match ← engine (.start (J.holder i) x ()) with
          | some (rid, macs) =>
            pure (.named rid macs, st.put i { p with mind := mind, books := p.books ++ [⟨x, p.salts, rid, r, none⟩] })
          | none => no
        | _ => no
    | .join i b y => waiting i b fun B => engine (.join (J.holder i) B.run y fun _ => ()) >>= sends i b B
    | .round i b e => waiting i b fun B => engine (.reply (J.holder i) B.run e ()) >>= sends i b B
    | .verdict i b y => waiting i b fun B => do
      let _ ← engine (.verdict (J.holder i) B.run y)
      ends H C a s st i b B (← engine (.result (J.holder i) B.run))
    | .fail i b => waiting i b fun B => ends H C a s st i b B none
    | .approve i msg => acts H C a s streams st i (.plain (.approve i msg))
    | .run i r => (own (st.party i).books r).elim no fun x =>
      if Admits (st.party i).books x r.plan then acts H C a s streams st i (.start i x r.plan) else no
    | .approved i n y => acts H C a s streams st i (.approved i n y)
    | .reply i n e y => acts H C a s streams st i (.reply i n e y)
    | .closeRun i n => acts H C a s streams st i (.plain (.closeRun i n))
    | .closeAttempt i x => (item (st.party i).books x).elim no fun x => acts H C a s streams st i (.plain (.closeAttempt i x))
    | .drop i k x => (item (st.party i).books x).elim no fun x => acts H C a s streams st i (.plain (.drop i k x))
    | .restart i => acts H C a s streams st i (.plain (.restart i))

/-! ## What the game reads at the end -/

variable (st : J.State)
/-- Party `j` has started a run on the request `r`, which is `x` in its own numbers, with any slots. -/
def State.Ran (j : G.H) (r : G.Named) (x : RunReq Γ.N) : Prop :=
  (∃ u ∈ (st.party j).mind.runs, u.req = x) ∧ (st.party j).mem.naming x r.plan = r
/-- All honest approvers have started a run on one request for `m`. With no fixed online set, all honest online parties have. Under a
round of approval, an honest party has also passed its test for this message, online set and set of approvers. -/
def State.Signed (m : Bytes) : Prop := ∃ r : G.Named, r.msg = m ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers ∧
  (∀ j ∈ (if Γ.fixed then r.S else r.O) \ C, ∃ x, st.Ran j r x) ∧
  (Γ.approval → ∃ j ∉ C, ∃ u ∈ (st.party j).mind.runs, u.sent = true ∧ (u.req.msg, u.req.O, u.req.S) = (m, r.O, r.S))
/-- The point of a party on the part of `y + c s₁` in the slot `t`, from its points `w`, for the attempt at position `b` of its request `x`. -/
def Party.response (p : J.Party) (A : Mat) (w : G.Wires) (x : RunReq Γ.N) (l : G.Plan) (b : ℕ) (c : Chal) (k : Fin (5 * 256))
    (t : G.Sl) : Fq :=
  Seen.part A { (p.mem.first x l (Classical.arbitrary _)).seen b with c := c } (fun n => ⟨(w · · n), 0⟩) .long (.release k) t
/-- An honest party has sent Release for the pair. The response is the value that the points of the honest online parties fix, so
all of these must have started the request, and must hold the sharings that the slots `l` name. -/
def State.Given (m : Bytes) (σ : Sig) : Prop :=
  ∃ i ∉ C, ∃ u ∈ (st.party i).mind.runs, ∃ (c : ℕ → Bytes × Chal) (b : ℕ) (x : G.H → RunReq Γ.N) (l : G.Plan),
    let t := image a.2 s
    let P := u.req.O \ C
    u.req.msg = m ∧ challenges Γ (LowerBounds.Exact.fixedHash H) (a, t) u.req u.view = pure c ∧
    step Γ u.req (fun b => scale (c b).2 (low t)) u.view = .release b ∧
    (∀ j ∈ P, st.Ran j ((st.party i).mem.naming u.req l) (x j) ∧ Admits (st.party j).books (x j) l) ∧
    σ = assemble a.2 t (topsIn u.view b) (c b).1 (c b).2 fun k => ∑ n, ∑ j ∈ P,
      G.ptsQ.weight (G.slotsQ.a n) P j * (st.party j).response a.2 (st.points a s j) (x j) l b (c b).2 k n
/-- The number of attempts of batches that went on, which are those that all honest preparers have joined. -/
def State.attempts : ℕ :=
  ∑ x ∈ univ.biUnion fun j => ((st.party j).books.map (·.x)).toFinset, (J.order x).elim 0 fun y =>
    if ∀ j ∈ J.preparers y \ C, ∃ B ∈ (st.party j).books, B.x = x then y.r.attempts.length else 0
end Host

/-! ## The game -/

variable (J)
/-- A program that calls the two oracles, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Caller := Prog J.Calls J.Answers
variable {J} (H : Bytes → Out) (C : Finset G.H)
/-- The streams that party `i` reads in runs: hidden ones from `hid`, and the known ones. -/
def reads (hid : G.Streams) (st : J.State) (i : G.H) : G.Streams :=
  labelled (st.party i).books (hid.mix C (st.known.elim hid (·.1)))
/-- A program against the parties, as an environment of the engine. It gives the result and the last state. -/
def play {α : Type} (a : Rho × Mat) (s : Pair) (B : J.Caller α) : Prog J.E.Call (Call.Ans J.E) (α × J.State) := do
  aside G.uniform (B.serve (host H C a s (reads C (← sample (unif G.Streams)))) (State.start J))
end Setup

section Game
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (H : Bytes → Out) (expandA : Rho → Mat) (C : Finset G.H)
/-- A forger gets the seed, the matrix and all of `t`. The programs of batches depend on the matrix. -/
abbrev Forger := (pk : Online.Key) → (J pk.1.2).Caller (Bytes × Sig)
/-- The forger wins if at most `cap` attempts went on, with a signature that the stock verifier accepts, on a message that is not
signed (ordinary game), or with a pair that was not given (strong game). -/
def game (cap : ℕ) (strong : Bool) (B : Forger J) : (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let ((m, σ), st) ← sample ((real (J a.2).X).law (Setup.play H C a s (B (a, image a.2 s))))
  pure ((← accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) m σ) ∧ st.attempts C ≤ cap ∧
    if strong then ¬ st.Given H C a s m σ else ¬ st.Signed C m)
end Game
end ExactSeeds.SlotBatch.Joined
