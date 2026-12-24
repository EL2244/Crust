import ExactSeeds.Joined.Statement.Setup
/-! # The signer with batches on the engine and runs on shares

`N` holders share a key of ML-DSA-65. The adversary corrupts a set `C` of at most `f` of them at the start, and runs the coordinator and
the network. It gives each honest party any request and any reply, and sees all that is sent. Honest parties draw salts, form
names and run batches by the calls of the engine. At a pass a party keeps its points, the name and the last digest of the batch,
and in the same act it closes the attempts and drops the parts that give no output. Requests name attempts, parts and gates by
last digest and index. The steps after the message run on the party's own points, with masks and blinds under labels that hold
the name of the batch. Each party keeps its own memory, numbers its batches in the order in which it joins them, and applies the
rules on items of `Statement.Protocol` to this memory alone. For each seed and key the game is an environment of the engine.

**What stays ideal.**
* One key with the standard's distribution. The adversary names the points of a set `C⁺` of `f` holders that holds `C`, and these
  and the key fix the points of all others. Key generation, many keys and many set-ups are no part of the game.
* Streams stand in place of pair keys, seeds and a PRF. The adversary names all known streams once, as any tables, with one
  table for each program of a batch, before a party draws a salt. Hidden streams are uniform, and only honest code reads them.
* Batches and runs call two random oracles, apart from each other and from `H`, with classical calls. `H` and ExpandA are any
  fixed functions. Runs also read streams of their own. In `proofs/yedoma.md` the pads and chains of runs and of batches share their labels
  and differ by digests only, so an implementation needs labels apart, or a further term for equal digests.
* Salts are uniform, and no memory is copied or rolled back.

**Departures from `proofs/yedoma.md`.** The headers of `SeedEngine.Statement.Simulator`, `Prep.Statement.Design`, `Statement.Protocol` and
`Shares.Statement.Parties` list theirs. These stand, except that the last digest and the labels of masks and blinds are those of `proofs/yedoma.md` here. The main ones
are these. Each column of a code has a dealer, so lines from leaders and their set, which that file takes for `f ≤ 3`, are not
covered. No place of a run is packed, and parts that stay short run on. A request for a run holds the message itself, no address of
a carried part, no name of an earlier approval, and at most `most` attempts and gates with indices below `2¹⁶`. Replies to runs are
typed, and the sums of Verdict come with the reply to their round. A party keeps a round of approval until it restarts, parts may
be made ahead under every profile, and a profile with a fixed online set names it in each batch. The tests of a request on
dealers, panels and sizes are premises on the profile (`Setup.Fits`), and no code here.

A message counts as signed once all honest approvers have started one request for it, or all honest online parties if the online
set is not fixed. With a fixed online set and `f + 1` approvers this may be one party. Under a round of approval an honest party must also
have passed its test. The message counts also if the attempt was first started on another message, where `proofs/yedoma.md` counts the first
one only. A pair counts as given once an honest party has reached Release, also if it has no place in its panels. A salt outlives a restart, which gives the adversary one more option. Erased wires stay in
a party's books. No honest code reads them, and the game reads them only to say what was given. The answer to Verdict of a batch
shows whether the party passed. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Rg Wire Engine)
open Shares.Engine (Mem Sight Seen front memory message toward wires)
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
/-- The points of the party: on the key, and on the outputs of the batches that it has passed. -/
def points (books : List J.Book) (key : G.Wires) : G.Wires := fun c w =>
  match Wire.batch c w with
  | none => key c w
  | some b => (books[b]?.bind (·.out)).elim 0 fun o => J.spread (fun s x => (o.held s x).elim 0 (·.point)) c w
/-- For an attempt with the last digest `g`, masks and blinds are read under the name of its batch. -/
def labelled (books : List J.Book) (t : G.Streams) : G.Streams :=
  let name (g : G.Dg) : G.Dg := ((byDigest books g).bind (books[·]?)).elim g (J.digest ·.rid)
  { t with mask := fun x => t.mask (name x.1, x.2), blind := fun x => t.blind (name x.1, x.2) }

/-! ## The acts of honest parties -/

variable (J)
/-- What the adversary asks. A party's batches and runs are counted from 0. -/
inductive Ask
  /-- Names the known streams of batches, for each program, and of runs, and the points of `C⁺` on the key. -/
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
/-- The points of holder `i`. Those on the key follow from the key and the named points of `C⁺`. -/
def State.points (st : J.State) (i : G.H) : G.Wires :=
  Setup.points (st.party i).books (wires (Wire.value a.2 s (Held.empty noRule)) (st.known.elim 0 (·.2)) (some i))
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
    | .run i r => (own (st.party i).books r).elim no fun r => acts H C a s streams st i (.start i r)
    | .approved i n y => acts H C a s streams st i (.approved i n y)
    | .reply i n e y => acts H C a s streams st i (.reply i n e y)
    | .closeRun i n => acts H C a s streams st i (.plain (.closeRun i n))
    | .closeAttempt i x => (item (st.party i).books x).elim no fun x => acts H C a s streams st i (.plain (.closeAttempt i x))
    | .drop i k x => (item (st.party i).books x).elim no fun x => acts H C a s streams st i (.plain (.drop i k x))
    | .restart i => acts H C a s streams st i (.plain (.restart i))

/-! ## What the game reads at the end -/

variable (st : J.State)
/-- Party `j` has started a run on the request `r`, which is `x` in its own numbers. -/
def State.Ran (j : G.H) (r : G.Named) (x : RunReq Γ.N) : Prop :=
  (∃ u ∈ (st.party j).mind.runs, u.req = x) ∧ (st.party j).mem.naming x = r
/-- All honest approvers have started a run on one request for `m`. With no fixed online set, all honest online parties have. Under a
round of approval, an honest party has also passed its test for this message, online set and set of approvers. -/
def State.Signed (m : Bytes) : Prop := ∃ r : G.Named, r.msg = m ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers ∧
  (∀ j ∈ (if Γ.fixed then r.S else r.O) \ C, ∃ x, st.Ran j r x) ∧
  (Γ.approval → ∃ j ∉ C, ∃ u ∈ (st.party j).mind.runs, u.sent = true ∧ (u.req.msg, u.req.O, u.req.S) = (m, r.O, r.S))
/-- The point of `j` on `y + c s₁`, for the attempt at position `b` of its request `x`. -/
def State.response (j : G.H) (x : RunReq Γ.N) (b : ℕ) (c : Chal) (k : Fin (5 * 256)) : Fq :=
  Seen.line a.2 { ((st.party j).mem.first x (Classical.arbitrary _)).seen b with c := c } ⟨st.points a s j, 0⟩ .long (.release k)
/-- An honest party has sent Release for the pair. The response is the value that the points of the honest online parties fix, so
all of these must have started the request. -/
def State.Given (m : Bytes) (σ : Sig) : Prop :=
  ∃ i ∉ C, ∃ u ∈ (st.party i).mind.runs, ∃ (c : ℕ → Bytes × Chal) (b : ℕ) (x : G.H → RunReq Γ.N),
    let t := image a.2 s
    let P := u.req.O \ C
    u.req.msg = m ∧ challenges Γ (LowerBounds.Exact.fixedHash H) (a, t) u.req u.view = pure c ∧
    step Γ u.req (fun b => scale (c b).2 (low t)) u.view = .release b ∧
    (∀ j ∈ P, st.Ran j ((st.party i).mem.naming u.req) (x j)) ∧
    σ = assemble a.2 t (topsIn u.view b) (c b).1 (c b).2 fun k => ∑ j ∈ P, G.ptsQ.weight 0 P j * st.response a s j (x j) b (c b).2 k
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
end ExactSeeds.Joined
