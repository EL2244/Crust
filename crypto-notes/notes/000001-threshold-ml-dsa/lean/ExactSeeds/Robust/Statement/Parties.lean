import ExactSeeds.Robust.Statement.Rounds
/-! # The robust form on points: the parties and the game

Batches and key generation stay ideal, as in `Statement.Protocol`, but they hand out *points* of degree `f` on sharings of each wire. Runs,
tallies, audits and accounts work on these points with real messages. The adversary corrupts a set `C` of at most `f` holders at the start,
and runs the coordinator and the network. It gives each honest holder any request and any reply, as often as it likes.

**The premises as the model.** (P1) to (P4) are those of `proofs/seed-engine.md`, and (P2′) is that of `proofs/exact-robust.md`. The proof there picks a set
`C⁺` of `f` holders that holds `C`.
* (P1) The adversary names all *known* streams once: words, masks of accounts and veils at the start, and masks and blinds of runs with
  the first offer that shows their digest.
* (P2), (P2′) Hidden streams are uniform, and only honest code reads them: for masks and blinds those of `C⁺`, and for words, masks of
  accounts and veils those of all sets that hold `C`. Salts are fresh uniform draws. The step from keys and a PRF is left out.
* (P3) All sharings of a wire hold one value. The adversary names the points of `C⁺` on each sharing: of the key at the start, and of the
  wires of a batch when the first preparer becomes ready. These and the values fix the points of all holders.
* (P4) No memory is copied. `H'` is a random oracle with classical calls, apart from `H`.
* Signatures on summaries are ideal: a holder answers for an honest prover only on a digest that this prover has signed. The step from
  ML-DSA-87 is left out.

Known streams, points and forms are whole tables or functions, and no cost is counted for them or for the public rules of the engine.
A form or an input of the oracle that is a whole function can ask for a search, in the test of a summary and in the table of `H'`. So a
reading of the reduction as cheap is for forgers that compute tables from keys and give forms, parts, statements and slots as short lists.

**Where the model gives the adversary more.** Each wire has a sharing in each slot, and the request names the slots that a run reads. Each
member of `O` sends its bare points as it enters their round, asked or not. A member may be given the list of an audit. It then says whether
the list passes the public test, and no step follows. A party gives an account at any time, on any list of elements
that it has sent and entries that it has revealed since its last restart, and no timer erases them. A summary is read as the prover, `st` and
the form `Δ` of each ring, and a holder answers on any form of degree one in points of this ring.

**Departures from `proofs/exact-robust.md`.**
* Runs draw streams of their own and call an oracle of their own, apart from those of batches. A summary reads the key, outputs of batches
  on which a preparer is ready, masks and blinds under digests that an offer has shown, words, and masks of accounts. Each holder has
  points on these outputs, also one that did not prepare them or has erased them. In that file it computes them from a description in
  the summary. Here a prover cannot choose how a stream is read, so the refusals of step 4 on moduli, slots, rings and block counts stand
  as types. A holder refuses any other summary, which reads the state of the game and stands for the premise of Lemma A (b). That a
  description gives fixed points of degree `f`, equal to those in memory, is assumed here (see `RobustTools.Described`).
  Streams of batches, keys as wires, key disputes, dead batches and the signed values of section 6 are left out.
* A layout is fixed as the run starts and reads no reply. The order of bundles reads only the places of the round and their homes. A level
  stands beside the last Mark only. No claim here covers parties that hold some sharings only (rule (L2)).
* The last digest of a batch is a fresh uniform value. The adversary may make any number of *offers* for a batch. Each names its values
  for the batch and shows a digest. The batch goes on under one offer that came after its last join. This digest also stands for the
  name of the batch in labels.
* The name of a run holds attempts, gates, slots and layouts, and no address or digest of a carried part. The digest of a view stands for
  the name of its tally, and for the name of the run or audit in the labels of words.
* A root comes in one act with the public reply to the round of the commit, and the party reveals in this act. A party commits once under a digest, and drops the task if it
  has committed under this digest before. The bound pays for all repeats.
* A party refuses a request with more than `most` attempts or gates, or with an index of `2¹⁶` or more. Where the list of layouts is too
  short, it takes a fixed layout. Replies, lists and layouts are typed, so none is malformed, and the oracle takes typed inputs.
* Rows of an account are not joined along a basis. A party keeps the message of an account and repeats it on the same `st`.
* A message counts as signed on a quorum of starts on one request, also if these name different layouts, so that Top never opens. The
  ordinary game asks nothing on such a message, which `2f + 1 - |C|` honest parties have approved.
* The game is for one key and one set-up.

`front` holds the order of acts, which the parties and the simulator share. `parties` holds what honest holders compute. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common
open SeedEngine (Sets)
open RobustTools (Quad Claim Committing Checks Mask Affine veil)
open Shares (Rg Place Wire)
open Protocol (topsIn)

namespace Engine
variable {Γ : Profile} (G : Engine Γ) (ρ : Rule)

/-! ## The oracle -/

/-- A request as the oracle gets it, with attempts and gates by digest and index, and with slots and layouts. -/
structure Named where (msg : Bytes) (O : Finset G.H) (attempts gates : List G.Tag) (slot gateSlot : ℕ → G.Sl) (lays : List G.Lay)
/-- What an account is on, by ring: elements, or at `none` the entry of a tally, each with an `X` for the round in which it was sent. -/
abbrev Items (X : Type) := (c : Rg) → List (X × Option (G.Elem c))
/-- A summary: the prover, `st`, and for each ring the form `Δ` on a store and on the masks of accounts. -/
structure Summary where (j : G.H) (st : G.Dg) (Δ : (c : Rg) → G.Store × (G.Cell → G.K c) → G.K c)
/-- Calls of `H'`: the names of a run and of an audit, a step of a chain, a commitment or a root, and for an account `st`, a step and `sm`. -/
inductive Hash
  | name (x : G.Named) | audit (x : List (G.Tag × G.Dg)) | chain (r : ℕ) (g : G.Dg) (e : G.Msg) | tally (z : G.tallies.Hash)
  | claim (j : G.H) (x : G.Items G.Dg) (S : G.accounts.Statement) | fold (r : ℕ) (g : G.Dg) (e : G.accounts.Part) | summary (x : G.Summary)
variable {G} in
@[reducible] def Hash.Ans : G.Hash → Type
  | .audit _ | .chain .. => G.Dg × G.Coins
  | .fold .. => G.Dg × G.accounts.Coins
  | _ => G.Dg
/-- The answers are uniform. -/
def uniform : (z : G.Hash) → PMF z.Ans
  | .audit _ | .chain .. => (unif (G.Dg × G.Coins) : PMF (G.Dg × G.Coins))
  | .fold .. => (unif (G.Dg × G.accounts.Coins) : PMF (G.Dg × G.accounts.Coins))
  | .name _ | .tally _ | .claim .. | .summary _ => (unif G.Dg : PMF G.Dg)

/-! ## The order of acts -/

/-- An entry of a tally with its salt. -/
abbrev Shown := G.tallies.Entry × G.Salt
/-- An offer for the batch `b`: the adversary's values, its summands of the gates, and the known masks and blinds by index. -/
structure Offer where
  (b : ℕ) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) (mask : ZMod (2 ^ 16) → Sets G.H Γ.f → G.One)
  (blind : ZMod (2 ^ 16) × Fin 4 → (c : Rg) → Option G.Sl → Sets G.H Γ.f → G.K c)
/-- What the adversary asks. `plain` passes on approvals, names, joins, spoils, closes, drops and restarts. `offer` shows a digest, and `go`
lets the batch go on under it. A reply goes to run or audit (`au`) number `n` of a party, with a root or a list. -/
inductive Ask
  | fix (known : G.Streams) (key : G.H → G.Wires)
  | plain (x : Robust.Ask Γ ρ)
  | offer (y : G.Offer ρ)
  | go (g : G.Dg)
  | verdict (i : G.H) (b : ℕ) (ready : Bool) (points : G.H → G.Wires)
  | start (i : G.H) (r : Request Γ) (l : List G.Lay)
  | audit (i : G.H) (l : List Name)
  | reply (i : G.H) (au : Bool) (n : ℕ) (e : G.Msg) (root : Option G.Dg) (list : Option (G.H → G.Shown))
  | account (j : G.H) (l : G.Items ℕ)
  | answer (l : G.H) (x : G.Summary)
/-- What an ask shows. -/
inductive Answer
  | refused | stopped | plain (x : Robust.Answer ρ) | digest (g : G.Dg) | sent (m : G.Packet) (h : Option G.Dg) | revealed (m : G.Shown)
  | proved (t : Option G.accounts.Talk) | value (y : (c : Rg) → G.K c)
/-- A round that a party has sent: the number of its task, its view, its message, and the entry of its tally once this is revealed. -/
structure Said where (n : ℕ) (u : G.Sight) (msg : G.Packet) (entry : Option G.tallies.Entry)
/-- Public memory: the known streams, the named points, the requests of batches, the offers, the digests that offers have shown, the
digests of batches that went on and whether a preparer is ready; and for each party its open runs and audits, the attempts that it has
closed for an audit with their last digests, the rounds that it has sent, its accounts, and the digests that it has signed. -/
structure Mem where
  (known : Option G.Streams) (named : G.H → G.Wires) (reqs : List (BatchReq Γ.N)) (offers : G.Dg → Option (G.Offer ρ))
  (shown : G.Dg → Prop) (digest : ℕ → Option G.Dg) (passed : ℕ → Prop) (tasks : Bool → G.H → List (Option G.Sight))
  (ended : G.H → List (Refusal Γ × G.Dg × G.Seen)) (trail : G.H → List G.Said)
  (proved : G.H → G.Dg → Option (Option G.accounts.Talk)) (signed : G.H → G.Dg → Prop)
def Mem.start : G.Mem ρ :=
  ⟨none, 0, [], fun _ => none, ⊥, fun _ => none, ⊥, fun _ _ => [], fun _ => [], fun _ => [], fun _ _ => none, ⊥⟩
variable {G ρ}
namespace Mem
variable (A : Mat) (t : Vec 6 Fq) (m : G.Mem ρ)
/-- The known streams. -/
def streams : G.Streams := m.known.getD (Classical.arbitrary _)
def tag (x : Name) : G.Tag := ((m.digest x.1).getD (Classical.arbitrary _), x.2)
def naming (r : Request Γ) (l : List G.Lay) : G.Named := ⟨r.msg, r.O, r.attempts.map m.tag, r.gates.map m.tag, r.slot, r.gateSlot, l⟩
/-- The first view of a run with the name `g`. The parts of an attempt are those that its batch names. -/
def first (r : Request Γ) (l : List G.Lay) (g : G.Dg) : G.Sight :=
  ⟨.run r l, [], 0, 0, g, g, Classical.arbitrary _, fun a =>
    let x := r.attempts[a]?
    let p := (x.bind fun x => (m.reqs[x.1]?).bind (·.attempts[x.2]?)).getD default
    ⟨x.getD default, p.1, p.2, default, (x.map m.tag).getD (Classical.arbitrary _), l.getD a (Classical.arbitrary _), r.slot a, [], 0, ∅, 0,
      Classical.arbitrary _, 0⟩⟩
def put (au : Bool) (i : G.H) (n : ℕ) (x : Option G.Sight) : G.Mem ρ :=
  { m with tasks := update m.tasks au (update (m.tasks au) i ((m.tasks au i).set n x)) }
/-- A new task, with its number. -/
def add (au : Bool) (i : G.H) : G.Mem ρ := { m with tasks := update m.tasks au (update (m.tasks au) i (m.tasks au i ++ [none])) }
/-- The points `y` replace those on the wires of batch `b`, or of the key. -/
def name (b : Option ℕ) (y : G.H → G.Wires) : G.Mem ρ :=
  { m with named := fun l c w => if Shares.Wire.batch c w = b then y l c w else m.named l c w }
/-- The offer `y` stands under the digest `g`. Its masks and blinds stand if no earlier offer has shown this digest. -/
def offer (g : G.Dg) (y : G.Offer ρ) : G.Mem ρ :=
  { m with
    offers := update m.offers g (some y), shown := update m.shown g True
    known := some { m.streams with
      mask := fun x => if x.1 = g ∧ ¬ m.shown g then y.mask x.2 else m.streams.mask x
      blind := fun x => if x.1.1 = g ∧ ¬ m.shown g then y.blind (x.1.2, x.2) else m.streams.blind x } }
/-- Party `j` has sent the element, or has revealed the entry in this ring. -/
def Has (j : G.H) (c : Rg) (y : ℕ × Option (G.Elem c)) : Prop := ∃ z ∈ (m.trail j)[y.1]?,
  match y.2 with | some e => z.u.Sends t e | none => z.entry ≠ none ∧ ∃ x ∈ z.u.check t, x.Uses c
/-- The statement of `j` on the items `l`, from its own memory. Inputs in the ring of points come first. -/
def claim (j : G.H) (l : G.Items ℕ) : G.accounts.Statement := fun c =>
  let items := (l c).filterMap fun y => (m.trail j)[y.1]?.map (y.1, ·, y.2)
  let needs (small : Bool) := items.flatMap fun y => ((y.2.1.u.needs t c y.2.2).filter (·.isLeft = small)).map (y.1, y.2.1.u, ·)
  let inner := needs true ++ needs false
  let wire (n : ℕ) (z) (v : G.Store × (ℕ → G.K c)) := v.2 ((inner.map fun y => (y.1, y.2.2)).idxOf (n, z))
  let x : Claim G.Store (G.K c) := ⟨inner.map fun y => y.2.1.innerForm A t c y.2.2, (needs true).length,
    items.map fun (n, y, e) => e.elim (((y.u.check t).map fun x => y.u.entryRow A t Prod.fst (wire n) j x (y.entry.getD 0)).getD ⟨[], 0⟩)
      (y.u.row A t Prod.fst (wire n) j y.msg), []⟩
  { x with blocks := if x.Plain then [] else G.cuts x.products.length }
/-- The wire is one of the key, or of a batch on which a preparer is ready. A bit of `w₁` belongs to an attempt of this batch. -/
def Out : (c : Rg) → Wire c → Prop
  | .two, .top x .. => m.passed x.1 ∧ ∃ r ∈ m.reqs[x.1]?, x.2 < r.attempts.length
  | c, w => ∀ b ∈ Shares.Wire.batch c w, m.passed b
/-- The form is of degree one in points of its ring: on such wires, on masks and blinds under digests that an offer has shown, on words,
and on masks of accounts. -/
def Admits (x : G.Summary) : Prop := ∀ c, Affine (G.forms m.Out m.shown c) (x.Δ c)
end Mem
/-- The first view of an audit on the attempts `y :: ys`, with the answer `g` to its name. -/
def auditing (t : Vec 6 Fq) (y : Refusal Γ × G.Dg × G.Seen) (ys : List (Refusal Γ × G.Dg × G.Seen)) (g : G.Dg × G.Coins) : G.Sight :=
  Sight.arm t ⟨.audit ((y :: ys).map (·.1)), [], 0, 0, g.1, g.1, Classical.arbitrary _, fun a => ((y :: ys).getD a y).2.2⟩ g
/-- The masks of the account of `j` under `st`, among the points `μ`. -/
def masks (j : G.H) (st : G.Dg) (S : G.accounts.Statement) (c : Rg) (μ : G.Cell → G.K c) : Mask → G.K c
  | .input i => if k : i < G.inputs then μ (j, st, if i < (S c).small then .inl ⟨i, k⟩ else .inr (.inl ⟨i, k⟩)) else 0
  | .level n m => if k : n < G.depth ∧ m < 15 then μ (j, st, .inr (.inr (some (⟨n, k.1⟩, ⟨m, k.2⟩)))) else 0
  | .last => μ (j, st, .inr (.inr none))
/-- The summary of a statement and a message. -/
def summary (j : G.H) (st : G.Dg) (S : G.accounts.Statement) (t : G.accounts.Talk) : G.Summary :=
  ⟨j, st, fun c v => Checks.delta S t c (v.1, masks j st S c v.2)⟩
/-- The statement lies within the caps of the profile. -/
def Capped (S : G.accounts.Statement) : Prop := Checks.Valid S ∧ Checks.depth S ≤ G.depth ∧ ∀ c, (S c).inner.length ≤ G.inputs

variable (G ρ) in
/-- What stands behind the order of acts, with a state of type `τ`: the rules on items and runs, the message of a round, the steps of a
tally, the message of an account, and the answer on a summary. `last` is the answer of the rules to the newest reply. -/
structure Side (Q : Type) (R : Q → Type) (τ : Type) where
  rules : Robust.Ask Γ ρ → τ → Prog Q R (Robust.Answer ρ × τ)
  sends : G.Mem ρ → G.H → G.Sight → (last : Robust.Answer ρ) → τ → Prog Q R (G.Packet × τ)
  commits : G.Mem ρ → G.H → G.Sight → G.Test → τ → Prog Q R (Option G.Dg × τ)
  reveals : G.H → (g root : G.Dg) → τ → Prog Q R (Option G.Shown × τ)
  passes : G.H → G.Dg → (G.H → G.Shown) → τ → Prog Q R (Option Prop × τ)
  proves : G.Mem ρ → G.H → G.Dg → G.accounts.Statement → τ → Prog Q R (Option G.accounts.Talk × τ)
  answers : G.Mem ρ → G.H → G.Summary → G.Dg → τ → Prog Q R (((c : Rg) → G.K c) × τ)

section Front
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (side : G.Side ρ Q R τ)
/-- Party `i` closes its task `n`. -/
def closes (m : G.Mem ρ) (i : G.H) (au : Bool) (n : ℕ) (x : τ) : Prog Q R (G.Answer ρ × G.Mem ρ × τ) :=
  (fun y => (.stopped, m.put au i n none, y)) <$> if au then pure x else Prod.snd <$> side.rules (.closeRun i n) x
/-- It sends the round of the view `u`, with a commitment if the round has one. In the round of a reveal the message has no element. The party
then takes the root, and reveals the entry that it committed to on the view before. -/
def speaks (m : G.Mem ρ) (i : G.H) (n : ℕ) (u : G.Sight) (last : Robust.Answer ρ) (root : G.Dg) (x : τ) :
    Prog Q R (G.Answer ρ × G.Mem ρ × τ) := do
  let (y, x) ← side.sends m i u last x
  let note (keep : Prop) (l : List G.Said) : G.Mem ρ :=
    { m.put u.au i n (if u.Goes pk.2 ∧ keep then some u else none) with trail := update m.trail i (l ++ [⟨n, u, y, none⟩]) }
  if u.Reveals pk.2 then do
    match ← side.reveals i u.prev root x with
    | (some z, x) => pure (.revealed z, note True ((m.trail i).map fun w =>
        if w.n = n ∧ w.u.au = u.au ∧ w.u.round + 1 = u.round then { w with entry := some z.1 } else w), x)
    | (none, x) => closes side m i u.au n x
  else do
    let (h, x) ← (u.check pk.2).elim (pure (none, x)) (side.commits m i u · x)
    pure (.sent y h, note (u.check pk.2 ≠ none → h ≠ none) (m.trail i), x)
/-- It takes the reply `e` on the view `u`, once the list has passed if the round was a reveal. -/
def takes (m : G.Mem ρ) (i : G.H) (n : ℕ) (u : G.Sight) (e : G.Msg) (root : Option G.Dg) (x : τ) : Prog Q R (G.Answer ρ × G.Mem ρ × τ) := do
  let e := u.keep pk.2 e
  let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g e)
  if u.Stops pk.2 y.2 then closes side m i u.au n x else
  match u.task with
  | .audit _ =>
    let v := u.next pk.2 e (fun _ => ([], 0)) y
    if v.Reveals pk.2 ∧ root = none then closes side m i true n x else speaks pk side m i n v .done (root.getD v.g) x
  | .run r _ => do
    let ch ← challenges hash pk r (u.view ++ [u.said pk.2 e])
    let v := u.next pk.2 e ch y
    if v.Reveals pk.2 ∧ root = none then closes side m i false n x else do
      let (last, x) ← (u.replies pk.2 e ch).foldlM (fun s z => side.rules (.reply i n z) s.2) (.done, x)
      let shut := (List.range r.attempts.length).filter fun a => u.Ends pk.2 ∧ r.Refuses (v.hints pk.2) u.view (u.said pk.2 e) a
      let m := { m with ended := update m.ended i (shut.map (fun a => (⟨r, u.view ++ [u.said pk.2 e], a⟩, v.g, v.seen a)) ++ m.ended i) }
      if v.step pk.2 = .stop then pure (.stopped, m.put false i n none, x) else speaks pk side m i n v last (root.getD v.g) x
/-- The order of acts. Calls to the oracles pass on. -/
def front : (x : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) → G.Mem ρ × τ → Prog Q R (Two (Two R₀ Hash.Ans) (fun _ => G.Answer ρ) x × G.Mem ρ × τ)
  | .inl (.inl y), s => (·, s) <$> up y
  | .inl (.inr z), s => (·, s) <$> oracle z
  | .inr ask, (m, x) =>
    let no : Prog Q R (G.Answer ρ × G.Mem ρ × τ) := pure (.refused, m, x)
    match ask with
    | .fix known key => if m.known = none then pure (.plain .done, { m.name none key with known := some known }, x) else no
    | .plain ask =>
      let pass (m : G.Mem ρ) := (fun y => (.plain y.1, m, y.2)) <$> side.rules ask x
      match ask with
      | .approve .. | .spoil _ | .closeAttempt .. | .drop .. => pass m
      | .join _ b => pass { m with offers := fun g => (m.offers g).filter (·.b ≠ b) }
      | .name r => pass { m with reqs := m.reqs ++ [r] }
      | .closeRun i n => pass (m.put false i n none)
      | .restart i => pass { m with
          tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none), ended := update m.ended i []
          trail := update m.trail i [] }
      | _ => no
    | .offer y => if m.known = none then no else (fun g => (.digest g, m.offer g y, x)) <$> sample (unif G.Dg)
    | .go g => match m.offers g with
      | some y => do
        match ← side.rules (.go y.b y.z y.named) x with
        | (.done, x) => pure (.plain .done, { m with digest := update m.digest y.b (some g) }, x)
        | (_, x) => pure (.refused, m, x)
      | none => no
    | .verdict i b ready points => do
      match ← side.rules (.verdict i b ready) x with
      | (.done, x) => pure (.plain .done,
          if ready ∧ ¬ m.passed b then { m.name (some b) points with passed := update m.passed b True } else m, x)
      | (_, x) => pure (.refused, m, x)
    | .start i r l =>
      if r.attempts.length ≤ G.most ∧ r.gates.length ≤ G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16 then do
        match ← side.rules (.start i r) x with
        | (.done, x) =>
          let g : G.Dg ← oracle (.name (m.naming r l))
          speaks pk side (m.add false i) i (m.tasks false i).length (m.first r l g) .done g x
        | (_, x) => pure (.refused, m, x)
      else no
    | .audit i l => match l.mapM fun a => (m.ended i).find? (·.1.name = a) with
      | some (y :: ys) => do
        match ← side.rules (.audit i ((y :: ys).map (·.1))) x with
        | (.done, x) =>
          let g : G.Dg × G.Coins ← oracle (.audit ((y :: ys).map fun z => (z.2.2.tag, z.2.1)))
          speaks pk side (m.add true i) i (m.tasks true i).length (auditing pk.2 y ys g) .done g.1 x
        | (_, x) => pure (.refused, m, x)
      | _ => no
    | .reply i au n e root list => match (m.tasks au i)[n]? with
      | some (some u) => if u.Reveals pk.2 then do
          let (ok, x) ← list.elim (pure (none, x)) (side.passes i u.prev · x)
          if ok ≠ some True then closes side m i au n x else
          if au then pure (.plain .done, m.put true i n none, x) else takes oracle hash pk side m i n u e root x
        else takes oracle hash pk side m i n u e root x
      | _ => no
    | .account j l =>
      let S := m.claim pk.1.2 pk.2 j l
      if m.trail j ≠ [] ∧ (∀ c, ∀ y ∈ l c, m.Has pk.2 j c y) ∧ Capped S then do
        let st : G.Dg ← oracle (.claim j (fun c => (l c).filterMap fun y => (m.trail j)[y.1]?.map (·.u.g, y.2)) S)
        match m.proved j st with
        | some t => pure (.proved t, m, x)
        | none => do
          let (t, x) ← side.proves m j st S x
          let m := { m with proved := update m.proved j (update (m.proved j) st (some t)) }
          match t with
          | some t' => do
            let sm : G.Dg ← oracle (.summary (summary j st S t'))
            pure (.proved t, { m with signed := update m.signed j (update (m.signed j) sm True) }, x)
          | none => pure (.proved t, m, x)
      else no
    | .answer l y => if m.known ≠ none ∧ l ∉ G.corrupt ∧ m.Admits y then do
        let sm : G.Dg ← oracle (.summary y)
        if y.j ∈ G.corrupt ∨ m.signed y.j sm then (fun z => (.value z.1, m, z.2)) <$> side.answers m l y sm x else no
      else no
end Front

section Parties
variable (ρ) {Q : Type} {R : Q → Type} (cap : ℕ) (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out)
  (a : Rho × Mat) (s : Pair)
/-- The rules of `Robust.host` on items, runs and audits. A party takes each reply that passes its own test. The game marks a pair as given
only if all honest online parties have started its run. -/
def memory : Robust.Ask Γ ρ → State Γ (Held ρ) → Prog Q R (Robust.Answer ρ × State Γ (Held ρ)) := fun ask st =>
  let pk : Online.Key := (a, image a.2 s)
  let val : Values Q R Γ.N ρ (Held ρ) := trueValues Γ.N ρ Γ.σ a.2 s
  match ask with
  | .reply i n x => match (st.party i).runs[n]? with
    | some ⟨r, v, true⟩ => do
      let c ← challenges hash pk r (v ++ [x])
      let e' (b : ℕ) : Vec 6 ℤ := scale (c b).2 (low pk.2)
      let p := (st.party i).act n ⟨r, v ++ [x], true⟩ (r.step e' (v ++ [x]))
      let st := { st with party := update st.party i { p with
        refused := ((List.range r.attempts.length).filter (r.Refuses e' v x)).map (⟨r, v ++ [x], ·⟩) ++ p.refused } }
      match r.step e' (v ++ [x]) with
      | .release b => do
        let (z, _) ← val.release (r.name b) (c b).2 st.values
        let pair := (r.msg, assemble a.2 pk.2 (topsIn v b) (c b).1 (c b).2 z)
        pure (.done, { st with given := if Sent G.corrupt st r [] then pair :: st.given else st.given })
      | _ => pure (.done, st)
    | _ => pure (.refused, st)
  | ask => host (Q₀ := Empty) (R₀ := fun _ => Unit) Γ ρ G.corrupt cap (·.elim) hash pk val (.inr ask) st
/-- The honest holders, with the hidden streams `hid`. Each reads its own points only. -/
def parties (hid : G.Streams) : G.Side ρ Q R (State Γ (Held ρ) × G.tallies.State) :=
  let t (m : G.Mem ρ) := hid.mix m.streams
  let own (m : G.Mem ρ) (st : State Γ (Held ρ)) (j : G.H) := store (wires (Shares.Wire.value a.2 s st.values) m.named j) (t m) j
  let code {α : Type} (p : G.tallies.Code α) : Prog Q R α := p.via fun z => oracle (.tally z)
  { rules y x := (fun r => (r.1, r.2, x.2)) <$> memory (G := G) ρ cap hash a s y x.1
    sends m j u _ x := pure (u.message a.2 (image a.2 s) j (own m x.1 j), x)
    commits m j u y x := if x.2.Open u.g j (u.frame y) then
      (fun r => (r.1, x.1, r.2)) <$> code (x.2.commitTo u.g j (u.frame y) (u.entry a.2 y j (own m x.1 j))) else pure (none, x)
    reveals j g root x := pure ((x.2.reveal g j root).1, x.1, (x.2.reveal g j root).2)
    passes j g E x := (fun r => (r.1, x.1, r.2)) <$> code (x.2.test g False j E)
    proves m j st S x := (·, x) <$> Checks.prove S (fun r g e => oracle (.fold r g e))
      (fun c => (own m x.1 j, masks j st S c (cells (t m) j c))) st
    answers m l y sm x := pure (fun c => y.Δ c (own m x.1 l, cells (t m) l c) +
      veil (G.ptsK c) ((G.slotsK c).a 0) y.j ((t m).veil y.j sm c) l, x) }
end Parties

/-! ## The game -/

section Game
variable (G ρ) (W : World) (cap : ℕ)
/-- A program that calls the oracles, `H'` among them, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Caller := Prog ((W.Q ⊕ G.Hash) ⊕ G.Ask ρ) (Two (Two W.R Hash.Ans) fun _ => G.Answer ρ)
/-- The result of a program, the signed messages, the given pairs, and the values that batches have drawn. A message counts as signed by the quorum of starts on one request,
whatever layouts the starts name. A pair counts as given once an honest party has entered the round of Release in a run that all honest
online parties have started. -/
abbrev Ends (α : Type) := α × List Bytes × List (Bytes × Sig) × Held ρ
/-- A program against the holders on points, under the key `s`. -/
def onPoints {α : Type} (a : Rho × Mat) (s : Pair) (B : G.Caller ρ W α) : W.Prog (Ends ρ α) := do
  let hid ← sample (unif G.Streams)
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let oracle (z : G.Hash) := call (R := Two W.R Hash.Ans) (Sum.inr z)
  let hash (x : Bytes) := (W.hash x).via up
  aside G.uniform ((fun y => (y.1, y.2.2.1.signed, y.2.2.1.given, y.2.2.1.values)) <$>
    B.serve (front up oracle hash (a, image a.2 s) (parties ρ cap oracle hash a s hid))
      (Mem.start G ρ, State.start (Held.empty ρ), .start _))
abbrev Forger := Online.Key → G.Caller ρ W (Bytes × Sig)
/-- The forger wins with a signature that the stock verifier accepts, on a message that is not signed (ordinary game), or with a pair
that is not given (strong game). -/
def game (strong : Bool) (B : G.Forger ρ W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), signed, given, _) ← G.onPoints ρ W cap a s (B (a, image a.2 s))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ given else m ∉ signed)
end Game
end Engine
end ExactSeeds.Robust
