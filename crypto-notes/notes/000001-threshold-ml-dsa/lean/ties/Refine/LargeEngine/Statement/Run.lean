import Refine.LargeEngine.Statement.Dealing
import Refine.LargeEngine.Statement.Places
import Refine.LargeEngine.Statement.List
import Refine.LargeEngine.Statement.Check
import Rust.LargeEngineRun.Funs.Run
/-! # A party's run of a batch

Sections 3 to 5 of specs/large-engine.md at a party: what it sends in each round, what it tests in each reply and in which order, and what it
holds between two calls. A step has no value if a stream holds too few strings under q. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open seed_engine (Abort)
open Common (Bytes)

/-! ## What both sides read of a plan -/
def givenAt (P : Plan) : List ℕ := (List.range P.nodes.val.length).filter fun i => (nodeAt P i).op = .Given
def chosenAt (P : Plan) : List ℕ := (List.range P.nodes.val.length).filter fun i => ∃ run, (nodeAt P i).op = .Chosen run
/-- The words of the drawn vectors of pool k in a part with these planes, one vector after another. -/
def gathered (P : Plan) (k planes : ℕ) (part : Grid) : Grid :=
  ((drawnOf P k).foldl (init := (Grid.zero planes (drawnLanes P k), 0)) fun y i => match (nodeAt P i).op with
    | .Drawn x => (gather y.1 y.2 part x.at.val (nodeAt P i).count.val, y.2 + (nodeAt P i).count.val)
    | _ => y).1
/-- The words x of a part of their pool. -/
def wordsIn (pools : List (List Vector)) (x : Words) (part count : ℕ) : Grid := (gridAt (pools.getD x.pool.val []) part).part x.at.val count
/-- The parts of the list of a round, and the tests with rows. -/
def partsAt (P : Plan) (σ : Stage) : List list.Part := (listedParts P σ).map fun x => ⟨x.1, word x.2.1, word x.2.2⟩
def rowsIn (P : Plan) : List (Ring × program.Rows) := P.tests.val.filterMap fun T => T.rows.map (T.ring, ·)
/-- A bound on the vectors that take slices before round r. -/
def callsBefore (P : Plan) (r : ℕ) : ℕ :=
  if r ≤ 1 then 0 else P.pools.val.length + P.nodes.val.length + 12 * P.steps.val.countP (·.round.val < r)

/-- What a party holds between two calls. round counts the messages that it has sent, and is one more after the pass. -/
structure Party where
  plan : Plan
  me : ℕ
  keys : Bytes
  points : List Vector
  drafts : List (List Vector)
  view : Bytes
  round : ℕ
  note : Bytes
  prover : Option Proving
  (listed last : List Vector)

/-! ## The start -/
/-- The digest that names the keys of a run. -/
def storedOf (k : Keys) : Bytes := digest "large-engine/stored" (keptKeys k)
def Names (k : Keys) (t : Terms) (q : Request) (s : Salt) : Prop := k.terms = t ∧ q.kid = s.kid ∧ q.setup = s.setup ∧ q.setup = k.«name» ∧
  q.salts.val.length = t.n.val ∧ q.salts.val[k.me.val]? = some s.bytes
/-- The caller's points and values have the sizes that the plan names. -/
def Supplies (P : Plan) (given chosen : List Vector) : Prop :=
  List.Forall₂ (fun i v => let n := nodeAt P i; Sized v n.ring (coords n.ring) n.count.val) (givenAt P) given ∧
  List.Forall₂ (fun i v => let n := nodeAt P i
    Sized v n.ring (if n.shape = .Equal then 1 else P.terms.slots.val * lanes n.ring) n.count.val) (chosenAt P) chosen
/-- The streams of a run. The own key reads the fresh bytes and the digest of the keys. -/
def tapsFor (k : Keys) (P : Plan) (rid fresh : Bytes) : Taps :=
  { tapsOf P.terms k.me.val (keyList k.pairs) (short fresh "large-engine/own" (rid ++ le 1 (numberAt P.terms k.me.val) ++ storedOf k)) rid with
    trio := if P.groups then trioTaps P.terms k.me.val (keyList k.groups) rid else [] }
/-- The drafts and lists of all pools, and then those of the chosen vectors. -/
def dealPools (P : Plan) (me : ℕ) (rid : Bytes) (s : Taps) : Option (List (List Vector) × Bits × Taps) :=
  (List.range P.pools.val.length).foldlM (init := ([], [], s)) fun x i =>
    (fun y => (x.1 ++ [y.1], x.2.1 ++ y.2.1, y.2.2)) <$> deal P.terms me (poolAt P i).1 (poolAt P i).2.val (firstOf P.terms rid P.pools.val i) x.2.2
def dealChosen (P : Plan) (me : ℕ) (chosen : List Vector) (s : Taps) : Option (List Vector × Bits × Taps) :=
  ((chosenAt P).zip chosen).foldlM (init := ([], [], s)) fun x v => let n := nodeAt P v.1
    (fun y => (x.1 ++ [some (n.ring, y.1)], x.2.1 ++ y.2.1, y.2.2)) <$>
      choose P.terms n.ring me n.shape ((List.range P.terms.n.val).map (dealtBy P v.1)) v.2.grid x.2.2
/-- **Deal.** The message holds the MACs for join on the name of the batch, and the lists. -/
def Party.start (k : Keys) (P : Plan) (q : Request) (salt : Salt) (given chosen : List Vector) (fresh : Bytes) : Try (Party × Bytes) := do
  need (Names k P.terms q salt ∧ Supplies P given chosen ∧ (P.groups → k.groups.val ≠ []) ∧ ¬ Unfilled fresh) .Order
  let rid := ridOf q P
  let a ← drawn (dealPools P k.me.val rid (tapsFor k P rid fresh))
  let b ← drawn (dealChosen P k.me.val chosen a.2.2)
  let points := (List.range P.nodes.val.length).map fun i => if i ∈ givenAt P then given.getD ((givenAt P).idxOf i) none else none
  pure (⟨P, k.me.val, storedOf k, points, a.1 ++ [b.1], rid, 1, zeros 32, none, [], []⟩, macsTo k 0 rid ++ textBytes (a.2.1 ++ b.2.1))

/-! ## Replies -/
/-- x, cut into the points of these vectors. -/
def cutInto (P : Plan) (ρ : Ring) (x : Grid) (nodes : List ℕ) (points : List Vector) : List Vector :=
  (nodes.foldl (init := (points, 0)) fun y i => let n := (nodeAt P i).count.val; (y.1.set i (some (ρ, x.part y.2 n)), y.2 + n)).1
/-- The public values of a round of the check. -/
def shownIn (P : Plan) (σ : Stage) (b : Bytes) : Except Abort (List Vector) := do
  let x ← (shown P σ).foldlM (init := ([], textOf b)) fun x y =>
    (fun z => (x.1 ++ [some (y.1, z.1)], z.2)) <$> takeGrid y.1 (bitsOf y.1) y.2.1 y.2.2 x.2
  if Spent x.2 then pure x.1 else throw .Malformed
/-- The points in the 17 or 104 digits of their ring. -/
def Vector.cut (v : Vector) : Vector :=
  v.map fun x => (x.1, if x.1 = .Small ∨ x.1 = .Huge then { x.2 with val := fun c i => x.2.val c i % 2 ^ bitsOf x.1 } else x.2)
/-- The points so far, and the text that is left. -/
abbrev Taking := List Vector × Bits

namespace Party
variable (s : Party)
/-- Slices on the drafts x, cut into the points of these vectors. -/
def sliced (ρ : Ring) (κ : supply.Kind) (shift : ℕ) (x : Grid) (nodes : List ℕ) (z : Taking) : Except Abort Taking :=
  (fun y => (cutInto s.plan ρ y.1 nodes z.1, y.2)) <$> takeSlices s.plan.terms ρ s.me κ shift x z.2
def takePool (z : Taking) (k : ℕ) : Except Abort Taking := let code := (poolAt s.plan k).1; let ρ := ringOf code
  if drawnLanes s.plan k = 0 then pure z
  else s.sliced ρ (kindOf code) k (gathered s.plan k (coords ρ) (gridAt (s.drafts.getD k []) 0)) (drawnOf s.plan k) z
def takeChosen (z : Taking) (x : ℕ × Vector) : Except Abort Taking := let n := nodeAt s.plan x.1
  (fun y => (z.1.set x.1 (some (n.ring, y.1)), y.2)) <$> takeSlices s.plan.terms n.ring s.me (.Aimed n.shape) x.1 x.2.grid z.2
/-- The new wires of a class stand side by side: those of gates or of a place by values on their drafts, and roots before each iota. -/
def takeClass (z : Taking) (c : Class × ℕ) : Except Abort Taking :=
  let steps := c.1.steps.map (stepAt s.plan); let first := nodeAt s.plan (stepAt s.plan (c.1.steps.headD 0)).out.val
  let lanes := if c.1.kind = 0 then c.1.lanes else if c.1.kind = 1 then 2 * c.1.lanes else first.count.val
  let x := steps.foldl (init := (Grid.zero (coords first.ring) lanes, 0)) fun y st => let n := countAt s.plan st.out
    (match st.kind with | .Gate w | .Values _ w => y.1.addAt y.2 (wordsIn s.drafts w 0 n) | _ => y.1, y.2 + n)
  s.sliced first.ring (.Aimed first.shape) (s.round + c.2) x.1
    (steps.map (·.out.val) ++ steps.filterMap fun st => match st.kind with | .Lift _ _ _ _ _ iota => some iota.val | _ => none) z
/-- All slices of a reply. -/
def takePoints (l : Bits) : Except Abort Taking :=
  if s.round = 1 then do
    let z ← (List.range s.plan.pools.val.length).foldlM s.takePool (s.points, l)
    ((chosenAt s.plan).zip (s.drafts.getD s.plan.pools.val.length [])).foldlM s.takeChosen z
  else (classes s.plan s.round).zipIdx.foldlM s.takeClass (s.points, l)
/-- The chain moves on the public part of a reply. -/
def moved (shown : Bytes) : Party := { s with view := chained s.round s.view shown }
def listNamed (σ : Stage) : Bytes := listName (if σ = .Last then 1 else 0) s.view
/-- **A reply.** The sum of MACs comes first, in the rounds that have one. -/
def take (k : Keys) (b : Bytes) : Try Party := do
  let (P, r) := (s.plan, s.round); let σ := stage P r; let len := handedBytes (partsAt P σ) + 32
  if r ≤ 2 ∨ σ = .Echo then
    need (32 ≤ b.length ∧ (2 < r → b.length = 32)) .Malformed
    need (b.take 32 = macsFrom k (min (r - 1) 2) s.view) .Test
  match σ with
  | .Deal | .Places =>
    let z ← sure (s.takePoints (textOf (b.drop (if r ≤ 2 then 32 else 0))))
    need (Spent z.2) .Malformed
    pure ({ s with points := derive P z.1 r }.moved [])
  | .Notes =>
    need (b.length = 32 * P.terms.n.val) .Malformed
    need ((b.drop (32 * s.me)).take 32 = s.note) .Test
    let c ← drawn (Proving.start P s.points s.me (s.moved b).view)
    pure { s.moved b with prover := some c }
  | .Level l =>
    let sums ← sure (shownIn P σ b)
    let y ← drawn ((s.prover.getD []).takeLevel P s.points s.me l.val (s.moved b).view sums)
    need (y.1 = true) .Test
    pure { s.moved b with prover := some y.2 }
  | .Echo => pure (s.moved [])
  | .Form =>
    need (len ≤ b.length) .Malformed
    let _ ← sure (listTaken k (s.listNamed σ) (partsAt P σ) s.listed (b.take len))
    let last ← sure (shownIn P σ (b.drop len))
    pure { s.moved (b.take (len - 32) ++ b.drop len) with last }
  | .Blind =>
    let last ← sure (shownIn P σ b)
    pure { s.moved b with last, note := s.view.take 32 } -- no later step reads this note
  | .Last =>
    let slots ← sure (listTaken k (s.listNamed σ) (partsAt P σ) s.listed b)
    let values := ((partsAt P σ).zip slots).map fun x => some (x.1.ring, x.2.grid.rows 0 (coords x.1.ring))
    need ((s.prover.getD []).Passes values s.last) .Test
    pure { s with prover := none, drafts := [], points := s.points.map Vector.cut }
  | .Over => throw .Order

/-! ## Messages -/
/-- A text, and the streams of pads after it. -/
abbrev Sending := Bits × List Source
/-- The rows that give the own terms of all values. -/
def terms (ρ : Ring) : Mat := reader s.plan.terms ρ (weightsOf s.plan.terms ρ s.me)
def padded (ρ : Ring) (bits : ℕ) (x : Grid) (pads : List Source) : Option Sending :=
  (fun y => (y.1.text ρ bits, y.2)) <$> underPads ρ s.me pads x
/-- Points by elements, or the terms of their values under pads. -/
def either (values : Prop) (ρ : Ring) (bits : ℕ) (x : Grid) (pads : List Source) : Option Sending :=
  if values then s.padded ρ bits ((s.terms ρ).times x) pads else some (x.text ρ bits, pads)
/-- The message of one place. -/
def place (st : Step) (pads : List Source) : Option Sending :=
  let (P, ρ, n) := (s.plan, st.ring, st.count.val)
  match st.kind with
  | .Gate w => s.either P.values ρ (bitsOf ρ) ((form ρ s.points st.form n).addScaled (wordsIn s.drafts w (if P.values then 0 else 1) n) (-1)) pads
  | .Lift m rho formed w zero _ => do
    let x := gridAt s.points rho.val
    let bit := (form .Bit s.points st.form n).addScaled (if zero = none then parity ρ x else wordsIn s.drafts w 1 n) 1
    let a ← if formed then s.either (zero = none) .Bit 1 bit pads else some ([], pads)
    let square := x.addScaled (.ofPoints ρ x.count fun i => x.point ρ 0 i * x.point ρ 0 i) 1
    let b ← s.either (zero = none) ρ m.val ((zero.map fun z => square.addScaled (wordsIn s.drafts z 0 n) (-1)).getD square) a.2
    pure (a.1 ++ b.1, b.2)
  | .Values t w =>
    let x := ((s.terms ρ).keep (sentPlanes P st)).times (form ρ s.points st.form n)
    let masks := wordsIn s.drafts w 0 (countAt P st.out)
    s.padded ρ (bitsOf ρ) (if t = .Packed ∨ Widens t then
        let y := (seats P.terms ρ t (weightsOf P.terms ρ s.me)).times masks
        { x with val := fun v i => x.val v i - y.val (seat t n v i).1 (seat t n v i).2 }
      else fromWires ρ t x (((s.terms ρ).keep (heldPlanes st)).times masks) (-1)) pads
/-- The streams of pads of a round of places, if the last class or the plan sends by values. -/
def pads (k : Keys) : List Source :=
  if s.plan.values ∨ ∃ c ∈ (classes s.plan s.round).getLast?, c.kind = 2 then padsOf k s.round s.view else []
/-- The places of the round, in the order of their classes. -/
def places (k : Keys) : Option Bits :=
  (·.1) <$> ((classes s.plan s.round).flatMap (·.steps)).foldlM (init := ([], s.pads k))
    fun (x : Sending) i => (fun y => (x.1 ++ y.1, y.2)) <$> s.place (stepAt s.plan i) x.2
/-- Terms of the check under the pads of the round. -/
def sums (k : Keys) (v : List Vector) : Option Bytes :=
  (fun x => textBytes x.1) <$> v.foldlM (init := ([], padsOf k s.round s.view)) fun (x : Sending) y => match y with
    | some (ρ, g) => (fun z => (x.1 ++ z.1, z.2)) <$> s.padded ρ (bitsOf ρ) g x.2
    | none => some x
/-- Each Y less its cover. -/
def opening (c : Proving) : Bits := ((rowsIn s.plan).zip c.opened).flatMap fun x =>
  (x.2.grid.addScaled (wordsIn s.drafts x.1.2.cover 0 (degreeOf x.1.1)) (-1)).text x.1.1 (bitsOf x.1.1)
/-- **The message of the round,** or none at the pass. -/
def send (k : Keys) (fresh : Bytes) : Option (Option Bytes × Party) :=
  let (P, c) := (s.plan, s.prover.getD []); let σ := stage P s.round
  match σ with
  | .Over => some (none, s)
  | .Deal => some (some [], s)
  | .Places => (fun l => (some ((if s.round = 2 then macsTo k 1 s.view else []) ++ textBytes l), s)) <$> s.places k
  | .Notes => let note := short fresh "large-engine/note" (s.view ++ le 1 (numberAt P.terms s.me) ++ s.keys); some (some note, { s with note })
  | .Level l => let y := c.level P s.points s.me l.val; (fun b => (some b, { s with prover := some y.2 })) <$> s.sums k y.1
  | .Echo => some (some (macsTo k 2 s.view), s)
  | .Form => (fun listed => (some (listSent k (s.listNamed σ) listed ++ textBytes (s.opening c)), { s with listed })) <$>
      formPoints P s.points s.me s.view
  | .Blind => (fun b => (some b, s)) <$> s.sums k (c.blind P s.points s.me s.last)
  | .Last => let listed := (rowsIn P).map fun x => s.points.getD x.2.last.val none
    some (some (listSent k (s.listNamed σ) listed), { s with listed })
/-- **A step** on the keys of the start, and on bytes that are not all zero, takes the reply and gives the next message. -/
def step (k : Keys) (b fresh : Bytes) : Try (Option Bytes × Party) := do
  need (storedOf k = s.keys ∧ ¬ Unfilled fresh) .Order
  let x ← s.take k b
  drawn (send { x with round := x.round + 1 } k fresh)
def Passed : Prop := stage s.plan s.round = .Over

/-- **The sizes of what a party holds.** Before round r the vectors stand that earlier rounds have made. -/
structure Ready : Prop where
  plan : Formed s.plan ∧ s.me < s.plan.terms.n.val ∧ 1 ≤ s.round ∧ s.round ≤ rounds s.plan + 1
  bytes : s.view.length = 64 ∧ s.note.length = 32
  points : Filled s.plan s.points fun i => (nodeAt s.plan i).ready.val < s.round ∧ (s.round = 1 → (nodeAt s.plan i).op = .Given)
  drafts : ¬ s.Passed → s.drafts.length = s.plan.pools.val.length + 1 ∧
    (∀ k < s.plan.pools.val.length, List.Forall₂ (fun v (x : Ring × Option supply.Kind) => Sized v x.1 (coords x.1) (poolAt s.plan k).2.val)
      (s.drafts.getD k []) (partsOf (poolAt s.plan k).1)) ∧
    List.Forall₂ (fun i v => let n := nodeAt s.plan i; Sized v n.ring (coords n.ring) n.count.val) (chosenAt s.plan)
      (s.drafts.getD s.plan.pools.val.length [])
  prover : s.prover.isSome ↔ s.plan.last.val + 1 < s.round ∧ ¬ s.Passed
  listed : Light s.listed
  last : stage s.plan s.round = .Last → List.Forall₂ (fun x v => Sized v x.1 1 (degreeOf x.1)) (rowsIn s.plan) s.last
end Party

/-! ## Readings -/
/-- The code holds the state s. sent says that the terms of a level have gone out. -/
structure IsParty (r : run.Run) (s : Party) (sent : Prop := s.round + 3 < rounds s.plan) : Prop where
  names : r.plan = s.plan ∧ r.me.val = s.me ∧ bytes r.keys.val.val = s.keys ∧ r.round.val = s.round ∧ r.stopped = false
  bytes : bytes r.view.val = s.view ∧ bytes r.note.val = s.note
  points : AreData r.points.val s.points
  drafts : List.Forall₂ (fun a b => AreData a.val b) r.drafts.val s.drafts
  turns : TurnsOk s.plan.terms r.turns ∧ r.turns.val.length ≤ 16 * callsBefore s.plan s.round
  prover : match r.prover, s.prover with
    | some x, some c => Proves s.plan s.me x c (min (s.round - s.plan.last.val - 2) (levels s.plan)) sent
    | none, none => True
    | _, _ => False
  lists : AreData r.listed.val s.listed ∧ AreData r.last.val s.last
/-- A run that a refusal has ended. It holds no point, draft or part of the check. -/
structure Dropped (r : run.Run) : Prop where
  stopped : r.stopped = true ∧ Formed r.plan ∧ r.round.val < 2 ^ 40
  empty : r.points.val = [] ∧ r.drafts.val = [] ∧ r.listed.val = [] ∧ r.last.val = [] ∧ r.prover = none
/-- Keys in shape that have the digest of the run also have its terms and rank. Owned says when this holds. -/
def Party.Owns (s : Party) (k : Keys) : Prop := Fit k ∧ (storedOf k = s.keys → k.terms = s.plan.terms ∧ k.me.val = s.me)

/-! ## Claims -/
/-- **The start** returns on all requests and salts, and on all points and values of the caller, if no stream runs dry. -/
def Starts : Prop := Words64 → ∀ k P (q : Request) salt (given chosen : alloc.vec.Vec base.Data) (fresh : Array U8 32#usize),
  Fit k → Formed P → q.body.val.length < 2 ^ 56 →
  (∀ G C, AreData given.val G → AreData chosen.val C →
    Follows (fun a b => IsParty a.1 b.1 ∧ b.1.Ready ∧ bytes a.2.val = b.2) (run.Run.start k P q salt (given, chosen) fresh)
      (Party.start k P q salt G C (bytes fresh.val))) ∧
  (¬ (∃ G C, AreData given.val G ∧ AreData chosen.val C) → run.Run.start k P q salt (given, chosen) fresh = .ok (.Err .Order))
/-- **A step** on keys that the run owns returns on all replies, if no stream runs dry. A refusal ends the run, but for a call after the pass, which changes nothing. -/
def Steps : Prop := Words64 → ∀ r k (b : Slice U8) (fresh : Array U8 32#usize), b.val.length < 2 ^ 56 →
  (Dropped r → run.Run.step r k b fresh ⦃ o r' => o = .Err .Order ∧ Dropped r' ⦄) ∧
  ∀ s, IsParty r s → s.Ready → (s.Passed → run.Run.step r k b fresh = .ok (.Err .Order, r)) ∧
    (¬ s.Passed → s.Owns k → ∀ y, (s.step k (bytes b.val) (bytes fresh.val)).run = some y → run.Run.step r k b fresh ⦃ o r' => match y with
      | .ok y => (∃ m, o = .Ok m ∧ m.map (bytes ·.val) = y.1) ∧ IsParty r' y.2 ∧ y.2.Ready
      | .error e => o = .Err e ∧ Dropped r' ⦄)
/-- **A run owns all keys in shape, unless two strings have one digest.** The start keeps the terms, the rank and the digest of its keys k₀, and
steps change none of them. -/
def Owned : Prop := (∀ k P q salt G C fresh y, (Party.start k P q salt G C fresh).run = some (.ok y) →
    k.terms = y.1.plan.terms ∧ k.me.val = y.1.me ∧ storedOf k = y.1.keys) ∧
  (∀ (s : Party) k b fresh y, (s.step k b fresh).run = some (.ok y) → y.2.plan = s.plan ∧ y.2.me = s.me ∧ y.2.keys = s.keys) ∧
  ∀ (s : Party) k k₀, Fit k → Fit k₀ → k₀.terms = s.plan.terms → k₀.me.val = s.me → storedOf k₀ = s.keys →
    s.Owns k ∨ keptKeys k ≠ keptKeys k₀ ∧ storedOf k = storedOf k₀
/-- **Places by values send under pads.** For such a place, and for each gate and lift of a plan by values, the round has one stream for each
holder, and the place sends planes that are fixed before the streams, under the pads of these streams. A lift with a form reads them twice in turn, and one with no form once. -/
def Padded : Prop := ∀ (s : Party) k, Formed s.plan → ∀ i ∈ (classes s.plan s.round).flatMap (·.steps), let st := stepAt s.plan i
  (s.plan.values ∨ ∃ t w, st.kind = .Values t w) → s.pads k = padsOf k s.round s.view ∧ (s.pads k).length = k.terms.n.val ∧
  match st.kind with
  | .Lift m _ formed .. => ∃ x x', ∀ pads, s.place st pads = do
      let a ← if formed then s.padded .Bit 1 x pads else some ([], pads)
      let b ← s.padded st.ring m.val x' a.2
      pure (a.1 ++ b.1, b.2)
  | _ => ∃ x, ∀ pads, s.place st pads = s.padded st.ring (bitsOf st.ring) x pads
/-- **Points and the digest** can be read after the pass alone, and then all points stand. A caller reads open vectors alone. -/
def Outputs : Prop := Words64 → ∀ r (w : Usize),
  (Dropped r → run.Run.output r w = .ok (.Err .Order) ∧ run.Run.digest r = .ok (.Err .Order)) ∧
  ∀ s, IsParty r s → s.Ready → (s.Passed → Stands s.plan s.points) ∧
    run.Run.output r w ⦃ o => Matches IsData o (if s.Passed ∧ Open s.plan w then .ok (s.points.getD w.val none) else .error .Order) ⦄ ∧
    run.Run.digest r ⦃ o => Matches (fun a b => bytes a.val = b) o (if s.Passed then .ok s.view else .error .Order) ⦄

end Refine.LargeEngine
