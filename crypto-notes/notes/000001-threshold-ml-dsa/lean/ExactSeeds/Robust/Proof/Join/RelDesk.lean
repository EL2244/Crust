import ExactSeeds.Robust.Proof.Join.RelNames
/-! # The simulated batches with true values, beside the same over the game with ideal batches -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
/-- The values of the outputs of a batch with the wires `held`. -/
def valueOf (B : J.E.Record) (held : Held (J.ρ h)) (gives : Part → ℕ → Prop) (s : SlotBatch.Prep.Ring) (x : J.E.Out s) :
    (J.E.kind s).P :=
  J.π.reading.wire B.req.prog ((SlotBatch.Prep.held J.D.A held).cut J.D.batch (J.π.reading.req B.req.prog) gives) s x
/-- The result comes from a pass on the name `rid`. -/
def PassedOn (d : J.Desk h) (j : J.E.H) (rid : J.E.Dg) (out : J.E.Result) : Prop :=
  ∃ B held y, d.state.1.records rid = some B ∧ d.state.2 rid = some (held, J.π.reading.gives B.req.prog out.shown) ∧
    B.first = some (out.digest, y) ∧ ∀ s x, out.held s x = (B.req.prog.out s x).map fun u =>
      ⟨u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩), (J.E.kind s).pts.fill ((J.E.kind s).slot u.wire.slot) J.E.plus.1
        (valueOf B held (J.π.reading.gives B.req.prog out.shown) s x) (y s x) j, none⟩
/-- Run `n` of holder `j` is on the name `rid`. -/
def RunsOn (d : J.Desk h) (j : J.E.H) (n : ℕ) (rid : J.E.Dg) : Prop :=
  match d.state.1.stand j n with
  | .joined r | .going r _ => r = rid
  | .over => True
  | .passed out => PassedOn d j rid out
  | .idle => False
/-- Facts on the world with true values that hold while no mark of a clash or a miss is set. -/
structure Tidy (w : J.Inner' h) (φ : Flags J) : Prop where
  named : ∀ rid B, w.desk.state.1.records rid = some B → w.desk.table (.name B.x) = some rid ∧ J.X.parse B.x = some B.req ∧
    w.desk.state.1.known ≠ none ∧ ∃ j, B.priv j ≠ none
  names : ∀ x x' rid, w.desk.table (.name x) = some rid → w.desk.table (.name x') = some rid → x = x'
  salts : ∀ j, (∀ g ∈ w.desk.state.1.salt j, g ∈ φ.salts ∧ j ∉ J.E.corrupt ∧ w.desk.state.1.known ≠ none) ∧ ∀ rid B, w.desk.state.1.records rid = some B → B.priv j ≠ none →
    j ∉ J.E.corrupt ∧ j ∈ B.req.prog.targets ∧ B.req.salt j ∈ φ.salts ∧ w.desk.state.1.salt j ≠ some (B.req.salt j)
  idle : ∀ j n, w.desk.state.1.count j < n ∨ (w.desk.state.1.count j = n ∧ w.desk.state.1.salt j ≠ none) →
    w.desk.state.1.stand j n = .idle
  pages : ∀ rid, w.pages rid ≠ none → ∃ B ∈ w.desk.state.1.records rid, B.Joined
  offers : ∀ g y, w.desk.offers g = some y → Used w.desk g ∧ ∃ B ∈ w.desk.state.1.records y.rid, B.Joined
  went : ∀ rid, (w.desk.went rid = none ↔ w.desk.state.2 rid = none) ∧
    ∀ g ∈ w.desk.went rid, ∃ y ∈ w.desk.offers g, y.rid = rid
  first : ∀ rid B, w.desk.state.1.records rid = some B → (B.spoiled → w.desk.state.2 rid ≠ none ∧ B.first = none) ∧
    ∀ g y, B.first = some (g, y) → w.desk.went rid = some g ∧ w.desk.state.1.made g ≠ none
  made : ∀ g f, w.desk.state.1.made g = some f → ∃ rid B held gives y, w.desk.state.1.records rid = some B ∧
    w.desk.state.2 rid = some (held, gives) ∧ B.first = some (g, y) ∧ ∀ s x, f s x = (B.req.prog.out s x).map fun u =>
      (u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩), valueOf B held gives s x)
/-- The run that a call is about. -/
def runOf : J.extra.Call → Option (J.E.H × ℕ)
  | .inr (.list i n _) | .inr (.reply i n _) | .inr (.ready i n _) => some (i, n)
  | _ => none
/-- How a call other than a start moves the world with true values. -/
structure Moves (c : J.extra.Call) (d d' : J.Desk h) : Prop where
  records : ∀ rid, (d'.state.1.records rid).map (fun B => (B.x, B.req, B.priv, B.car)) =
    (d.state.1.records rid).map fun B => (B.x, B.req, B.priv, B.car)
  held : ∀ rid y, d.state.2 rid = some y → d'.state.2 rid = some y
  first : ∀ rid B B', d.state.1.records rid = some B → d'.state.1.records rid = some B' → B'.first = B.first ∨
    (B.first = none ∧ ∃ i n y r out, c = .inr (.ready i n y) ∧ d.state.1.stand i n = .going rid r ∧ d'.state.1.stand i n = .passed out)
  others : ∀ j n, runOf c ≠ some (j, n) → d'.state.1.stand j n = d.state.1.stand j n
  runs : ∀ j n rid, RunsOn d j n rid → RunsOn d' j n rid
  passes : ∀ j n out, d'.state.1.stand j n = .passed out → d.state.1.stand j n = .passed out ∨ ∃ y, c = .inr (.ready j n y)
  count : ∀ j, (∀ i, c ≠ .inr (.draw i)) → d'.state.1.count j = d.state.1.count j ∧ d'.state.1.salt j = d.state.1.salt j
  known : (∀ t t', c ≠ .inr (.fix t t')) → d'.state.1.known = d.state.1.known
/-- A result without its points. -/
def hollowOut (o : J.E.Result) : J.E.Result := { o with held := fun s x => (o.held s x).map fun y => { y with point := 0 } }
/-- The state without the values of outputs, points, and carried values that have not shown. -/
def hollow (s : J.E.Func) : J.E.Func :=
  { s with
    records := fun rid => (s.records rid).map fun B => if B.spoiled then B else { B with car := 0 }
    made := fun g => (s.made g).map fun f k x => (f k x).map fun y => (y.1, 0)
    stand := fun i n => match s.stand i n with | .passed out => .passed (hollowOut out) | y => y }
/-- Two answers agree, up to the points in a result. -/
def Alike : (c : J.extra.Call) → Extra.Call.Ans J.extra c → Extra.Call.Ans J.extra c → Prop
  | .inr (.result ..), a, a' => ∃ o o', a = .result o ∧ a' = .result o' ∧ o'.map hollowOut = o.map hollowOut
  | _, a, a' => a' = a
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat}
/-- The state of the game with ideal batches. -/
abbrev Ideal (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) := G.Mem (rule J h) × Robust.State Γ (Held (rule J h)) × G.tallies.State
/-- The number in the ideal game of the batch with a name. -/
def numberOf (names : List (J A).E.Name) (d : (J A).Desk (h A)) (rid : (J A).E.Dg) : Option ℕ :=
  (d.state.1.records rid).map (names.idxOf ·.x)
/-- The carried values that the nonces `y` give. -/
def carsOf (B : (J A).E.Record) (y : ℕ → Vec 5 ℤ) : (J A).E.Cars
  | .large, c => if (B.req.prog.reads .large c).isSome then (J A).D.toQ (y c.1 c.2) else 0
  | _, _ => 0
/-- The world `w` with true values, beside the reduction `k` over the ideal game `x`. -/
structure Desks (w : (J A).Inner' (h A)) (k : Clerk J h A) (x : Ideal J h) : Prop where
  same : k.inner.sim = w.sim ∧ k.inner.pages = w.pages ∧ k.inner.tape = w.tape ∧ k.inner.desk.table = w.desk.table ∧
    k.inner.desk.offers = w.desk.offers ∧ k.inner.desk.went = w.desk.went ∧ hollow k.inner.desk.state.1 = hollow w.desk.state.1
  held : ∀ rid, (k.inner.desk.state.2 rid).map (·.2) = (w.desk.state.2 rid).map (·.2) ∧
    ∀ B ∈ w.desk.state.1.records rid, B.spoiled →
      (k.inner.desk.state.2 rid).map (·.1.spoils 0) = (w.desk.state.2 rid).map (·.1.spoils 0)
  names : k.names.Nodup ∧ x.2.1.batches.length = k.names.length ∧ x.1.reqs = x.2.1.batches.map (·.req) ∧
    ∀ rid B, w.desk.state.1.records rid = some B → B.x ∈ k.names
  request : ∀ (b : ℕ) y, k.names[b]? = some y → ∃ T ∈ x.2.1.batches[b]?, (J A).request y b (numberOf k.names w.desk) = some T.req
  stage : ∀ (b : ℕ) (T : Protocol.Batch Γ.N), x.2.1.batches[b]? = some T → (x.1.passed b ↔ T.passed = true) ∧ (T.spoiled = true ∨ T.passed = true → T.going = true) ∧
    (T.going = true → ∃ rid, numberOf k.names w.desk rid = some b) ∧
    ∀ rid B, w.desk.state.1.records rid = some B → k.names.idxOf B.x = b → (T.going = true ↔ w.desk.state.2 rid ≠ none) ∧
      (T.spoiled = true ↔ B.spoiled) ∧ (T.passed = true → B.first ≠ none) ∧ x.1.digest b = (w.desk.went rid).map (J A).digest
  blank : ∀ b : ℕ, (∀ T ∈ x.2.1.batches[b]?, T.going = false) → ¬ x.1.passed b ∧ x.1.digest b = none
  count : x.2.1.count = ((x.2.1.batches.filter (·.going)).map (·.req.attempts.length)).sum
  known : (x.1.known = none ↔ k.known = none) ∧ (w.desk.state.1.known ≠ none → k.known ≠ none) ∧
    (k.known ≠ none → x.1.streams.word = k.streams.word ∧ x.1.streams.tally = k.streams.tally) ∧
    ∀ g, x.1.shown ((J A).digest g) → w.desk.offers g ≠ none
  offers : ∀ g, match w.desk.offers g with
    | none => x.1.offers ((J A).digest g) = none
    | some y => let t := k.streams; k.known ≠ none ∧ ∃ B ∈ w.desk.state.1.records y.rid,
      x.1.offers ((J A).digest g) = some ⟨k.names.idxOf B.x, ⟨A, y.z, (J A).π.reading.req B.req.prog⟩, y.named,
        fun i => t.mask ((J A).digest y.rid, i),
        fun i => t.blind (((J A).digest y.rid, i.1), i.2)⟩ ∧ ∀ i, x.1.streams.mask ((J A).digest g, i) = t.mask ((J A).digest y.rid, i) ∧
        ∀ n, x.1.streams.blind (((J A).digest g, i), n) = t.blind (((J A).digest y.rid, i), n)
  /-- Carried parts come from batches that went on, and the record holds their values. -/
  carried : ∀ rid B (T : Protocol.Batch Γ.N), w.desk.state.1.records rid = some B → x.2.1.batches[k.names.idxOf B.x]? = some T →
    B.car = carsOf B (Batch.heldParts x.2.1.values T.req) ∧ ∀ (a : ℕ) p q,
      ((J A).π.reading.req B.req.prog).attempts[a]? = some p → T.req.attempts[a]? = some q → ∀ y ∈ [(p.1, q.1), (p.2, q.2)],
        y.1.1 ≠ 0 → y.2.1 ≠ k.names.idxOf B.x ∧ ∃ T' ∈ x.2.1.batches[y.2.1]?, T'.going = true
  /-- The ideal game holds the values of each batch that went on. -/
  values : ∀ rid B (T : Protocol.Batch Γ.N) held gives, w.desk.state.1.records rid = some B → x.2.1.batches[k.names.idxOf B.x]? = some T →
    w.desk.state.2 rid = some (held, gives) →
    let b := k.names.idxOf B.x
    (∀ j, x.2.1.values.kept (b, j) = held.kept (0, j) ∧ x.2.1.values.fresh (b, j) = held.fresh (0, j) ∧
      x.2.1.values.gate (b, j) = held.gate (0, j) ∧ x.2.1.values.slot (b, j) = held.slot (0, j) ∧
      x.2.1.values.parts (b, j) = T.req.attempts.getD j default ∧
      (j < T.req.attempts.length → modq (x.2.1.values.nonce (b, j)) = modq (held.nonce (0, j)))) ∧
    ∃ m ζ ω, x.2.1.values.spoils b = some (m, ζ, ⟨A, ω⟩) ∧
      held.spoils 0 = some (residues ((J A).π.reading.req B.req.prog) m, ζ, ω) ∧ B.car = carsOf B m.nonces
/-- The ideal game lets each batch go on that all honest targets have joined, within the cap. -/
structure Room (cap : ℕ) (w : (J A).Inner' (h A)) (k : Clerk J h A) (x : Ideal J h) : Prop where
  joined : ∀ rid B (T : Protocol.Batch Γ.N), w.desk.state.1.records rid = some B → B.Joined → x.2.1.batches[k.names.idxOf B.x]? = some T →
    2 * Γ.f + 1 ≤ #T.req.prep ∧ ∀ j ∈ T.req.prep, j ∉ G.corrupt → (x.2.1.party j).joined (k.names.idxOf B.x) ≠ none
  cap : ∀ F : Finset ℕ, (∀ b ∈ F, ∃ rid B, w.desk.state.1.records rid = some B ∧ B.Joined ∧ k.names.idxOf B.x = b) →
    ∑ b ∈ F, (x.2.1.batches[b]?.elim 0 (·.req.attempts.length)) ≤ cap
/-- A call of the engine leaves these parts of the ideal game as they are. -/
structure Still (x x' : Ideal J h) : Prop where
  mem : x'.1.named = x.1.named ∧ x'.1.reqs = x.1.reqs ∧ x'.1.passed = x.1.passed ∧ x'.1.tasks = x.1.tasks ∧ x'.1.ended = x.1.ended
  state : x'.2.1.party = x.2.1.party ∧ x'.2.1.signed = x.2.1.signed ∧ x'.2.1.given = x.2.1.given ∧ x'.2.2 = x.2.2 ∧
    x'.2.1.batches.map (fun T => (T.req, T.passed)) = x.2.1.batches.map fun T => (T.req, T.passed)
end ExactSeeds.Robust.Join.Proof
