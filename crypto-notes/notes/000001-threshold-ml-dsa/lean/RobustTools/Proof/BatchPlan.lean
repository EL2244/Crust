import RobustTools.Statement.BatchSimulator
import SeedEngine.Proof.Game.Top
/-! The plan for batches. The engine gets further calls, which its parties and its simulator answer alike off the bad events. A layer
over these calls plays tallies, locks and openings. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]

variable (G) in
/-- The calls of the wider engine. -/
inductive Plus
  | hash (z : G.Hash) | fix (k : G.Program → G.Table) | draw (i : G.H) | start (i : G.H) (x : G.Name) (priv : G.Priv)
  | result (i : G.H) (n : ℕ) | enter (i : G.H) (n : ℕ) | hear (i : G.H) (n : ℕ) (e : G.Str) | probe (i : G.H) (P : G.Program) (v : G.View)
  | finish (i : G.H) (n : ℕ) | track (P : G.Program) (rid : G.Dg) | spoil (P : G.Program) (rid : G.Dg) | look | clash
@[reducible] def Plus.Ans : Plus G → Type
  | .hash z => Setting.Hash.Ans G z
  | .fix _ | .finish .. => Unit
  | .draw _ => Option G.Dg
  | .start .. => Option (ℕ × G.Request × G.Dg)
  | .result .. => Option G.Result
  | .enter .. | .hear .. => Option (G.View × Option G.Msg)
  | .probe .. | .clash => Prop
  | .track .. => Option G.Track
  | .spoil .. => Option ((G.Sets → G.Stream) × G.Cars × (G.H → Option G.Priv))
  | .look => G.H → ℕ → G.Mirror

variable (G) in
/-- The spoiled names, and the views on which a probe has passed. -/
structure Aux where (spoiled : G.Dg → Prop) (good : G.View → Prop)
def Aux.start : Aux G := ⟨fun _ => False, fun _ => False⟩
/-- All honest preparers run on the name. -/
def AllIn (runs : G.H → ℕ → G.Mirror) (P : G.Program) (rid : G.Dg) : Prop :=
  (P.preparers \ G.corrupt).Nonempty ∧ ∀ j ∈ P.preparers \ G.corrupt, ∃ n, ∃ c ∈ copied (runs j n), c.req.prog = P ∧ c.view.rid = rid
/-- A track that holds the points of the chosen set and the known values alone. -/
def thin (rid : G.Dg) (car : G.H → G.Cars) (vals : G.Vals) : G.Track :=
  ⟨fun l => if l ∈ G.plus.1 then car l else 0, vals, fun _ => none, ⟨rid, []⟩, False, 0, 0, fun _ => none, none⟩
/-- What a spoil shows: the streams, the carried values and the private values of honest preparers. -/
def told (P : G.Program) (T : G.Track) : Option ((G.Sets → G.Stream) × G.Cars × (G.H → Option G.Priv)) :=
  T.spoil.map fun W => (W.1.t, W.1.car, fun j => if j ∈ P.preparers \ G.corrupt then some (W.2 j) else none)
/-- What a run has sent, with its view. -/
def spoken (o : G.Sent) (r : G.Mirror) : Option (G.View × Option G.Msg) :=
  match o, r with
  | .round m, .live c => some (c.view, some m)
  | .verdict _, .live c => some (c.view, none)
  | _, _ => none

/-! ## The parties -/

def mirror : G.Run → G.Mirror
  | .unused => .unused | .joining L => .joining (copy L) | .live L => .live (copy L) | _ => .over
def living : G.Run → Option G.Live | .joining L | .live L => some L | _ => none
/-- A run of the party on the name. -/
def runOn (s : G.Real) (rid : G.Dg) (j : G.H) : Option G.Live :=
  if h : ∃ L, (∃ n, living (s.runs j n) = some L) ∧ L.view.rid = rid then some h.choose else none
/-- The value at a point of the polynomial through the honest points of a carried wire. -/
def carAt (s : G.Real) (P : G.Program) (rid : G.Dg) (k : G.S) (a : G.Car k) (z : (G.kind k).P) : (G.kind k).P :=
  lagrange (G.kind k).pts.x (P.preparers \ G.corrupt) (fun j => ((runOn s rid j).map (·.car k a)).getD 0) z
def carOf (s : G.Real) (P : G.Program) (rid : G.Dg) : G.Cars := fun k a =>
  ((P.reads k a).map fun b => carAt s P rid k a ((G.kind k).slot b.slot)).getD 0
/-- Apart from the hidden streams, the state is that behind a state of the middle game that meets its invariant. -/
def Sane (X : G.Profile) (M : G.Program → G.Matching) (s : G.Real × Tape G) : Prop :=
  ∃ m Γ u, Inv X M m Γ none ∧ (realOf m Γ u).1 = { s.1 with hid := (realOf m Γ u).1.hid } ∧ Swap.wipe m.2.2 = Swap.wipe s.2

variable (y₀ : G.Entry) (X : G.Profile) (M : G.Program → G.Matching)
/-- The parties of the wider engine, on the tape. -/
def plusReal : (c : Plus G) → (G.Real × Tape G) × Aux G → PMF (c.Ans × (G.Real × Tape G) × Aux G)
  | .hash z, (s, a) => (realHost X (.hash z) s).map fun r => (r.1, r.2, a)
  | .fix k, (s, a) => (realHost X (.fix k) s).map fun r => (r.1, r.2, a)
  | .draw i, (s, a) => (realHost X (.draw i) s).map fun r => (r.1, r.2, a)
  | .start i x priv, (s, a) => (realHost X (.start i x priv) s).map fun r =>
      (r.1.bind fun o => (X.parse x).map fun y => (s.1.count i, y, o.1), r.2, a)
  | .result i n, (s, a) => .pure ((s.1.runs i n).result, s, a)
  | .enter i n, (s, a) => match s.1.runs i n with
    | .joining L => if ¬ a.spoiled L.view.rid ∧ AllIn (fun j k => mirror (s.1.runs j k)) L.req.prog L.view.rid then
        (realHost X (.join i n (∑ j ∈ L.req.prog.targets.erase i, (s.1.table L.req.prog).join L.view.rid j i) fun _ => y₀) s).map fun r =>
          (spoken r.1 (mirror (r.2.1.runs i n)), r.2, a)
      else .pure (none, s, a)
    | _ => .pure (none, s, a)
  | .hear i n e, (s, a) => match s.1.runs i n with
    | .live L => if ¬ a.spoiled L.view.rid then (realHost X (.reply i n e y₀) s).map fun r =>
          (spoken r.1 (mirror (r.2.1.runs i n)), (if r.2.1.runs i n = .stopped then s.1 else r.2.1, r.2.2), a)
      else .pure (none, s, a)
    | _ => .pure (none, s, a)
  | .probe i P v, (s, a) =>
    let ok := ¬ a.spoiled v.rid ∧ AllIn (fun j k => mirror (s.1.runs j k)) P v.rid ∧ (∃ n L, s.1.runs i n = .live L ∧ L.view = v) ∧
      v.len = P.last ∧ (∀ j ∈ P.preparers \ G.corrupt, ∃ k L, s.1.runs j k = .live L ∧ L.view = v) ∧
      ∀ c ∈ X.rings P, ∀ t, ∑ b, P.tested c none (values P v.rid (s.1.table P) (carOf s.1 P v.rid)) v.seen t b = 0
    .pure (ok, s, { a with good := fun v' => a.good v' ∨ (ok ∧ v' = v) })
  | .finish i n, (s, a) => match s.1.runs i n with
    | .live L => if ¬ a.spoiled L.view.rid ∧ a.good L.view then
        (realHost X (.verdict i n (-L.toward X (s.1.table L.req.prog) i i)) s).map fun r => (r.1, r.2, a) else .pure ((), s, a)
    | _ => .pure ((), s, a)
  | .track P rid, (s, a) => .pure (if AllIn (fun j k => mirror (s.1.runs j k)) P rid then
      some (thin rid (fun l k b => if (P.reads k b).isSome then carAt s.1 P rid k b ((G.kind k).pts.x l) else 0)
        (P.open' fun k b => (P.reads k b).map fun _ => carOf s.1 P rid k b)) else none, s, a)
  | .spoil P rid, (s, a) => .pure (if ¬ a.spoiled rid ∧ AllIn (fun j k => mirror (s.1.runs j k)) P rid then
      (some ((s.1.table P).src rid, carOf s.1 P rid, fun j => (runOn s.1 rid j).map (·.priv)), s,
        { a with spoiled := fun n => a.spoiled n ∨ n = rid })
    else (none, s, a))
  | .look, (s, a) => .pure (fun j k => mirror (s.1.runs j k), s, a)
  | .clash, (s, a) => .pure (¬ Sane X M s, s, a)
/-- The first state on the hidden streams. -/
def realFirst (t : G.Table) : G.Real :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩
def runReal {α : Type} (p : Prog (Plus G) Plus.Ans α) : PMF (α × (G.Real × Tape G) × Aux G) :=
  (unif G.Table).bind fun t => lawWith (plusReal y₀ X M) p ((realFirst t, Tape.first), .start)

/-! ## The simulator -/

/-- The answers of the simulator over the functionality. -/
def plusFront : (c : Plus G) → G.Sim × Aux G → Prog G.Both (Both.Ans G) (c.Ans × G.Sim × Aux G)
  | .hash z, s => (·, s) <$> call (Sum.inr (Adv.hash z))
  | .fix k, (s, a) => (fun r => (r.1, r.2, a)) <$> Setting.front X M (.fix k) s
  | .draw i, (s, a) => (fun r => (r.1, r.2, a)) <$> Setting.front X M (.draw i) s
  | .start i x priv, (s, a) => do
    let o : Option (G.Dg × ℕ) ← call (Sum.inl (User.start i x priv))
    match o, X.parse x with
    | some (rid, n), some y => (fun r => (some (n, y, rid), r.2, a)) <$> acts (Setting.simulator X M (.started i n x rid) s)
    | _, _ => pure (none, s, a)
  | .result i n, s => (·, s) <$> call (Sum.inl (User.result i n))
  | .enter i n, (s, a) => match s.runs i n with
    | .joining c => if ¬ a.spoiled c.view.rid ∧ AllIn s.runs c.req.prog c.view.rid ∧ s.tracks c.view.rid ≠ none then
        (fun r => (spoken r.1 (r.2.runs i n), r.2, a)) <$> Setting.front X M (.join i n (macs s i c) fun _ => y₀) s
      else pure (none, s, a)
    | _ => pure (none, s, a)
  | .hear i n e, (s, a) => match s.runs i n with
    | .live c => if ¬ a.spoiled c.view.rid then do
        let _ ← call (Sum.inl (User.give i n fun _ => y₀))
        (fun r => (spoken r.1 (r.2.runs i n), r.2, a)) <$> acts (takes X M s i n c e)
      else pure (none, s, a)
    | _ => pure (none, s, a)
  | .probe i P v, (s, a) =>
    let ok := ¬ a.spoiled v.rid ∧ AllIn s.runs P v.rid ∧ (∃ n c, s.runs i n = .live c ∧ c.view = v) ∧ v.len = P.last ∧
      Others P.preparers i (s.told v.now) ∧ ∃ T ∈ s.tracks v.rid, T.Sound (M P) P (s.table P) v (s.sums P T v)
    pure (ok, s, { a with good := fun v' => a.good v' ∨ (ok ∧ v' = v) })
  | .finish i n, (s, a) => match s.runs i n with
    | .live c => if ¬ a.spoiled c.view.rid ∧ a.good c.view then
        (fun r => (r.1, r.2, a)) <$> Setting.front X M (.verdict i n (sums s i c)) s else pure ((), s, a)
    | _ => pure ((), s, a)
  | .track P rid, (s, a) => pure (if AllIn s.runs P rid then (s.tracks rid).map fun T => thin rid T.car T.vals else none, s, a)
  | .spoil P rid, (s, a) => match s.tracks rid with
    | some T => if ¬ a.spoiled rid ∧ AllIn s.runs P rid then
        (fun T' => (told P T', s, { a with spoiled := fun n => a.spoiled n ∨ (T'.spoil.isSome ∧ n = rid) })) <$>
          acts (Setting.spoils (M P) P (s.table P) rid { T with doomed := True })
      else pure (none, s, a)
    | none => pure (none, s, a)
  | .look, (s, a) => pure (s.runs, s, a)
  | .clash, s => pure (False, s)
def runIdeal {α : Type} (p : Prog (Plus G) Plus.Ans α) : PMF (α × G.Sim × Aux G) :=
  (func X M).law (p.serve (plusFront y₀ X M) (Sim₀, .start))

/-! ## The layer -/

section Layer
variable {E : Extra G} {Q : Type} {R : Q → Type} (up : (c : Plus G) → Prog Q R c.Ans)
/-- The state of the simulator of batches, in which the part of the engine holds the known streams and the copies of runs alone. The
flag tells whether a call has met a clash. -/
abbrev Lay (E : Extra G) := E.Sim × Prop
/-- The state with the newest copies and the flag. -/
def fresh (s : Lay E) : Prog Q R (Lay E) := do
  let runs ← up .look
  let b : Prop ← up .clash
  pure ({ s.1 with base := { s.1.base with runs := runs } }, s.2 ∨ b)
def keep (i : G.H) (s : E.Sim) : Option (G.View × Option G.Msg) → G.Program → Prog Q R E.Sim
  | some (v, some m), P => (fun z => { s with said := (i, v, z, m) :: s.said }) <$>
      (if v.len + 1 = P.tied + 4 ∧ i ∈ P.dealers then
        (·.2.1) <$> grow (fun z => up (.hash z)) v.now i (fun k _ => pure (m.part i k)) (parts (P.layers i)) else pure 0)
  | _, _ => pure s
def spoilsL (y : G.Request) (rid : G.Dg) (T : G.Track) (s : E.Sim) : Prog Q R E.Sim :=
  let _ := M
  if s.world rid ≠ none then pure s else do
    match ← up (.spoil y.prog rid) with
    | none => pure s
    | some (rest, car, priv) =>
      let known := s.base.table y.prog
      let u ← sample (given (unif G.Table) fun u => (u.mix known).src rid = rest ∧
        (∀ j v z m x, (j, v, z, m) ∈ s.said → v.rid = rid → priv j = some x →
          (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message (u.mix known) j E.entry z = m) ∧
        ∀ v ok, s.verdict rid = some (v, ok) → (ok ↔ ∀ c ∈ X.rings y.prog, testedOn (E := E) y.prog v (u.mix known, car) c = 0))
      pure { s with
        world := update s.world rid (some (u.mix known, car, T))
        runs := fun j n => s.runs j n <|> (copied (s.base.runs j n)).bind fun c =>
          if c.view.rid = rid then (priv j).map (rebuilt T car j c) else none }
def closesL (i : G.H) (u : Course G) (s : E.Sim) : Prog Q R (E.commits.Goal × E.Sim) :=
  let P := u.req.prog
  let v := u.view
  let spoiled (s : E.Sim) : E.commits.Goal := fun c => (s.world v.rid).map fun w =>
    let t := s.offset X w.2.2 true P v c
    (s.shown v.rid).elim (t, (Ideal.span (Set.range (testedOn (E := E) P v (w.1, w.2.1) c))).toAddSubgroup)
      fun β => (t + s.blinded P v (w.1, w.2.1) β c, ⊥)
  if s.world v.rid ≠ none then pure (spoiled s, s) else do
    match ← up (.track P v.rid) with
    | none => pure (fun _ => none, s)
    | some T =>
      let ok : Prop ← up (.probe i P v)
      let s := { s with verdict := update s.verdict v.rid (some (v, ok)) }
      if ok then pure (fun c => some (s.offset X T true P v c, ⊥), s) else (fun s => (spoiled s, s)) <$> spoilsL X M up u.req v.rid T s
/-- The simulator of batches, with the wider engine in place of the simulator of the engine. Each act ends with a look. -/
def layer : E.Core Q R (Lay E) :=
  let hash (z : G.Hash) : Prog Q R (Setting.Hash.Ans G z) := up (.hash z)
  let done {α : Type} (s : Lay E) (p : Prog Q R (α × E.Sim)) : Prog Q R (α × Lay E) := do
    let r ← p
    (r.1, ·) <$> fresh up (r.2, s.2)
  { fix k k' s := do
      let _ ← up (.fix k)
      fresh up ({ s.1 with base := { s.1.base with known := some (s.1.base.known.getD k) }, marks := some (s.1.marks.getD k') }, s.2)
    draw i s := done s ((·, s.1) <$> up (.draw i))
    start i x priv s := done s ((·, s.1) <$> up (.start i x priv))
    go i n s := done s <| match s.1.runs i n, s.1.base.runs i n with
      | some L, _ => (fun o => (o.1.getD 0, { s.1 with runs := Setting.put s.1.runs i n (some o.2) })) <$>
          (speaks (E := E) X L (s.1.table L.req.prog L.view.rid) i).via hash
      | none, .joining c => if s.1.world c.view.rid ≠ none then pure (0, s.1) else do
        let o ← up (.enter i n)
        ((o.bind (·.2)).getD 0, ·) <$> keep up i s.1 o c.req.prog
      | _, _ => pure (0, s.1)
    reply i n e s := done s <| match s.1.runs i n, s.1.base.runs i n with
      | some L, _ => (fun o => (o.1, { s.1 with runs := Setting.put s.1.runs i n (some o.2) })) <$>
          (hears (E := E) X L (s.1.table L.req.prog L.view.rid) i e).via hash
      | none, .live c => if s.1.world c.view.rid ≠ none then pure (none, s.1) else do
        let o ← up (.hear i n e)
        (o, ·) <$> keep up i s.1 o c.req.prog
      | _, _ => pure (none, s.1)
    entry m i _ check u s := do
      let a := frame (E := E) X check u.req.prog u.view
      let last := m.tally.Others (tag check u.view) a.P i
      let y ← done s (if check ∧ last then closesL X M up i u s.1 else pure (fun c => some (s.1.joined X u.req.prog u.view c, ⊥), s.1))
      let d ← sample (unif E.tallies.Entry)
      pure ((y.1.entry a.rings last (m.tally.total (tag check u.view) a.P i) d, last ∧ y.1.Tight a.rings), y.2)
    finish i n s := (·.2) <$> done s (match s.1.base.runs i n with
      | .live c => if s.1.world c.view.rid = none ∧ s.1.verdict c.view.rid = some (c.view, True) then (·, s.1) <$> up (.finish i n)
        else pure ((), s.1)
      | _ => pure ((), s.1))
    result i n _ := up (.result i n)
    shows m i n u s := done s do
      let T ← up (.track u.req.prog u.view.rid)
      let s ← T.elim (pure s.1) fun T => spoilsL X M up u.req u.view.rid T s.1
      let β ← sample (unveils X m u s)
      pure ((s.runs i n).map fun L => opened L (s.table u.req.prog u.view.rid) (Setting.pick β (s.bare.2 u.view.rid)) i,
        { s with shown := update s.shown u.view.rid (some β) })
    pads i r g u s := padsOf (s.1.table u.req.prog u.view.rid) i r g }
end Layer

variable {E : Extra G}
def simFirst (E : Extra G) : E.Sim := ⟨Sim₀, none, [], fun _ => none, fun _ => none, fun _ _ => none, fun _ => none⟩
/-- An environment under the layer, as a caller of the wider engine. The result holds the flag for a clash. -/
def layered {α : Type} (A : Prog E.Call (Call.Ans E) α) : Prog (Plus G) Plus.Ans (α × Prop) :=
  let up (c : Plus G) := call (R := Two Plus.Ans fun _ : E.Hash => G.Dg) (.inl c)
  aside (fun _ : E.Hash => unif G.Dg) <| (fun r => (r.1, r.2.2.2)) <$> A.serve (Extra.front X (fun z => up (.hash z))
    (fun z => call (R := Two Plus.Ans fun _ => G.Dg) (.inr z)) (layer X M up) True) (.start, simFirst E, False)

/-- The programs of the profile. -/
structure Fine (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  (ok : G.Ok) (profile : X.Ok M) (robust : ∀ x y, X.parse x = some y → Robust y.prog)
  (one : 1 ≤ E.least) (least : ∀ c, E.least ≤ residues (G.ring c).Λ) (entry : Subsingleton G.Entry) (read : Subsingleton G.Read)

/-- From the parties to the layer over the parties of the wider engine. -/
def ToLayer : Prop := ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching), Fine E X M →
  ∀ (α : Type) (A : Prog E.Call (Call.Ans E) α) (N : Extra.Counts), N.Bound A → ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) →
    mean (E.real X A) g ≤ mean (runReal E.entry X M (layered X M A)) (fun r => if r.1.2 then 1 else g r.1.1) +
      (E.commits.bound ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ + E.locks.bound N.latches N.readies)
/-- The wider engine under the layer: parties against simulator, within the bound of the engine. -/
def Across : Prop := ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching), Fine E X M →
  ∀ link : ℕ, (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog E.Call (Call.Ans E) α) (N : Extra.Counts), N.Bound A → ∀ g : α × Prop → ℝ≥0∞, (∀ a, g a ≤ 1) →
    mean (runReal E.entry X M (layered X M A)) (fun r => g r.1) ≤ mean (runIdeal E.entry X M (layered X M A)) (fun r => g r.1) +
      .ofReal (Setting.bound X (N.engine G) E.least link)
/-- The layer over the simulator of the wider engine is the simulator of batches. -/
def FromLayer : Prop := ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching), Fine E X M →
  ∀ (α : Type) (A : Prog E.Call (Call.Ans E) α), (runIdeal E.entry X M (layered X M A)).map (·.1) = (E.ideal X M A).map (·, False)

end RobustTools.Proof.Batch
