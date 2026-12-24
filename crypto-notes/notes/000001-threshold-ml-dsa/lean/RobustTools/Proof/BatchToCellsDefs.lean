import RobustTools.Proof.BatchToFacts
import RobustTools.Proof.BatchCells
/-! The worlds with goals from values as callers of the box of cells: the engine and the layer read the hidden streams by calls. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G}

variable (G) in
/-- All streams under one digest. -/
abbrev Cell := (G.Sets → G.Stream) × (G.Sets → G.Side) × (G.Sets → G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ) × (G.H → G.H → G.Mac) ×
  (ZMod (2 ^ 16) → Sym2 G.H → G.Msg) × (G.H → Sym2 G.H → G.Ver) × (ZMod (2 ^ 16) → Finset G.H → (b : G.Bundle) → (G.carrier b).T)
variable (G) in
def split : G.Table ≃ (G.Dg → Cell G) where
  toFun t g := (t.src g, t.side g, t.blind g, t.join g, (t.pad · g), t.verdict g, (t.cover · g))
  invFun c := ⟨fun g => (c g).1, fun g => (c g).2.1, fun g => (c g).2.2.1, fun g => (c g).2.2.2.1, fun r g => (c g).2.2.2.2.1 r,
    fun g => (c g).2.2.2.2.2.1, fun r g => (c g).2.2.2.2.2.2 r⟩
  left_inv _ := rfl
  right_inv _ := rfl

inductive Kd | msg | part | prop | result | blinds | opened | pads | rest
variable (E) in
@[reducible] def Ty : Kd → Type
  | .msg => G.Msg | .part => G.K.Λ × G.K.Λ | .prop => Prop | .result => G.Result | .blinds => E.tallies.Blinds
  | .opened => E.Opened | .pads => Pads G | .rest => G.Sets → G.Stream
variable (E) in
abbrev BoxAsk := Cells.Ask G.Table G.Dg G.Dg (Ty E)
variable (G) in
abbrev Bx := Cells.Box G.Table G.Dg G.Dg

/-! ## Sending, with reads -/

variable (E) in
/-- A read of the streams. -/
structure Rd where (k : Kd) (S : Set G.Dg) (φ : G.Table → Ty E k)
variable (E) in
abbrev Mixed := Prog (G.Hash ⊕ Rd E) (Two (Setting.Hash.Ans G) fun r => Ty E r.k)
def hashP (z : G.Hash) : Mixed E (Setting.Hash.Ans G z) := call (R := Two (Setting.Hash.Ans G) fun r : Rd E => Ty E r.k) (.inl z)
def readP (r : Rd E) : Mixed E (Ty E r.k) := call (R := Two (Setting.Hash.Ans G) fun r : Rd E => Ty E r.k) (.inr r)
def speaksP (L : G.Live) (tbl : G.Table → G.Table) (j : G.H) : Mixed E (Option G.Msg × G.Live) :=
  let P := L.req.prog
  let S : Set G.Dg := {L.view.rid, L.view.now}
  if L.view.len < P.last then do
    let z ← (if L.view.len + 1 = P.tied + 4 ∧ j ∈ P.dealers then (·.2.1) <$> grow hashP L.view.now j
      (fun i z => readP ⟨.part, S, fun t => (L.message (tbl t) j E.entry z).part j i⟩) (parts (P.layers j)) else pure 0)
    let m : G.Msg ← readP ⟨.msg, S, fun t => L.message (tbl t) j E.entry z⟩
    pure (some m, { L with sent := m })
  else pure (none, L)
def hearsP (X : G.Profile) (L : G.Live) (tbl : G.Table → G.Table) (j : G.H) (e : G.Str) :
    Mixed E (Option (G.View × Option G.Msg) × G.Live) := do
  match ← advance hashP X L.req.prog j L.view L.sent e with
  | none => pure (none, L)
  | some v => (fun o => (some (v, o.1), o.2)) <$> speaksP { L with view := v } tbl j
/-- A program with reads, where `hash` and `box` carry its calls and the reads have the owner `n`. -/
def owned {Q α : Type} {R : Q → Type} (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (box : (x : BoxAsk E) → Prog Q R x.Ans)
    (n : G.Dg) (p : Mixed E α) : Prog Q R α := p.via fun | .inl z => hash z | .inr r => box (.read n r.S r.k r.φ)

/-! ## The engine apart from its hidden streams -/

variable (E) in
abbrev Outer := (Low G ⊕ Unit) ⊕ E.Hash
variable (E) in
abbrev OuterAns : Outer E → Type := Two (Two Low.Ans fun _ => Tape G) fun _ => G.Dg
variable (E) in
abbrev Deep := Prog (Outer E ⊕ BoxAsk E) (Two (OuterAns E) Cells.Ask.Ans)
def low (c : Low G) : Deep E c.Ans := call (R := Two (OuterAns E) Cells.Ask.Ans) (.inl (.inl (.inl c)))
def seeTape : Deep E (Tape G) := call (R := Two (OuterAns E) Cells.Ask.Ans) (.inl (.inl (.inr ())))
def boxD (x : BoxAsk E) : Deep E x.Ans := call (R := Two (OuterAns E) Cells.Ask.Ans) (.inr x)
/-- The parties with the hidden streams `w`. -/
def plugR (s : G.Real) (w : G.Table) : G.Real := { s with hid := w }
def Ripe (s : G.Real) (a : Aux G) (i : G.H) (P : G.Program) (v : G.View) : Prop :=
  ¬ a.spoiled v.rid ∧ AllIn (mirrors s) P v.rid ∧ (∃ n L, s.runs i n = .live L ∧ L.view = v) ∧ v.len = P.last ∧
    ∀ j ∈ P.preparers \ G.corrupt, ∃ k L, s.runs j k = .live L ∧ L.view = v
def Zero (X : G.Profile) (P : G.Program) (v : G.View) (car : G.Cars) (t : G.Table) : Prop :=
  ∀ c ∈ X.rings P, ∀ a, ∑ b, P.tested c none (Extra.values P v.rid t car) v.seen a b = 0
variable (X : G.Profile) (M : G.Program → G.Matching)
def plusB : (c : Plus G) → G.Real × Aux G → Deep E (c.Ans × G.Real × Aux G)
  | .hash z, s => (·, s) <$> low (.hash z)
  | .fix k, (s, a) => (fun r => (r.1, r.2, a)) <$> (engine₀ X (.fix k) s).via low
  | .draw i, (s, a) => (fun r => (r.1, r.2, a)) <$> (engine₀ X (.draw i) s).via low
  | .start i x priv, (s, a) => (fun r => (r.1.bind fun o => (X.parse x).map fun y => (s.count i, y, o.1), r.2, a)) <$>
      (engine₀ X (.start i x priv) s).via low
  | .result i n, (s, a) => pure ((s.runs i n).result, s, a)
  | .enter i n, (s, a) => match s.runs i n with
    | .joining L => if ¬ a.spoiled L.view.rid ∧ AllIn (mirrors s) L.req.prog L.view.rid then
        (fun o => (some (o.2.view, o.1), { s with
          runs := put s.runs i n (.live o.2), joined := put s.joined i n (some (L.req.prog, L.view.rid)) }, a)) <$>
          owned (fun z => low (.hash z)) boxD L.view.rid (speaksP L (fun t => (plugR s t).table L.req.prog) i)
      else pure (none, s, a)
    | _ => pure (none, s, a)
  | .hear i n e, (s, a) => match s.runs i n with
    | .live L => if ¬ a.spoiled L.view.rid ∧ L.view.len < L.req.prog.last then
        (fun o => (o.1, { s with runs := put s.runs i n (.live o.2) }, a)) <$>
          owned (fun z => low (.hash z)) boxD L.view.rid (hearsP X L (fun t => (plugR s t).table L.req.prog) i e)
      else pure (none, s, a)
    | _ => pure (none, s, a)
  | .probe i P v, (s, a) => (fun ok : Prop => (ok, s, { a with good := fun v' => a.good v' ∨ (ok ∧ v' = v) })) <$>
      if Ripe s a i P v then boxD (.read v.rid {v.rid} .prop fun t => Zero X P v (carOf s P v.rid) ((plugR s t).table P)) else pure False
  | .finish i n, (s, a) => match s.runs i n with
    | .live L => if ¬ a.spoiled L.view.rid ∧ a.good L.view then
        if L.view.len = L.req.prog.last ∧ ∀ p, L.req.prog.target p = some i → (L.got p).isSome then
          (fun out : G.Result => ((), { s with
            runs := put s.runs i n (.passed L.view.rid out), memory := update s.memory i (update (s.memory i) out.digest out.held) }, a)) <$>
            boxD (.read L.view.rid {L.view.rid} .result fun t => L.result ((plugR s t).table L.req.prog) i)
        else pure ((), { s with runs := put s.runs i n .stopped }, a)
      else pure ((), s, a)
    | _ => pure ((), s, a)
  | .track P rid, (s, a) => pure (if AllIn (mirrors s) P rid then some (trackOf s P rid) else none, s, a)
  | .spoil P rid, (s, a) => if ¬ a.spoiled rid ∧ AllIn (mirrors s) P rid then
      (fun rest : G.Sets → G.Stream => (some (rest, carOf s P rid, fun j => (runOn s rid j).map (·.priv)), s,
        { a with spoiled := fun n => a.spoiled n ∨ n = rid })) <$> boxD (.read rid {rid} .rest fun t => ((plugR s t).table P).src rid)
    else pure (none, s, a)
  | .look, (s, a) => pure (mirrors s, s, a)
  | .clash, (s, a) => (fun T => (¬ Sane X M (s, T), s, a)) <$> seeTape

/-! ## The layer with reads -/

variable (E) in
abbrev AskM := (Plus G ⊕ BoxAsk E) ⊕ E.Hash
variable (E) in
abbrev AnsM : AskM E → Type := Two (Two Plus.Ans Cells.Ask.Ans) fun _ => G.Dg
def upM (c : Plus G) : Prog (AskM E) (AnsM E) c.Ans := call (R := AnsM E) (.inl (.inl c))
def boxM (x : BoxAsk E) : Prog (AskM E) (AnsM E) x.Ans := call (R := AnsM E) (.inl (.inr x))
def hashM (z : E.Hash) : Prog (AskM E) (AnsM E) G.Dg := call (R := AnsM E) (.inr z)
def middle : (c : AskM E) → G.Real × Aux G → Deep E (AnsM E c × G.Real × Aux G)
  | .inl (.inl c), s => plusB X M c s
  | .inl (.inr x), s => (·, s) <$> boxD x
  | .inr z, s => (·, s) <$> call (R := Two (OuterAns E) Cells.Ask.Ans) (.inl (.inr z))
def tapeSeen : (c : Low G ⊕ Unit) → Tape G → PMF (Two Low.Ans (fun _ => Tape G) c × Tape G)
  | .inl c, T => tape X c T
  | .inr _, T => .pure (T, T)
def outer : (c : Outer E) → Tape G × Tb₁ E → PMF (OuterAns E c × Tape G × Tb₁ E) :=
  Lock.beside (tapeSeen X) (ro fun _ : E.Hash => unif G.Dg)
def deep (b : Bool) := Lock.beside (outer (E := E) X) (Cells.box (N := G.Dg) (Ty := Ty E) (split G) b)
variable (E) in
abbrev LowB := (G.Real × Aux G) × (Tape G × Tb₁ E) × Bx G
def belowB (b : Bool) : (c : AskM E) → LowB E → PMF (AnsM E c × LowB E) := under (deep X b) (middle X M)

/-- The streams of a batch from its drawn table. A spoiled batch keeps the known streams in place of its table. -/
def tableB (s : E.Sim) (P : G.Program) (rid : G.Dg) (t : G.Table) : G.Table := ((s.world rid).map fun w => t.mix w.1).getD (s.base.table P)
def deltaOf (s : E.Sim) (P : G.Program) (v : G.View) (t : G.Table) : E.tallies.Blinds :=
  ((s.world v.rid).map fun w => testedOn (E := E) P v (t.mix w.1, w.2.1)).getD 0
def deltaB (s : E.Sim) (P : G.Program) (v : G.View) : Prog (AskM E) (AnsM E) E.tallies.Blinds := boxM (.read v.rid {v.rid} .blinds (deltaOf s P v))
def weighed (s : E.Sim) (v : G.View) (Δ β : E.tallies.Blinds) : E.tallies.Entry := fun c => ∑ i, (∑ U, s.bare.2 v.rid U c i + β c i) * Δ c i
def goalOf (P : G.Program) (v : G.View) (s : E.Sim) (Δ : E.tallies.Blinds) : E.commits.Goal := fun c => (s.world v.rid).map fun w =>
  let t := s.offset X w.2.2 true P v c
  (s.shown v.rid).elim (t, (Ideal.span (Set.range (Δ c))).toAddSubgroup) fun β => (t + weighed s v Δ β c, ⊥)
def unveilsOf (sums : E.tallies.Key → Option E.tallies.Entry) (u : Course G) (s : E.Sim) (Δ : E.tallies.Blinds) : PMF E.tallies.Blinds :=
  (s.shown u.view.rid).elim (given (unif E.tallies.Blinds) fun β => ∀ v ok w y, s.verdict u.view.rid = some (v, ok) →
    s.world v.rid = some w → sums (tag true v) = some y → ∀ c ∈ X.rings u.req.prog,
      y c = s.offset X w.2.2 true u.req.prog v c + weighed s v Δ β c) .pure
def redrawB : (G.Table → Prop) → G.Dg → G.Program → E.Sim → Prog (AskM E) (AnsM E) G.Table := fun test rid P s =>
  (fun _ => s.base.table P) <$> boxM (.open rid fun u => test (u.mix (s.base.table P)))
def closesB (i : G.H) (u : Course G) (s : E.Sim) : Prog (AskM E) (AnsM E) (E.commits.Goal × E.Sim × Prop) :=
  let P := u.req.prog
  let v := u.view
  if s.world v.rid ≠ none then (fun Δ => (goalOf X P v s Δ, s, s.shown v.rid = none)) <$> deltaB s P v else do
    match ← upM (.track P v.rid) with
    | none => pure (fun _ => none, s, True)
    | some T =>
      let ok : Prop ← upM (.probe i P v)
      let s' := { s with verdict := update s.verdict v.rid (some (v, ok)) }
      let odd := s.verdict v.rid ≠ none ∨ ¬ Whole s.base.runs i P v
      if ok then pure (fun c => some (s'.offset X T true P v c, ⊥), s', odd) else do
        let r ← spoilsH X M upM (redrawB · v.rid) u.req v.rid T s'
        (fun Δ => (goalOf X P v r.1 Δ, r.1, odd ∨ r.2)) <$> deltaB r.1 P v
def coreB : GoalCore E (AskM E) (AnsM E) (Hy E) :=
  let hash (z : G.Hash) : Prog (AskM E) (AnsM E) (Setting.Hash.Ans G z) := upM (.hash z)
  { hyb X M upM (redrawB · (Classical.arbitrary _)) with
    go i n s := match s.sim.runs i n with
      | some L => doneH upM s <| (fun o => (o.1.getD 0, { s.sim with runs := Setting.put s.sim.runs i n (some o.2) }, False)) <$>
          owned hash boxM L.view.rid (speaksP L (tableB s.sim L.req.prog L.view.rid) i)
      | none => (hyb X M upM (redrawB · (Classical.arbitrary _))).go i n s
    reply i n e s := match s.sim.runs i n with
      | some L => doneH upM s <| (fun o => (o.1, { s.sim with runs := Setting.put s.sim.runs i n (some o.2) },
          ¬ L.view.len < L.req.prog.last)) <$> owned hash boxM L.view.rid (hearsP X L (tableB s.sim L.req.prog L.view.rid) i e)
      | none => (hyb X M upM (redrawB · (Classical.arbitrary _))).reply i n e s
    goal runs last split i n check u s := doneH upM s <|
      (fun r => (r.1, r.2.1, r.2.2 ∨ split ∨ ¬ Behind s.sim i n u ∨ (check ∧ last ∧ ¬ Closed runs i u))) <$>
        if check ∧ last then closesB X M i u s.sim else pure (fun c => some (s.sim.joined X u.req.prog u.view c, ⊥), s.sim, False)
    shows runs sums i n u s := doneH upM s do
      let r ← opensH X M upM (redrawB · u.view.rid) u s.sim
      let Δ ← (r.1.verdict u.view.rid).elim (pure 0) fun y => deltaB r.1 u.req.prog y.1
      let β ← sample (unveilsOf X sums u r.1 Δ)
      let o ← (r.1.runs i n).elim (pure none) fun L => some <$> boxM (.read u.view.rid {L.view.rid} .opened fun t =>
        opened L (tableB r.1 u.req.prog u.view.rid t) (Setting.pick β (r.1.bare.2 u.view.rid)) i)
      pure (o, (shownH runs i n u r β).2)
    pads _ _ _ _ _ := 0 }
/-- The order of acts, where a claim of pads is a read. -/
def frontB : (c : E.Call) → E.Mem × Hy E → Prog (AskM E) (AnsM E) (Call.Ans E c × E.Mem × Hy E)
  | .inr (.pads i n r), (m, x) => (m.runs i n).elim (pure (.refused, m, x)) fun u => if u.phase = .dead ∧ 1 ≤ r ∧ r ≤ u.rounds then
      (.pads ·, m, x) <$> boxM (.read u.view.rid {(u.view.upto (r - 1)).now} .pads fun t =>
        padsOf (tableB x.sim u.req.prog u.view.rid t) i r (u.view.upto (r - 1)).now) else pure (.refused, m, x)
  | c, s => Extra.front X (fun z => upM (.hash z)) hashM ((coreB X M).core X) True c s
def hostB (b : Bool) : (c : E.Call) → (E.Mem × Hy E) × LowB E → PMF (Call.Ans E c × (E.Mem × Hy E) × LowB E) := under (belowB X M b) (frontB X M)
variable (E) in
def firstB (w : G.Table) : (E.Mem × Hy E) × LowB E :=
  ((.start, hyFirst E), (realFirst (Classical.arbitrary _), .start), (Tape.first, fun _ => none), .first w)
def worthB (b : Bool) (bad : (E.Mem × Hy E) × LowB E → Prop) {α : Type} (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif G.Table) fun w => mean (lawWith (hostB X M b) A (firstB E w)) fun r => if bad r.2 then 1 else g r.1

def IntoBox : Prop := ForAll fun _ _ _ X M _ A g => world₃ X M True A g ≤ worthB X M false (·.1.2.bad) A g
def OutOfBox : Prop := ForAll fun _ _ _ X M _ A g => worthB X M true (·.1.2.bad) A g ≤ world₄ X M A g
def NoFoul : Prop := ForAll fun _ _ E X M _ A _ => ∀ w, ∀ r ∈ (lawWith (hostB X M true) A (firstB E w)).support, r.2.2.2.2.foul → r.2.1.2.bad

theorem mean_hostB (b : Bool) {α : Type} (A : Prog E.Call (Call.Ans E) α) (w : G.Table) (φ : α → Hy E → Bx G → ℝ≥0∞) :
    mean (lawWith (hostB X M b) A (firstB E w)) (fun r => φ r.1 r.2.1.2 r.2.2.2.2) =
      mean (lawWith (Cells.box (split G) b) (((A.serve (frontB X M) (.start, hyFirst E)).serve (middle X M)
        (realFirst (Classical.arbitrary _), .start)).serve (Lock.inside (outer X)) (Tape.first, fun _ => none)) (.first w))
        fun r => φ r.1.1.1.1 r.1.1.1.2.2 r.2 := by
  rw [mean_lawWith_serve, Lock.under_inside]
  refine Eq.symm ((mean_lawWith_serve (deep X b) (middle X M) (A.serve (frontB X M) (.start, hyFirst E)) _ _
    fun r => φ r.1.1.1 r.1.1.2.2 r.2.2).trans ?_)
  exact mean_lawWith_serve (belowB X M b) (frontB X M) A _ _ fun r => φ r.1.1 r.1.2.2 r.2.2.2

theorem hopCells_of (h₁ : IntoBox) (h₂ : OutOfBox) (h₃ : NoFoul) : HopCells := fun G _ E X M ok α A g hg => by
  refine (h₁ G E X M ok α A g hg).trans (le_trans ?_ (h₂ G E X M ok α A g hg))
  have := Cells.cells (e := split G) (N := G.Dg) (F := fun r : ((α × E.Mem × Hy E) × G.Real × Aux G) × Tape G × Tb₁ E =>
    if r.1.1.2.2.bad then 1 else g r.1.1.1) (fun r => by split_ifs; exacts [le_rfl, hg _])
    (((A.serve (frontB X M) (.start, hyFirst E)).serve (middle X M) (realFirst (Classical.arbitrary _), .start)).serve
      (Lock.inside (outer X)) (Tape.first, fun _ => none))
  refine le_trans (le_of_eq (mean_congr _ fun w _ => mean_hostB X M false A w fun a x _ => if x.bad then 1 else g a)) (this.trans ?_)
  refine mean_mono _ fun w _ => ?_
  rw [← mean_hostB X M true A w fun a x s => if s.foul then 1 else if x.bad then 1 else g a]
  refine mean_mono _ fun r hr => ?_
  by_cases f : r.2.2.2.2.foul
  · rw [if_pos f, if_pos (h₃ G E X M ok α A g hg w r hr f)]
  · rw [if_neg f]

end RobustTools.Proof.Batch.Boxed
