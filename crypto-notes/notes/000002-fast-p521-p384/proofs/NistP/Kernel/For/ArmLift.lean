import NistP.Kernel.All
import NistP.Arith.LanesPlan
/-! # `Lanes.liftWith` on tables: the same function without arrays -/
namespace NistP.Arith.Lanes.Tab
open Lean Meta NistP.Kernel Isa.Kernel Isa Isa.Sym

structure Rev where
  body : List Stmt
  n : Nat

def Rev.up (o : Rev) : Out := ⟨o.body.reverse.toArray, o.n⟩

def emit (out : Rev) (s : Stmt) : Rev × Atom := (⟨s :: out.body, out.n + s.width⟩, .n out.n)

def ofAtom (m : Nat → Ent) (narrow : Bool) : Atom → Ent
  | .c v => if narrow then ⟨.c (Part.lo.get v), 32, none, none, none, none⟩ else ⟨.c v, 64, some (.c (v >>> 32)), none, none, none⟩
  | .n i => m i

def piece (m : Nat → Ent) (s : Slice) : Option (Atom × Nat) :=
  let e := ofAtom m false s.src
  if s.lo + s.len ≤ e.k then some (e.a, s.lo)
  else if 32 ≤ s.lo && s.lo + s.len ≤ 64 then e.hi.map (·, s.lo - 32) else none

def shifted (out : Rev) (p : Atom × Nat) : Rev × Atom :=
  if p.2 = 0 then (out, p.1) else emit out (.op .sar p.1 (.c (BitVec.ofNat 64 p.2)) (.c 0))

def halves (m : Nat → Ent) (out : Rev) (o : Isa.Op) (a b : Atom) : Rev × Ent :=
  let x := ofAtom m true a
  let y := ofAtom m true b
  let r := emit out (.op o x.a y.a (.c 0))
  match piece m ⟨a, 32, 32⟩, piece m ⟨b, 32, 32⟩ with
  | some p, some q =>
    let u := shifted r.1 p
    let v := shifted u.1 q
    let w := emit v.1 (.op o u.2 v.2 (.c 0))
    (w.1, ⟨r.2, min x.k y.k, some w.2, none, none, none⟩)
  | _, _ => (r.1, ⟨r.2, min x.k y.k, none, none, none, none⟩)

def stepOp (m : Nat → Ent) (out : Rev) (narrow : Bool) (o : Isa.Op) (a b c : Atom) : Rev × Ent :=
  let x := ofAtom m narrow a
  let y := ofAtom m narrow b
  if ring o then
    let r := emit out (.op o x.a y.a (.c 0))
    (r.1, ⟨r.2, min x.k y.k, none, none, none, none⟩)
  else
    let x := ofAtom m false a
    let y := ofAtom m false b
    let z := ofAtom m false c
    match o with
    | .mul32s =>
      if 32 ≤ x.k && 32 ≤ y.k then let r := emit out (.op o x.a y.a (.c 0)); (r.1, ⟨r.2, 64, none, none, none, none⟩) else (out, {})
    | .sext w =>
      if w ≤ x.k then let r := emit out (.op o x.a (.c 0) (.c 0)); (r.1, ⟨r.2, 64, none, none, none, none⟩) else (out, ⟨x.a, x.k, none, none, none, none⟩)
    | _ =>
      if x.k = 64 && y.k = 64 && z.k = 64 then let r := emit out (.op o x.a y.a z.a); (r.1, ⟨r.2, 64, none, none, none, none⟩) else (out, {})

def whole (m : Nat → Ent) (out : Rev) (l : List Slice) : Rev × Ent :=
  match l.mapM fun s => (piece m s).map fun p => (⟨p.1, p.2, s.len⟩ : Slice) with
  | some l' => let r := emit out (.cat l'); (r.1, ⟨r.2, 64, none, none, none, none⟩)
  | none => (out, {})

def narrowCat (m : Nat → Ent) (out : Rev) (l : List Slice) : Rev × Ent :=
  match l with
  | s :: r =>
    if 32 ≤ s.len then
      match piece m { s with len := 32 } with
      | some p => let v := shifted out p; (v.1, ⟨v.2, 32, none, none, none, none⟩)
      | none => (out, {})
    else match r with
      | t :: _ =>
        if s.src = .c 0 && 32 ≤ s.len + t.len then
          match piece m { t with len := 32 - s.len } with
          | some p =>
            let v := shifted out p
            let w := emit v.1 (.op .shl v.2 (.c (BitVec.ofNat 64 s.len)) (.c 0))
            (w.1, ⟨w.2, 32, none, none, none, none⟩)
          | none => (out, {})
        else whole m out l
      | [] => whole m out l
  | [] => (out, ⟨.c 0, 64, none, none, none, none⟩)

def byteOf (m : Nat → Ent) : Stmt → Option Byte
  | .cat [s] => if s.len = 8 then (piece m s).map fun p => ⟨.and, p.1, p.2, p.1, p.2⟩ else none
  | .op o a b _ =>
    if bitwise o then
      match (ofAtom m false a).byte, (ofAtom m false b).byte with
      | some x, some y => if x = ⟨.and, x.a, x.i, x.a, x.i⟩ && y = ⟨.and, y.a, y.i, y.a, y.i⟩ then some ⟨o, x.a, x.i, y.a, y.i⟩ else none
      | _, _ => none
    else none
  | _ => none

def isByte (m : Nat → Ent) (x : Byte) (k : Nat) (s : Slice) : Bool :=
  s.lo = 0 && s.len = 8 && (ofAtom m false s.src).byte = some { x with i := x.i + k, j := x.j + k }

def fourBytes (m : Nat → Ent) (out : Rev) : List Slice → Option (Rev × Ent)
  | [s, t, u, v] => (ofAtom m false s.src).byte.bind fun x =>
    if bitwise x.o && x.i ≤ 32 && x.j ≤ 32 && isByte m x 0 s && isByte m x 8 t && isByte m x 16 u && isByte m x 24 v then
      let p := shifted out (x.a, x.i)
      let q := shifted p.1 (x.b, x.j)
      let r := emit q.1 (.op x.o p.2 q.2 (.c 0))
      some (r.1, ⟨r.2, 32, none, none, none, none⟩)
    else none
  | _ => none

def half (m : Nat → Ent) (out : Rev) (l : List Slice) : Rev × Ent := (fourBytes m out l).getD (narrowCat m out l)

def stepCat (m : Nat → Ent) (out : Rev) (d : Nat) (l : List Slice) : Rev × Ent :=
  if d ≤ 32 then let a := half m out (low l 32); (a.1, ⟨a.2.a, min a.2.k 32, none, none, none, none⟩)
  else if d = 33 then
    let a := half m out (low l 32)
    let b := half m a.1 (low (high l 32) 32)
    (b.1, ⟨a.2.a, min a.2.k 32, if 32 ≤ b.2.k then some b.2.a else none, none, none, none⟩)
  else whole m out l

def exact (m : Nat → Ent) (p : Part) : Atom → Option Atom
  | .c v => some (.c (p.get v))
  | .n i => let e := m i
    match p with
    | .word => if e.k = 64 then some e.a else none
    | .lo => e.lo'
    | .hi => e.hi'

def made (m : Nat → Ent) (out : Rev) (a : Atom) : Part → Option (Rev × Atom)
  | .word => none
  | .lo => let e := ofAtom m false a; if 32 ≤ e.k then some (emit out (.op (.sext 32) e.a (.c 0) (.c 0))) else none
  | .hi =>
    let e := ofAtom m false a
    ((e.hi.map (·, 0)).orElse fun _ => piece m ⟨a, 32, 32⟩).map fun p =>
      let r := shifted out p
      emit r.1 (.op (.sext 32) r.2 (.c 0) (.c 0))

def result (m : Nat → Ent) (out : Rev) (a : Atom) (p : Part) : Option (Rev × Atom) :=
  ((exact m p a).map (out, ·)).orElse fun _ => made m out a p

def results (m : Nat → Ent) (as : List Atom) : List (Nat × Part) → Rev → Option (Rev × List Atom)
  | [], out => some (out, [])
  | e :: r, out => (result m out (as.getD e.1 (.c 0)) e.2).bind fun x =>
      (results m as r x.1).map fun y => (y.1, x.2 :: y.2)

def choose (m : Nat → Ent) (out : Rev) (x : Atom) (alts : List Atom) (p : Part) : Rev × Option Atom :=
  match exact m .word x, alts.mapM (exact m p) with
  | some i, some l => let r := emit out (.sel i l); (r.1, some r.2)
  | _, _ => (out, none)

def stepSel (m : Nat → Ent) (out : Rev) (narrow : Bool) (x : Atom) (alts : List Atom) : Rev × Ent :=
  if narrow then
    let l := choose m out x alts .lo
    let h := choose m l.1 x alts .hi
    (h.1, ⟨l.2.getD (.c 0), if l.2.isSome then 32 else 0, h.2, none, l.2, h.2⟩)
  else
    let w := choose m out x alts .word
    (w.1, ⟨w.2.getD (.c 0), if w.2.isSome then 64 else 0, none, none, none, none⟩)

def look (m : Array Ent) (i : Nat) : Ent := m.getD i {}

def up {α : Type} (x : Rev × α) : Out × α := (x.1.up, x.2)
theorem up_1 {α : Type} (x : Rev × α) : (up x).1 = x.1.up := rfl
theorem up_2 {α : Type} (x : Rev × α) : (up x).2 = x.2 := rfl

theorem emit_eq (o : Rev) (s) : Lanes.emit o.up s = up (emit o s) := by simp [Lanes.emit, emit, Rev.up, up]
theorem ofAtom_eq (m) : Ent.ofAtom m = ofAtom (look m) := rfl
theorem piece_eq (m) : Lanes.piece m = piece (look m) := rfl
theorem byteOf_eq (m) : Lanes.byteOf m = byteOf (look m) := rfl
theorem isByte_eq (m) : Lanes.isByte m = isByte (look m) := rfl
theorem exact_eq (m) : Lanes.exact m = exact (look m) := rfl

theorem shifted_eq (o : Rev) (p) : Lanes.shifted o.up p = up (shifted o p) := by
  simp only [Lanes.shifted, shifted, emit_eq, up_1, up_2]; split <;> rfl

theorem halves_eq (m : Array Ent) (o : Rev) (q) (a) (b) : Lanes.halves m o.up q a b = up (halves (look m) o q a b) := by
  simp only [Lanes.halves, halves, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2]
  cases piece (look m) ⟨a, 32, 32⟩ <;> cases piece (look m) ⟨b, 32, 32⟩ <;> simp only [shifted_eq, emit_eq, up_1, up_2] <;> rfl

theorem stepOp_eq (m : Array Ent) (o : Rev) (w) (q) (a) (b) (c) : Lanes.stepOp m o.up w q a b c = up (stepOp (look m) o w q a b c) := by
  simp only [Lanes.stepOp, stepOp, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2]
  split
  · rfl
  · cases q <;> simp only [apply_ite up] <;> rfl

theorem whole_eq (m : Array Ent) (o : Rev) (l) : Lanes.whole m o.up l = up (whole (look m) o l) := by
  simp only [Lanes.whole, whole, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2]
  cases l.mapM fun s => (piece (look m) s).map fun p => (⟨p.1, p.2, s.len⟩ : Slice) <;> rfl

theorem narrowCat_eq (m : Array Ent) (o : Rev) (l) : Lanes.narrowCat m o.up l = up (narrowCat (look m) o l) := by
  rcases l with _ | ⟨s, _ | ⟨t, r⟩⟩ <;> simp only [Lanes.narrowCat, narrowCat, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2, whole_eq]
  · rfl
  · split
    · cases piece (look m) { s with len := 32 } <;> simp only [shifted_eq] <;> rfl
    · rfl
  · split
    · cases piece (look m) { s with len := 32 } <;> simp only [shifted_eq] <;> rfl
    · split
      · cases piece (look m) { t with len := 32 - s.len } <;> simp only [shifted_eq, emit_eq, up_1, up_2] <;> rfl
      · rfl

theorem fourBytes_eq (m : Array Ent) (o : Rev) (l) : Lanes.fourBytes m o.up l = (fourBytes (look m) o l).map up := by
  rcases l with _ | ⟨s, _ | ⟨t, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩ <;> try rfl
  simp only [Lanes.fourBytes, fourBytes, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2, isByte_eq, shifted_eq]
  cases (ofAtom (look m) false s.src).byte
  · rfl
  · simp only [Option.bind_some, apply_ite (Option.map up)]; rfl

theorem half_eq (m : Array Ent) (o : Rev) (l) : Lanes.half m o.up l = up (half (look m) o l) := by
  simp only [Lanes.half, half, fourBytes_eq, narrowCat_eq]; cases fourBytes (look m) o l <;> rfl

theorem stepCat_eq (m : Array Ent) (o : Rev) (d) (l) : Lanes.stepCat m o.up d l = up (stepCat (look m) o d l) := by
  simp only [Lanes.stepCat, stepCat, half_eq, whole_eq, up_1, up_2, apply_ite up]; rfl

theorem made_eq (m : Array Ent) (o : Rev) (a) (p) : Lanes.made m o.up a p = (made (look m) o a p).map up := by
  cases p <;> simp only [Lanes.made, made, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2, shifted_eq, Option.map_map]
  · rfl
  · split <;> rfl
  · rfl

theorem result_eq (m : Array Ent) (o : Rev) (a) (p) : Lanes.result m o.up a p = (result (look m) o a p).map up := by
  simp only [Lanes.result, result, made_eq, exact_eq]; cases exact (look m) p a <;> rfl

theorem results_eq (m : Array Ent) (as) : ∀ l (o : Rev), Lanes.results m as l o.up = (results (look m) as l o).map up
  | [], _ => rfl
  | e :: r, o => by
    simp only [Lanes.results, results, result_eq]
    cases result (look m) o (as.getD e.1 (.c 0)) e.2
    · rfl
    · simp only [Option.map_some, Option.bind_some, up_1, results_eq m as r, Option.map_map]; rfl

theorem choose_eq (m : Array Ent) (o : Rev) (x) (l) (p) : Lanes.choose m o.up x l p = up (choose (look m) o x l p) := by
  simp only [Lanes.choose, choose, ofAtom_eq, piece_eq, exact_eq, emit_eq, up_1, up_2]
  cases exact (look m) .word x <;> cases l.mapM (exact (look m) p) <;> rfl

theorem stepSel_eq (m : Array Ent) (o : Rev) (w) (x) (l) : Lanes.stepSel m o.up w x l = up (stepSel (look m) o w x l) := by
  simp only [Lanes.stepSel, stepSel, choose_eq, up_1, up_2, apply_ite up]; rfl

def setAll {α : Type} : List α → Nat → Sym.Trie α → Sym.Trie α
  | [], _, t => t
  | a :: r, i, t => setAll r (i + 1) (t.set i a)

theorem get_setAll {α : Type} : ∀ (l : List α) i (t : Sym.Trie α) j, (setAll l i t).get j = if i ≤ j ∧ j < i + l.length then l[j - i]? else t.get j
  | [], _, _, _ => by simp [setAll]
  | a :: r, i, t, j => by
    rw [setAll, get_setAll r, Sym.Trie.get_set, List.length_cons]
    by_cases e : j = i
    · subst e; simp
    · by_cases h : i + 1 ≤ j ∧ j < i + 1 + r.length
      · rw [if_pos h, if_pos (by omega), show j - i = j - (i + 1) + 1 by omega]; rfl
      · rw [if_neg h, if_neg e, if_neg (by omega)]

structure Lift where
  out : Rev
  size : Nat
  known : Sym.Trie Ent

def Lift.at (s : Lift) (i : Nat) : Ent := (s.known.get i).getD {}
def Lift.more (s : Lift) (out : Rev) (l : List Ent) : Lift := ⟨out, s.size + l.length, setAll l s.size s.known⟩

def step (sigs : Sigs) (need : Sym.Trie Nat) (s : Lift) (st : Stmt) : Lift :=
  let d := (need.get s.size).getD 64
  match st with
  | .op o a b c =>
    let r := if d = 0 then (s.out, {}) else if d = 33 && bitwise o then halves s.at s.out o a b else stepOp s.at s.out (d ≤ 32) o a b c
    s.more r.1 [{ r.2 with byte := byteOf s.at st, lo' := none, hi' := none }]
  | .cat l =>
    let r := if d = 0 then (s.out, {}) else stepCat s.at s.out d l
    s.more r.1 [{ r.2 with byte := byteOf s.at st, lo' := none, hi' := none }]
  | .sel x alts => let r := if d = 0 then (s.out, {}) else stepSel s.at s.out (d ≤ 33) x alts; s.more r.1 [{ r.2 with byte := none }]
  | .app f args k =>
    match (sigs.getD f none).bind fun g => (results s.at args g.1 s.out).map (g.2, ·) with
    | some (o, r) => s.more (emit r.1 (.app f r.2 o.length)).1 ((List.range k).map (start r.1.n o))
    | none => s.more s.out (.replicate k {})
  | .assert _ => s

def Same (s : Lift) (t : Out × Array Ent) : Prop := t.1 = s.out.up ∧ t.2.size = s.size ∧ s.at = look t.2

theorem Same.more {s t} (h : Same s t) (o : Rev) (l : List Ent) : Same (s.more o l) (o.up, t.2 ++ l.toArray) := by
  refine ⟨rfl, by simp [Lift.more, h.2.1], funext fun i => ?_⟩
  have := congrFun h.2.2 i
  simp only [Lift.at, look, Lift.more, get_setAll, Array.getD_eq_getD_getElem?, Array.getElem?_append, h.2.1, List.getElem?_toArray] at this ⊢
  by_cases a : i < s.size
  · rw [if_neg (by omega), if_pos a, this]
  · rw [if_neg a]
    split
    · rfl
    · rw [this, Array.getElem?_eq_none (by rw [h.2.1]; omega), List.getElem?_eq_none (by omega)]

theorem Same.step {s t} (h : Same s t) (sigs) (need : Array Nat) (st) : Same (step sigs (Sym.Trie.ofList need.toList) s st) (Lanes.step sigs need t st) := by
  obtain ⟨o, m⟩ := t
  obtain ⟨rfl, e, a⟩ : o = s.out.up ∧ m.size = s.size ∧ s.at = look m := h
  have h : Same s (s.out.up, m) := ⟨rfl, e, a⟩
  have d : ((Sym.Trie.ofList need.toList).get s.size).getD 64 = need.getD m.size 64 := by simp [Sym.Trie.get_ofList, e]
  have one (r : Rev) (x : Ent) : Same (s.more r [x]) (r.up, m.push x) := by simpa using h.more r [x]
  cases st <;> simp only [Tab.step, Lanes.step, d, a, halves_eq, stepOp_eq, stepCat_eq, stepSel_eq, byteOf_eq, results_eq]
  iterate 3 · (repeat' split) <;> first | exact one _ _ | contradiction
  · rename_i f args k
    cases sigs.getD f none with
    | none => simpa using h.more s.out (.replicate k {})
    | some g =>
      simp only [Option.bind_some]
      cases results (look m) args g.1 s.out with
      | none => simpa using h.more s.out (.replicate k {})
      | some r => simp only [Option.map_some, up_1, up_2, emit_eq]; exact h.more _ _
  · exact h

def first (n : Nat) (ins : List (Nat × Part)) : Lift := (Lift.mk ⟨[], 0⟩ 0 .nil).more ⟨[], ins.length⟩ ((List.range n).map (start 0 ins))

def last (f : Fn) (ins outs : List (Nat × Part)) (s : Lift) : Option Fn :=
  (results s.at f.outs outs s.out).map fun r => ⟨ins.length, r.1.body.reverse, r.2⟩

def liftBy (sigs : Sigs) (need : Array Nat) (f : Fn) (ins outs : List (Nat × Part)) : Option Fn :=
  last f ins outs (f.body.foldl (step sigs (Sym.Trie.ofList need.toList)) (first f.nIn ins))

def liftT (sigs : Sigs) (f : Fn) (ins outs : List (Nat × Part)) : Option Fn := liftBy sigs (demand sigs f outs) f ins outs

theorem liftBy_eq (sigs need f ins outs) : liftBy sigs need f ins outs = liftFor sigs need f ins outs := by
  have all : ∀ (l : List Stmt) s t, Same s t → Same (l.foldl (step sigs (Sym.Trie.ofList need.toList)) s) (l.foldl (Lanes.step sigs need) t) := fun l => by
    induction l with
    | nil => exact fun _ _ h => h
    | cons x r ih => exact fun _ _ h => ih _ _ (h.step ..)
  have h := all f.body (first f.nIn ins) (⟨#[], ins.length⟩, ((List.range f.nIn).map (start 0 ins)).toArray) (by
    simpa [Rev.up, first] using Same.more (s := ⟨⟨[], 0⟩, 0, .nil⟩) (t := (⟨#[], 0⟩, #[])) ⟨rfl, rfl, by funext i; simp [Lift.at, look]⟩ ⟨[], ins.length⟩ ((List.range f.nIn).map (start 0 ins)))
  simp only [liftBy, liftFor, last, h.1, h.2.2, results_eq, Option.map_map]
  congr 1

theorem liftT_eq : liftT = liftWith := by funext; exact liftBy_eq ..

def liftStep (sigs : Sigs) (need : Sym.Trie Nat) : List Stmt × Lift → Option (List Stmt × Lift)
  | (x :: r, s) => some (r, step sigs need s x)
  | _ => none

theorem iter_lift {sigs need} : ∀ {l s t}, iter (liftStep sigs need) l.length (l, s) = some t → l.foldl (step sigs need) s = t.2
  | [], _, _, h => by cases h; rfl
  | _ :: r, _, _, h => iter_lift (l := r) h

@[kernel_rule] theorem liftT_rule {sigs f ins outs n a l t r} (hn : Sym.Trie.ofList (demand sigs f outs).toList = n) (ha : first f.nIn ins = a) (hl : f.body = l)
    (h : iter (liftStep sigs n) l.length (l, a) = some t) (k : last f ins outs t.2 = r) : liftT sigs f ins outs = r := by
  subst hn ha hl; rw [liftT, liftBy, iter_lift h, k]

/-- g is f on these parts. -/
def lifts (f : Fn) (ins outs : List (Nat × Part)) (g : Fn) : Bool := foundOk (fun _ => (demand [] f outs).toList) fun need => liftBy [] need.toArray f ins outs == some g

theorem refines {c : Cert} {m ins outs i o f g t} (e : lifts f ins outs g = true) (h : c.check m i o [] g t = true) (F : Calls) : Refines m ins outs i o (f.eval F) t.eval := fun x hx => by
  unfold lifts at e
  obtain ⟨_, e⟩ := foundOk_elim e
  rw [beq_iff_eq, liftBy_eq] at e
  rw [← liftFor_eval (F := F) (G := F) e (fun _ _ _ _ _ e => nomatch e) x]
  exact (Cert.refines h F calls_nil _ hx).2

@[kernel_rule] theorem liftBy_rule {sigs need f ins outs n a l t r} (hn : Sym.Trie.ofList need.toList = n) (ha : first f.nIn ins = a) (hl : f.body = l)
    (h : iter (liftStep sigs n) l.length (l, a) = some t) (k : last f ins outs t.2 = r) : liftBy sigs need f ins outs = r := by
  subst hn ha hl; rw [liftBy, iter_lift h, k]

def lifted (s : Sigs) (x : Item) : Option Fn := match x.how with | .raw | .words => none | .pure _ => some x.f | _ => liftT s x.src x.ins x.outs

theorem lifted_of {s x r} (h : lifted s x = r) : Item.lifted s x = r := by rw [← h, lifted, liftT_eq]; rfl

run_meta do
  Isa.Kernelize.scope.set `NistP.Arith.Lanes.Tab.copy
  try Copies.make ``liftBy finally Isa.Kernelize.scope.set .anonymous

noncomputable def _root_.NistP.Arith.Lanes.liftWith.k2 (sigs : Sigs) (f : Fn) (ins outs : List (Nat × Part)) : Option Fn :=
  copy.NistP.Arith.Lanes.Tab.liftBy.k sigs (demand sigs f outs) f ins outs
theorem _root_.NistP.Arith.Lanes.liftWith.k2_eq : liftWith.k2 = liftWith := by
  rw [← liftT_eq]; unfold liftWith.k2; rw [copy.NistP.Arith.Lanes.Tab.liftBy.k_eq]; rfl

unsafe def onTables : Handler := fun prove g e => do
  let #[s, x] := e.getAppArgs | return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let h ← mkFreshExprMVar (← mkEq (mkApp2 (mkConst ``lifted) s x) v)
  prove h.mvarId!
  g.assign (mkApp4 (mkConst ``lifted_of) s x (← instantiateMVars v) (← instantiateMVars h))
  return true

initialize handlers.modify (·.insert ``Item.lifted (unsafe onTables))

end NistP.Arith.Lanes.Tab
