import Isa.Found
import NistP.Arith.LanesLink
import NistP.Arith.NetSound
import NistP.Arith.NetFind
import NistP.Arith.SlpEquivFind
import NistP.Models.Link.Flatten
import NistP.Models.Link.Run
import NistP.Word.NormSound
/-!
# A table of functions on lanes, each with what it computes

A plan lists the functions of a program and parts of them.  Each is read on halves of words (`liftWith`); it is proved by a
certificate, as a sequence of calls of earlier ones (`Net`), or by hand.
-/
namespace NistP.Arith.Lanes
open Isa NistP.Word NistP.Arith.Net

inductive How where
  | raw                                   -- is only put in the place of its calls
  | cert (c : Cert) (t : Chain)           -- computes `t`, by the certificate
  | net (t : Chain)                       -- computes `t`, by its calls
  | words                                 -- takes and gives whole words; by hand
  | given (g : Fn) (groups : List (List Bits × List Nat))   -- is `g`, as it stands or case by case; by hand
  | top (fs : List FStep) (res : List Net.Lin)   -- its calls are these steps
  | lanes                                 -- is read on halves, and put in the place of its calls there
  | pure (c : Cert)                       -- is a function on halves as it stands; computes the program of the certificate
  | via (g : Fn) (t : Chain)              -- is `g` on halves; computes `t`, by the calls of `g`

def noSide : Side := ⟨[], [], [], [], []⟩

structure Item where
  f : Fn
  how : How := .raw
  ins : List (Nat × Part) := []
  outs : List (Nat × Part) := []
  i : Side := noSide
  o : Side := noSide

abbrev Plan := List Item

def wholeWords (n : Nat) : List (Nat × Part) := (List.range n).map (·, .word)

def Item.sig (x : Item) : Option (List (Nat × Part) × List (Nat × Part)) := match x.how with | .raw | .pure _ => none | _ => some (x.ins, x.outs)
def Item.src (x : Item) : Fn := match x.how with | .given g _ => g | _ => x.f
def Item.sides (x : Item) : Side × Side := match x.how with | .raw | .lanes | .top .. => (noSide, noSide) | _ => (x.i, x.o)
def Item.chain (x : Item) : Option Chain := match x.how with | .cert _ t | .net t | .via _ t => some t | .pure c => some c.prog.chain | _ => none

def Plan.table (p : Plan) : Table := p.map (some ·.f)
def Plan.sigs (p : Plan) : Sigs := p.map (·.sig)
def Item.lifted (s : Sigs) (x : Item) : Option Fn := match x.how with | .raw | .words => none | .pure _ => some x.f | _ => liftWith s x.src x.ins x.outs
def Plan.lifted (p : Plan) : Table := p.map (·.lifted p.sigs)
def Plan.sides (p : Plan) : List (Side × Side) := p.map (·.sides)

def linExpr (l : Net.Lin) : Expr := l.terms.foldr (fun t e => .add (.smul t.2 (.var t.1)) e) (.const l.c)

def Plan.prog (p : Plan) (id : Nat) : Option Slp := (p[id]?.bind (·.chain)).map (·.flat)

def Plan.chainOf (p : Plan) (n : Nat) (fs : List FStep) (res : List Net.Lin) : Chain :=
  ⟨n, fs.map fun f => ((p.prog f.id).getD default, f.args.map linExpr), res.map linExpr⟩

/-- Each step runs a known program on earlier elements; the results are elements. -/
def Plan.stepsOk (p : Plan) (res : List Net.Lin) : List FStep → Nat → Bool
  | [], n => res.all (·.terms.all (·.1 < n))
  | f :: r, n => (p[f.id]?.bind (·.chain)).any (fun t => t.nIn == f.args.length && t.outs.length == f.n) && f.base == n &&
      f.args.all (·.terms.all (·.1 < n)) && p.stepsOk res r (n + f.n)

open FPoly EquivFind in
/-- Not trusted: hints as in `EquivFind.find`, but equal definitions are taken in turn, and the search gives up on long polynomials. -/
def hintsWith (deep : Bool) (m : Nat) (q : Slp) (t : Chain) : Option EquivHints := Id.run do
  let (defs, vs) := Chain.cut (FPoly.vars m 0 q.nIn) (FPoly.vars m 0 q.nIn) t.apps []
  let rs : Thunk (Array Reducer) := Thunk.mk fun _ => reducers m q.nIn defs
  let mut same : Std.HashMap Terms (List (Nat × Nat)) := {}
  for (d, k) in defs.zipIdx.drop q.nIn do
    let (x, c) := monic m d.t
    if !x.isEmpty then same := same.insert x (same.getD x [] ++ [(k, EquivFind.powMod m c (m - 2))])
  let mut env := FPoly.vars m 0 q.nIn
  let mut hs := #[]
  for e in q.lines do
    let p : FPoly m := e.eval env
    if p.t.length > 400 then return none
    let (x, c) := monic m p.t
    if x.isEmpty then env := env ++ [p]; hs := hs.push none; continue
    if let some ((k, d) :: more) := same[x]? then
      if !more.isEmpty then same := same.insert x more
      let r := add m p.t (mulTerm m [] (c * d % m) (var k - defs.getD k default).t)
      env := env ++ [⟨r⟩]; hs := hs.push (some ⟨r, [(k, k + 1)]⟩)
      continue
    let (r, u) := if deep then reduce m rs.get p.t [] else (p.t, [])
    match if u.isEmpty then none else expansions m q.nIn defs (some u) (p - ⟨r⟩).t [] with
    | some ex => env := env ++ [⟨r⟩]; hs := hs.push (some ⟨r, ex⟩)
    | none => env := env ++ [p]; hs := hs.push none
  let outs := (q.outs.zip t.outs).mapM fun (i, e) => expansions m q.nIn defs none (env.getD i ((0 : Int) : FPoly m) - e.eval vs).t []
  return outs.map (⟨[], hs.toList, ·⟩)

def hints (m : Nat) (q : Slp) (t : Chain) : Option EquivHints := (hintsWith false m q t).orElse fun _ => hintsWith true m q t

def Plan.netOk (m : Nat) (p : Plan) (id : Nat) (x : Item) (t : Chain) (g : Fn) (find : Slp → Option EquivHints) : Bool :=
  Isa.foundOk (fun _ => (Net.find m (p.sides.take id) x.i x.o g).toOption.map fun r => (r.1, r.2.1)) fun
  | some (fs, res) =>
    let q := (p.chainOf x.i.elems.length fs res).flat
    checkFn m (p.sides.take id) (p.map (·.outs.length)) x.i x.o g fs res && p.stepsOk res fs x.i.elems.length && q.nIn == x.i.elems.length &&
      Isa.foundOk (fun _ => find q) (·.any (slpEquiv m q t))
  | none => false

/-- `all` is the table on halves. -/
def Plan.itemOk (m : Nat) (p : Plan) (all : Table) (id : Nat) (x : Item) (l : Option Fn) : Bool :=
  match x.how, l with
  | .raw, _ => true
  | .words, _ => x.ins == wholeWords x.f.nIn && x.outs == wholeWords x.f.outs.length
  | .cert c t, some g => callsBelow id x.f.body && c.check m x.i x.o [] g t
  | .net t, some g => callsBelow id x.f.body && p.netOk m id x t g (hints m · t)
  | .lanes, some _ => callsBelow id x.f.body
  | .pure c, some g => callsBelow id x.f.body && c.check m x.i x.o [] g c.prog.chain
  | .via g' t, some g => callsBelow id x.f.body && (sameFn (pickTable (fun _ => true) all 0) 2 g g' && p.netOk m id x t g' fun q => some (EquivFind.find m q t))
  | .given g groups, some _ => (g == x.f && callsBelow id x.f.body) ||
      (callsBelow 0 g.body && (flatten (pickTable (fun _ => true) p.table 0) 4 x.f).any (sameByCases · g groups))
  | .top fs res, some g => callsBelow id x.f.body && checkFn m (p.sides.take id) (p.map (·.outs.length)) x.i x.o g fs res
  | _, none => false

def Plan.ok (m : Nat) (p : Plan) : Bool :=
  let t := p.lifted
  wfTable 0 p.table && wfTable 0 t && ((p.zip t).zipIdx.all fun e => p.itemOk m t e.2 e.1.1 e.1.2)

/-- The meaning of the functions, and of the functions on halves. -/
def Plan.calls (p : Plan) : Calls := close ⟨fun _ _ => [], fun _ _ => True⟩ 0 p.table
def Plan.halves (p : Plan) : Calls := close p.calls 0 p.lifted

variable {m : Nat} {p : Plan}

theorem Plan.implements (h : p.ok m = true) : Implements p.calls p.table := by
  simp only [Plan.ok, Bool.and_eq_true] at h
  exact close_implements _ _ h.1.1

theorem Plan.pre (h : p.ok m = true) (n : p.table.noAssert = true) {i : Nat} {f : Fn} (e : p.table[i]? = some (some f)) (x : List W) : f.Pre p.calls x := by
  have w : wfTable 0 p.table = true := by simp only [Plan.ok, Bool.and_eq_true] at h; exact h.1.1
  exact (Plan.implements h i f e x).2.1 ((Plan.implements h).pre_all w n (fun j hj y => by rw [Plan.calls, (close_open _ _ j hj).2]; trivial) i x)

theorem Plan.item (h : p.ok m = true) {id x} (e : p[id]? = some x) : p.itemOk m p.lifted id x (x.lifted p.sigs) = true := by
  simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true] at h
  refine h.2 ((x, x.lifted p.sigs), id) (List.mem_zipIdx_iff_getElem?.2 ?_)
  simp [List.getElem?_zip_eq_some, Plan.lifted, e]

theorem Plan.calls_fn (h : p.ok m = true) {id x} (e : p[id]? = some x) : p.calls.fn id = x.f.eval p.calls :=
  funext fun y => (Plan.implements h id x.f (by simp [Plan.table, e]) y).1

theorem Plan.halves_fn (h : p.ok m = true) {id x g} (e : p[id]? = some x) (l : x.lifted p.sigs = some g) :
    p.halves.fn id = g.eval p.halves := by
  simp only [Plan.ok, Bool.and_eq_true] at h
  exact funext fun y => (close_implements _ _ h.1.2 id g (by simp [Plan.lifted, e, l]) y).1

theorem Plan.halves_words {id x} (e : p[id]? = some x) (l : x.lifted p.sigs = none) : p.halves.fn id = p.calls.fn id :=
  (close_open _ _ id (by simp [Plan.lifted, e, l])).1

theorem pick_whole (n : Nat) (x : List W) : pick (wholeWords n) x = pad n x := by
  simp [pick, wholeWords, pad, Part.get, Function.comp_def]

theorem eval_pad (F : Calls) (f : Fn) (x : List W) : f.eval F (pad f.nIn x) = f.eval F x := by
  have : (List.range f.nIn).map ((pad f.nIn x).getD · 0) = (List.range f.nIn).map (x.getD · 0) :=
    List.map_congr_left fun j hj => (pad_getD (List.mem_range.1 hj) x).symm
  simp only [Fn.eval, Fn.nodes, this]

theorem pad_length (l : List W) : pad l.length l = l := by
  apply List.ext_getElem (by simp [pad])
  intro i h1 h2
  simp [pad, h2]

theorem below_mem {k : Nat} {l : List Stmt} (h : callsBelow k l = true) {i a n} (e : .app i a n ∈ l) : i < k := by
  have := List.all_eq_true.1 h _ e
  simpa using this

theorem Plan.src_eval (h : p.ok m = true) {id x} (e : p[id]? = some x) {g} (l : x.lifted p.sigs = some g) (y : List W) :
    x.src.eval p.calls y = x.f.eval p.calls y ∧ callsBelow id x.src.body = true := by
  have k := Plan.item h e
  rw [l] at k
  unfold Plan.itemOk at k
  unfold Item.src
  unfold Item.lifted at l
  split at k <;> simp_all only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, Option.any_eq_true, and_self, true_and]
  rcases k with ⟨rfl, k⟩ | ⟨k0, a, ea, k1⟩
  · exact ⟨rfl, k⟩
  refine ⟨by rw [← sameByCases_sound k1, flatten_sound ((Plan.implements h).inlines _) ea], ?_⟩
  exact List.all_eq_true.2 fun s hs => by
    have := List.all_eq_true.1 k0 s hs
    cases s <;> simp_all

theorem Plan.lifts (h : p.ok m = true) : ∀ id, Lifts p.sigs p.calls.fn p.halves.fn id := by
  intro id
  induction id using Nat.strongRecOn with
  | _ id ih =>
    intro g eg y
    obtain ⟨x, e, es⟩ : ∃ x, p[id]? = some x ∧ x.sig = some g := by
      simp only [Plan.sigs, List.getD_eq_getElem?_getD, List.getElem?_map] at eg
      cases e : p[id]? <;> simp_all
    have k := Plan.item h e
    obtain rfl : (x.ins, x.outs) = g := by unfold Item.sig at es; split at es <;> simp_all
    cases l : x.lifted p.sigs with
    | none =>
      rw [l] at k
      have : x.ins = wholeWords x.f.nIn ∧ x.outs = wholeWords x.f.outs.length := by
        unfold Plan.itemOk at k; unfold Item.sig at es
        split at k <;> simp_all
      rw [Plan.halves_words e l, Plan.calls_fn h e, this.1, this.2, pick_whole, pick_whole, eval_pad]
      have hl : x.f.outs.length = (x.f.eval p.calls y).length := by simp [Fn.eval]
      rw [hl, pad_length]
    | some g =>
      obtain ⟨s1, s2⟩ := Plan.src_eval h e l y
      have l' : liftWith p.sigs x.src x.ins x.outs = some g := by unfold Item.lifted at l; unfold Item.sig at es; split at l <;> simp_all
      rw [Plan.halves_fn h e l, Plan.calls_fn h e, ← s1]
      exact liftWith_eval l' (fun i a n hi => ih i (below_mem s2 hi)) y

/-- What each function does to residues: `S` for those that are proved by hand. -/
def Plan.rel (p : Plan) (S : Nat → List (ZMod m) → List (ZMod m) → Prop) (id : Nat) (a b : List (ZMod m)) : Prop :=
  match p[id]? with
  | some x => match x.how with
    | .cert _ t | .net t | .via _ t => b = t.eval a
    | .pure c => b = c.prog.chain.eval a
    | .words | .given .. => S id a b
    | _ => True
  | none => True

theorem linExpr_eval {v : Nat → ZMod m} {n : Nat} (l : Net.Lin) (h : l.terms.all (·.1 < n) = true) :
    (linExpr l).eval ((List.range n).map v) = l.eval v := by
  obtain ⟨ts, c⟩ := l
  simp only [linExpr, Net.Lin.eval] at h ⊢
  induction ts with
  | nil => simp [Expr.eval, linSum]
  | cons t r ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.foldr_cons, Expr.eval, linSum, ih h.2, add_assoc]
    simp [List.getD_eq_getElem?_getD, h.1]

theorem Plan.steps_sound {S} {v : Nat → ZMod m} {res} : ∀ (fs : List FStep) (n : Nat), p.stepsOk res fs n = true →
    (∀ f ∈ fs, f.Holds (p.rel S) v) →
    (res.map linExpr).map (·.eval (Chain.run ((List.range n).map v) (fs.map fun f => ((p.prog f.id).getD default, f.args.map linExpr)))) =
      res.map (·.eval v)
  | [], n, h, _ => by
    simp only [Plan.stepsOk, List.all_eq_true] at h
    simp only [List.map_nil, Chain.run, List.map_map]
    exact List.map_congr_left fun l hl => linExpr_eval l (List.all_eq_true.2 (h l hl))
  | f :: r, n, h, hs => by
    simp only [Plan.stepsOk, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨t, et, t1, t2⟩, hb⟩, ha⟩, hr⟩ := h
    have ea : (f.args.map linExpr).map (·.eval ((List.range n).map v)) = f.args.map (·.eval v) := by
      rw [List.map_map]
      exact List.map_congr_left fun l hl => linExpr_eval l (List.all_eq_true.1 ha l hl)
    have k := hs f List.mem_cons_self
    obtain ⟨x, ex, ec⟩ := Option.bind_eq_some_iff.1 et
    have k' : (List.range' f.base f.n).map v = t.eval (f.args.map (·.eval v)) := by
      unfold FStep.Holds Plan.rel at k
      unfold Item.chain at ec
      rw [ex] at k
      split at ec <;> simp_all
    simp only [List.map_cons, Chain.run, ea, Plan.prog, et, Option.map_some, Option.getD_some]
    rw [Chain.flat_eval _ _ (by simp [t1]), ← k', hb, ← List.map_append, show List.range n ++ List.range' n f.n = List.range (n + f.n) by
      rw [List.range_add, List.range'_eq_map_range]]
    exact Plan.steps_sound r _ hr fun g hg => hs g (List.mem_cons_of_mem _ hg)

theorem noSide_meets (f : List W → List W) : Meets m noSide noSide f fun _ _ => True :=
  fun _ _ => ⟨⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, trivial⟩

/-- The functions that are proved by hand meet `S`. -/
def Plan.Hand (p : Plan) (S : Nat → List (ZMod m) → List (ZMod m) → Prop) : Prop :=
  ∀ id x, p[id]? = some x → (x.how matches .words | .given ..) → Meets m x.i x.o (p.halves.fn id) (S id)

theorem Plan.net_sound {S id x t g find} (k : p.netOk m id x t g find = true)
    (below : ∀ j i o, (p.sides.take id)[j]? = some (i, o) → Meets m i o (p.halves.fn j) (p.rel S j)) :
    Meets m x.i x.o (g.eval p.halves) fun a b => b = t.eval a := by
  obtain ⟨_, k⟩ := Isa.foundOk_elim k
  split at k
  · rename_i fs res
    simp only [Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨_, k1⟩ := Isa.foundOk_elim k.2
    obtain ⟨hint, -, k2⟩ := (Option.any_eq_true ..).mp k1
    refine (checkFn_sound k.1.1.1 below).mono ?_
    rintro a b ha - ⟨v, hv, hs, rfl⟩
    rw [← slpEquiv_sound k2 (ZMod.natCast_self _) a (ha.trans k.1.2.symm), Chain.flat_eval _ _ ha, hv, ha]
    exact (Plan.steps_sound fs _ k.1.1.2 hs).symm
  · cases k

theorem Plan.meets (h : p.ok m = true) {S} (hS : p.Hand S) :
    ∀ id i o, p.sides[id]? = some (i, o) → Meets m i o (p.halves.fn id) (p.rel S id) := by
  intro id
  induction id using Nat.strongRecOn with
  | _ id ih =>
    intro i o e
    obtain ⟨x, ex, es⟩ : ∃ x, p[id]? = some x ∧ x.sides = (i, o) := by simpa [Plan.sides] using e
    have k := Plan.item h ex
    have below : ∀ j i o, (p.sides.take id)[j]? = some (i, o) → Meets m i o (p.halves.fn j) (p.rel S j) := fun j i o e => by
      rw [List.getElem?_take] at e
      split at e
      · exact ih j ‹_› i o e
      · cases e
    unfold Plan.rel
    unfold Item.sides at es
    unfold Plan.itemOk at k
    simp only [ex]
    cases eh : x.how with
    | raw => rw [eh] at es; cases es; exact noSide_meets _
    | top _ _ => rw [eh] at es; cases es; exact noSide_meets _
    | lanes => rw [eh] at es; cases es; exact noSide_meets _
    | words => rw [eh] at es; cases es; exact hS id x ex (by simp [eh])
    | given _ _ => rw [eh] at es; cases es; exact hS id x ex (by simp [eh])
    | cert c t =>
      rw [eh] at es k; cases es
      cases l : x.lifted p.sigs with
      | none => simp [l] at k
      | some g =>
        simp only [l, Bool.and_eq_true] at k
        rw [Plan.halves_fn h ex l]
        exact (Cert.refines k.2 _ calls_nil).meets
    | pure c =>
      rw [eh] at es k; cases es
      have l : x.lifted p.sigs = some x.f := by simp [Item.lifted, eh]
      simp only [l, Bool.and_eq_true] at k
      rw [Plan.halves_fn h ex l]
      exact (Cert.refines k.2 _ calls_nil).meets
    | net t =>
      rw [eh] at es k; cases es
      cases l : x.lifted p.sigs with
      | none => simp [l] at k
      | some g =>
        simp only [l, Bool.and_eq_true] at k
        rw [Plan.halves_fn h ex l]
        exact Plan.net_sound k.2 below
    | via g' t =>
      rw [eh] at es k; cases es
      cases l : x.lifted p.sigs with
      | none => simp [l] at k
      | some g =>
        simp only [l, Bool.and_eq_true] at k
        rw [Plan.halves_fn h ex l]
        simp only [Plan.ok, Bool.and_eq_true] at h
        rw [funext (sameFn_sound (F := p.halves) ((close_implements p.calls _ h.1.2).inlines _) k.2.1)]
        exact Plan.net_sound k.2.2 below

/-- STATUS: if a plan passes its check and the items proved by hand meet their relations, a function of the plan that takes and gives
whole words meets the relation that its steps define. -/
theorem Plan.top (h : p.ok m = true) {S} (hS : p.Hand S) {id : Nat} {x : Item} {fs res} (ex : p[id]? = some x) (eh : x.how = .top fs res)
    (hw : (x.ins == wholeWords x.f.nIn && x.outs == wholeWords x.f.outs.length && sideBelow x.f.nIn x.i) = true) :
    Meets m x.i x.o (x.f.eval p.calls) (Rel (p.rel S) fs res) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  have k := Plan.item h ex
  unfold Plan.itemOk at k
  rw [eh] at k
  cases l : x.lifted p.sigs with
  | none => simp [l] at k
  | some g =>
    simp only [l, Bool.and_eq_true] at k
    have := checkFn_sound k.2 fun j i o e => by
      rw [List.getElem?_take] at e
      split at e
      · exact Plan.meets h hS j i o e
      · cases e
    intro y hy
    have c := side_congr hw.2 (fun j hj => pad_getD hj y) m
    have e := Plan.lifts h id (x.ins, x.outs) (by simp [Plan.sigs, ex, Item.sig, eh]) y
    have hl : x.f.outs.length = (x.f.eval p.calls y).length := by simp [Fn.eval]
    rw [Plan.halves_fn h ex l, Plan.calls_fn h ex, hw.1.1, hw.1.2, pick_whole, pick_whole, hl, pad_length] at e
    rw [← e, c.2]
    exact this _ (c.1 hy)

end NistP.Arith.Lanes
