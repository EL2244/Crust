import NistP.Arith.LanesPlan
import NistP.Arith.Whole.NormSound
/-!
# A table of functions on whole words, each with what it computes

As `LanesPlan.lean`, for code whose limbs are whole words.  Certificates are checked on the rewritten function (`norm`).
-/
namespace NistP.Arith.Whole
open Isa NistP.Word NistP.Arith.Net
open NistP.Arith.Lanes (noSide linExpr hints linExpr_eval noSide_meets below_mem)

inductive How where
  | raw                                   -- is only put in the place of its calls
  | cert (c : Cert) (t : Chain)           -- computes `t`, by the certificate
  | pure (c : Cert)                       -- computes the program of the certificate
  | net (t : Chain)                       -- computes `t`, by its calls
  | via (g : Fn) (t : Chain)              -- is `g`; computes `t`, by the calls of `g`
  | words                                 -- by hand
  | given (g : Fn) (groups : List (List Bits × List Nat))   -- is `g`, as it stands or case by case; by hand
  | top (fs : List FStep) (res : List Net.Lin)   -- its calls are these steps

structure Item where
  f : Fn
  how : How := .raw
  i : Side := noSide
  o : Side := noSide
  keep : List (List Bool) := []           -- a hint for the comparison with the chain (`Chain.cut`)

abbrev Plan := List Item

def Item.src (x : Item) : Fn := match x.how with | .given g _ => g | _ => x.f
def Item.sides (x : Item) : Side × Side := match x.how with | .raw | .top .. => (noSide, noSide) | _ => (x.i, x.o)
def Item.chain (x : Item) : Option Chain := match x.how with | .cert _ t | .net t | .via _ t => some t | .pure c => some c.prog.chain | _ => none

def Plan.table (p : Plan) : Table := p.map (some ·.f)
def Plan.sides (p : Plan) : List (Side × Side) := p.map (·.sides)
def Plan.lens (p : Plan) : List Nat := p.map (·.f.outs.length)
def Plan.prog (p : Plan) (id : Nat) : Option Slp := (p[id]?.bind (·.chain)).map (·.flat)

def Plan.chainOf (p : Plan) (n : Nat) (fs : List FStep) (res : List Net.Lin) : Chain :=
  ⟨n, fs.map fun f => ((p.prog f.id).getD default, f.args.map linExpr), res.map linExpr⟩

/-- Each step runs a known program on earlier elements; the results are elements. -/
def Plan.stepsOk (p : Plan) (res : List Net.Lin) : List FStep → Nat → Bool
  | [], n => res.all (·.terms.all (·.1 < n))
  | f :: r, n => (p[f.id]?.bind (·.chain)).any (fun t => t.nIn == f.args.length && t.outs.length == f.n) && f.base == n &&
      f.args.all (·.terms.all (·.1 < n)) && p.stepsOk res r (n + f.n)

def Plan.netOk (m : Nat) (p : Plan) (id : Nat) (x : Item) (t : Chain) (g : Fn) (find : Slp → Option EquivHints) : Bool :=
  Isa.foundOk (fun _ => (Net.find m (p.sides.take id) x.i x.o g).toOption.map fun r => (r.1, r.2.1)) fun
  | some (fs, res) =>
    let q := (p.chainOf x.i.elems.length fs res).flat
    checkFn m (p.sides.take id) p.lens x.i x.o g fs res && p.stepsOk res fs x.i.elems.length && q.nIn == x.i.elems.length &&
      Isa.foundOk (fun _ => find q) (·.any (slpEquiv m q t))
  | none => false

open FPoly EquivFind in
/-- Not trusted: hints for code that adds sums to its products.  A line is a definition up to a factor and a linear rest, perhaps after one of its
terms is expanded. -/
def findSums (m : Nat) (q : Slp) (t : Chain) (keep : List (List Bool)) : EquivHints := Id.run do
  let (defs, vs) := Chain.cut (FPoly.vars m 0 q.nIn) (FPoly.vars m 0 q.nIn) t.apps keep
  let key := fun (x : Terms) => if !linear x then monic m x else match x with
    | [] => ([], 0)
    | u :: _ => (mulTerm m [] (EquivFind.powMod m u.2 (m - 2)) x, u.2)
  let mut same : Std.HashMap Terms (Nat × Nat) := {}
  for (d, k) in defs.zipIdx.drop q.nIn do
    let (x, c) := key d.t
    if !x.isEmpty && !same.contains x then same := same.insert x (k, EquivFind.powMod m c (m - 2))
  let put := fun (p : Terms) (c k : Nat) => add m p (mulTerm m [] (c % m) (var k - defs.getD k default).t)
  let mut env := FPoly.vars m 0 q.nIn
  let mut hs := #[]
  for e in q.lines do
    let p : FPoly m := e.eval env
    let opened := (p.t, []) :: p.t.filterMap fun u => match u.1 with
      | [g] => if g < q.nIn || linear p.t then none else some (put p.t (m - u.2) g, [(g, g + 1)])
      | _ => none
    let h : Option EquivHint := opened.findSome? fun (x, ex) => same[(key x).1]?.map fun (k, d) => ⟨put x ((key x).2 * d) k, (k, k + 1) :: ex⟩
    env := env ++ [(h.map fun h => ⟨h.form⟩).getD p]
    hs := hs.push h
    if p.t.length > 400 then return ⟨keep, [], []⟩
  return ⟨keep, hs.toList, (q.outs.zip t.outs).map fun (i, e) =>
    (expansions m q.nIn defs none (env.getD i ((0 : Int) : FPoly m) - e.eval vs).t []).getD []⟩

def certOk (m : Nat) (x : Item) (c : Cert) (t : Chain) : Bool :=
  let g := norm x.f
  closed x.f && wfBody g.nIn g.body && c.check m x.i x.o [] g t

def Plan.itemOk (m : Nat) (p : Plan) (id : Nat) (x : Item) : Bool :=
  match x.how with
  | .raw | .words => true
  | .cert c t => certOk m x c t
  | .pure c => certOk m x c c.prog.chain
  | .net t => p.netOk m id x t x.f fun q => if x.keep.isEmpty then hints m q t else some (findSums m q t x.keep)
  | .via g t => sameFn (pickTable (fun _ => true) p.table 0) 3 x.f g &&
      p.netOk m id x t g fun q => some (if x.keep.isEmpty then EquivFind.find m q t else findSums m q t x.keep)
  | .given g groups => g == x.f || (flatten (pickTable (fun _ => true) p.table 0) 4 x.f).any (sameByCases · g groups)
  | .top fs res => checkFn m (p.sides.take id) p.lens x.i x.o x.f fs res

def Plan.ok (m : Nat) (p : Plan) : Bool := wfTable 0 p.table && p.zipIdx.all fun e => p.itemOk m e.2 e.1

/-- The meaning of the functions. -/
def Plan.calls (p : Plan) : Calls := close ⟨fun _ _ => [], fun _ _ => True⟩ 0 p.table

variable {m : Nat} {p : Plan}

theorem Plan.wf (h : p.ok m = true) : wfTable 0 p.table = true := by
  simp only [Plan.ok, Bool.and_eq_true] at h; exact h.1

theorem Plan.implements (h : p.ok m = true) : Implements p.calls p.table := close_implements _ _ (Plan.wf h)

theorem Plan.pre (h : p.ok m = true) (n : p.table.noAssert = true) {i : Nat} {f : Fn} (e : p.table[i]? = some (some f)) (x : List W) : f.Pre p.calls x :=
  (Plan.implements h i f e x).2.1 ((Plan.implements h).pre_all (Plan.wf h) n (fun j hj y => by rw [Plan.calls, (close_open _ _ j hj).2]; trivial) i x)

theorem Plan.item (h : p.ok m = true) {id x} (e : p[id]? = some x) : p.itemOk m id x = true := by
  simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 (x, id) (List.mem_zipIdx_iff_getElem?.2 e)

theorem Plan.calls_fn (h : p.ok m = true) {id x} (e : p[id]? = some x) : p.calls.fn id = x.f.eval p.calls :=
  funext fun y => (Plan.implements h id x.f (by simp [Plan.table, e]) y).1

/-- A function that is given by another one is that one. -/
theorem Plan.src_eval (h : p.ok m = true) {id x} (e : p[id]? = some x) : p.calls.fn id = x.src.eval p.calls := by
  have k := Plan.item h e
  rw [Plan.calls_fn h e]
  unfold Plan.itemOk at k
  unfold Item.src
  split
  · rename_i eh
    simp only [eh, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true] at k
    rcases k with rfl | ⟨a, ea, k1⟩
    · rfl
    · exact funext fun y => by rw [← sameByCases_sound k1, flatten_sound ((Plan.implements h).inlines _) ea]
  · rfl

/-- What each function does to residues: `S` for those that are proved by hand. -/
def Plan.rel (p : Plan) (S : Nat → List (ZMod m) → List (ZMod m) → Prop) (id : Nat) (a b : List (ZMod m)) : Prop :=
  match p[id]? with
  | some x => match x.how with
    | .cert _ t | .net t | .via _ t => b = t.eval a
    | .pure c => b = c.prog.chain.eval a
    | .words | .given .. => S id a b
    | _ => True
  | none => True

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

/-- The functions that are proved by hand meet `S`. -/
def Plan.Hand (p : Plan) (S : Nat → List (ZMod m) → List (ZMod m) → Prop) : Prop :=
  ∀ id x, p[id]? = some x → (x.how matches .words | .given ..) → Meets m x.i x.o (p.calls.fn id) (S id)

theorem Plan.net_sound {S id x t g find} (k : p.netOk m id x t g find = true)
    (below : ∀ j i o, (p.sides.take id)[j]? = some (i, o) → Meets m i o (p.calls.fn j) (p.rel S j)) :
    Meets m x.i x.o (g.eval p.calls) fun a b => b = t.eval a := by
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

theorem certOk_refines {x c t} (k : certOk m x c t = true) (F : Calls) : Refines m x.i x.o (x.f.eval F) (x.f.Pre F) t.eval := by
  simp only [certOk, Bool.and_eq_true] at k
  intro y hy
  obtain ⟨a, b⟩ := Cert.refines k.2 F calls_nil y hy
  obtain ⟨e, q⟩ := norm_sound k.1.1 k.1.2 a
  rw [← e]
  exact ⟨q, b⟩

theorem Plan.meets (h : p.ok m = true) {S} (hS : p.Hand S) :
    ∀ id i o, p.sides[id]? = some (i, o) → Meets m i o (p.calls.fn id) (p.rel S id) := by
  intro id
  induction id using Nat.strongRecOn with
  | _ id ih =>
    intro i o e
    obtain ⟨x, ex, es⟩ : ∃ x, p[id]? = some x ∧ x.sides = (i, o) := by simpa [Plan.sides] using e
    have k := Plan.item h ex
    have below : ∀ j i o, (p.sides.take id)[j]? = some (i, o) → Meets m i o (p.calls.fn j) (p.rel S j) := fun j i o e => by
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
    | words => rw [eh] at es; cases es; exact hS id x ex (by simp [eh])
    | given _ _ => rw [eh] at es; cases es; exact hS id x ex (by simp [eh])
    | cert c t => rw [eh] at es k; cases es; rw [Plan.calls_fn h ex]; exact (certOk_refines k _).meets
    | pure c => rw [eh] at es k; cases es; rw [Plan.calls_fn h ex]; exact (certOk_refines k _).meets
    | net t => rw [eh] at es k; cases es; rw [Plan.calls_fn h ex]; exact Plan.net_sound k below
    | via g t =>
      rw [eh] at es k; cases es
      simp only [Bool.and_eq_true] at k
      rw [Plan.calls_fn h ex, funext (sameFn_sound ((Plan.implements h).inlines _) k.1)]
      exact Plan.net_sound k.2 below

/-- STATUS: if a plan passes its check and the items proved by hand meet their relations, a function of the plan meets the relation
that its steps define. -/
theorem Plan.top (h : p.ok m = true) {S} (hS : p.Hand S) {id : Nat} {x : Item} {fs res} (ex : p[id]? = some x) (eh : x.how = .top fs res) :
    Meets m x.i x.o (x.f.eval p.calls) (Rel (p.rel S) fs res) := by
  have k := Plan.item h ex
  unfold Plan.itemOk at k
  rw [eh] at k
  exact checkFn_sound k fun j i o e => by
    rw [List.getElem?_take] at e
    split at e
    · exact Plan.meets h hS j i o e
    · cases e

def hasChain (p : Plan) (id : Nat) (t : Chain) : Bool := (p[id]?.bind (·.chain)) == some t

theorem rel_chain {S id t} (h : hasChain p id t = true) (a b : List (ZMod m)) : p.rel S id a b ↔ b = t.eval a := by
  simp only [hasChain, beq_iff_eq, Option.bind_eq_some_iff] at h
  obtain ⟨x, e, h⟩ := h
  unfold Plan.rel
  unfold Item.chain at h
  rw [e]
  split at h <;> simp_all

theorem rel_hand {S id y} (e : p[id]? = some y) (hy : (y.how matches .words) ∨ (y.how matches .given ..)) (a b : List (ZMod m))
    (k : p.rel S id a b) : S id a b := by
  unfold Plan.rel at k
  rw [e] at k
  cases eh : y.how <;> simp_all

/-- The functions `r` have the numbers from `n` on. -/
def after (n : Nat) (l r : Plan) : Plan := (List.range n).map (l.toArray.getD · { f := default }) ++ r

theorem after_table {n l r i f} (h : r.table[i]? = some f) : (after n l r).table[n + i]? = some f := by
  rw [after, Plan.table, List.map_append, List.getElem?_append_right (by simp)]
  simpa [Plan.table] using h

end NistP.Arith.Whole
