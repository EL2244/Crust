import NistP.Models.Specs.Rep.Jac
import NistP.Models.Specs.Rep.JacX
import NistP.Models.Link.Rules
import Mathlib.Data.List.GetD
/-!
# The rule of a stage that reads tables

Such a stage returns linear forms in the coordinates of table entries that bits of the scalar select.
-/
namespace NistP.Link
open NistP.Sched

/-- A table of multiples of a point over a common denominator; the coordinates are expressions in the arguments of the stage
(constants for a stored table).  Without `ys` only the x-coordinates are read. -/
structure Tab where
  tbl : Table
  xs : List Expr
  ys : Option (List Expr)
  deriving Repr, Inhabited

structure Pick where
  tab : Nat
  top : Sel
  low : List Sel
  deriving Repr, Inhabited

/-- Result `i` is the linear form `outs[i]` in the coordinates `x₀, y₀, x₁, y₁, ..` of the picked points;
`pre` ties arguments to the scalar; `mark` tells the stages apart. -/
structure Gather where
  nArg : Nat
  mark : Int := 0
  pre : List Pat := []
  tabs : List Tab
  picks : List Pick
  outs : List (List (Int × Nat))
  deriving Repr, Inhabited

/-- A statement without content, by which the coordinates of a picked point are found again. -/
def E.tag (C : Curve) : Entry C := { id := 50, pred := fun _ _ _ => True }

def linE (off : Nat) : List (Int × Nat) → Expr
  | [] => .const 0
  | (c, k) :: l => .add (.smul c (.var (off + k))) (linE off l)

def point (y : Bool) (pt : PLin) (a b f : Expr) : Pat :=
  bif y then { rep := Id.jac, pt := pt, args := [a, b, f] } else { rep := Id.jacX, pt := pt, args := [a, f] }

def Tab.pats (f : Nat) (t : Tab) : List Pat :=
  (List.range (2 ^ t.tbl.low.length)).map fun i =>
    point t.ys.isSome [(t.tbl.entry i, 0)] (t.xs.getD i (.const 0)) ((t.ys.getD []).getD i (.const 0)) (.var f)

namespace Gather
variable (G : Gather)

def tab (k : Pick) : Tab := G.tabs.getD k.tab default

def off : Nat := G.nArg + 1 + G.outs.length

def spec : Spec where
  nArg := G.nArg
  nOut := G.outs.length
  nG := 1
  nH := 2 * G.picks.length
  nPt := 1
  abs := true
  looks := G.picks.map fun k => ⟨(G.tab k).tbl, [(1, 0)], k.top, k.low⟩
  pre := G.pre ++ G.tabs.flatMap (Tab.pats G.nArg)
  post :=
    G.outs.zipIdx.map (fun e => { rep := 0, args := [.var (G.nArg + 1 + e.2), linE G.off e.1] }) ++
    G.picks.zipIdx.flatMap fun e =>
      [point (G.tab e.1).ys.isSome [(1, 1 + e.2)] (.var (G.off + 2 * e.2)) (.var (G.off + 2 * e.2 + 1)) (.var G.nArg),
        { rep := 50, bits := e.1.top :: e.1.low,
          args := [.const G.mark, .var (G.off + 2 * e.2), .var (G.off + 2 * e.2 + 1)] }]

def ok : Bool := G.picks.all fun k => k.tab < G.tabs.length && k.low.length == (G.tab k).tbl.low.length

section
variable {F : Type} [Add F] [Sub F] [Neg F] [Mul F] [IntCast F]

/-- The coordinates of a picked point. -/
def coords (x : Nat) (env : List F) (k : Pick) : List F :=
  let s := k.top.eval x
  let i := index x s k.low
  let y := (((G.tab k).ys.getD []).getD i (.const 0)).eval env
  [((G.tab k).xs.getD i (.const 0)).eval env, if s then y else -y]

/-- The results of the stage. -/
def result (x : Nat) (env : List F) : List F :=
  G.outs.map fun l => (linE 0 l).eval (G.picks.flatMap (G.coords x env))

end
end Gather

/-- Finds the coordinates of a picked point by its `n` bits; argument 0 is the mark. -/
def fetchSpec (n : Nat) : Spec where
  nArg := 3
  nOut := 2
  nBit := n
  pre := [{ rep := 50, bits := (List.range n).map .bit, args := [.var 0, .var 1, .var 2] }]
  post := []

def fetch (n : Nat) : Rule := .virt ⟨3, [], [1, 2]⟩ (fetchSpec n)

theorem fetch_sound {A F : Type} [AddCommGroup A] [CommRing F] (I : Interp A F) (x n : Nat) (R) :
    (fetchSpec n).Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ h => by cases h⟩

/-- Keeps `n` values under the mark that is argument 0. -/
def storeSpec (n : Nat) : Spec where
  nArg := n + 1
  post := [{ rep := 50, args := (List.range (n + 1)).map .var }]

def store (n : Nat) : Rule := .virt noProg (storeSpec n)

theorem store_sound (C : Curve) (I : Interp C.Point C.F) (x n : Nat) (R) (h : Has I (E.tag C) := by rfl) :
    (storeSpec n).Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ hf => by
    obtain rfl := List.mem_singleton.1 hf
    exact h.intro rfl rfl trivial⟩

def loadSpec (n : Nat) : Spec where
  nArg := n + 1
  nOut := n
  pre := [{ rep := 50, args := (List.range (n + 1)).map .var }]
  post := []

def load (n : Nat) : Rule := .virt ⟨n + 1, [], List.range' 1 n⟩ (loadSpec n)

theorem load_sound {A F : Type} [AddCommGroup A] [CommRing F] (I : Interp A F) (x n : Nat) (R) :
    (loadSpec n).Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ h => by cases h⟩

/-- Says nothing: a program with this rule only names values. -/
def names (nArg nOut : Nat) : Spec := { nArg := nArg, nOut := nOut, post := [] }

theorem names_sound {A F : Type} [AddCommGroup A] [CommRing F] (I : Interp A F) (x a b : Nat) (R) :
    (names a b).Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ h => by cases h⟩

theorem index_lt (x : Nat) (s : Bool) : ∀ l : List Sel, index x s l < 2 ^ l.length
  | [] => by simp [index]
  | b :: l => by
    have := index_lt x s l
    simp only [index, List.length_cons, pow_succ]; split <;> omega

theorem linE_eval {F : Type} [CommRing F] (e h : List F) (off : Nat) (he : e.length = off) :
    ∀ l, (linE off l).eval (e ++ h) = (linE 0 l).eval h
  | [] => rfl
  | (c, k) :: l => by
    simp only [linE, Expr.eval, linE_eval e h off he l, Nat.zero_add]
    rw [List.getD_append_right _ _ _ _ (by omega)]; congr 3; omega

theorem getD_flat {α F : Type} (f : α → List F) (hf : ∀ a, (f a).length = 2) (d : F) :
    ∀ (l : List α) (j : Nat) (k : α), l[j]? = some k →
      (l.flatMap f).getD (2 * j) d = (f k).getD 0 d ∧ (l.flatMap f).getD (2 * j + 1) d = (f k).getD 1 d
  | [], _, _, h => by simp at h
  | a :: l, 0, k, h => by
    obtain rfl : a = k := by simpa using h
    rw [List.flatMap_cons, List.getD_append _ _ _ _ (by rw [hf]; omega), List.getD_append _ _ _ _ (by rw [hf]; omega)]
    exact ⟨rfl, rfl⟩
  | a :: l, j + 1, k, h => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hf]; omega),
      List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf,
      show 2 * (j + 1) - 2 = 2 * j by omega, show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega]
    exact getD_flat f hf d l j k (by simpa using h)

theorem length_flat {α F : Type} (f : α → List F) (hf : ∀ a, (f a).length = 2) (l : List α) :
    (l.flatMap f).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; omega

/-- STATUS: If a stage returns the stated linear forms in the coordinates of the entries that the bits select, and
its tables hold the stated multiples of a point over one denominator, then the picked coordinates represent the points
of the look-ups. -/
theorem Gather.sound (C : Curve) (I : Interp C.Point C.F) (x : Nat) (G : Gather) (hG : G.ok = true)
    {R : List C.F → List C.F → Prop}
    (hR : ∀ a f b P, a.length = G.nArg → R a b → (∀ p ∈ G.pre, p.Holds I x P (a ++ [f])) → b = G.result x (a ++ [f]))
    (h0 : Has I (E.eq C) := by rfl) (h3 : Has I (E.tag C) := by rfl) (hj : Has I (E.jac C) := by rfl)
    (hx : Has I (E.jacX C) := by rfl) : G.spec.Sound I x R := by
  intro a g b P y ha hg hb hP hy hab hpre _
  obtain rfl := hy rfl
  obtain ⟨f, g, rfl, hg'⟩ := cons_of_len (n := 0) hg
  obtain rfl := List.length_eq_zero_iff.1 hg'
  obtain ⟨B, P, rfl, hP'⟩ := cons_of_len (n := 0) hP
  obtain rfl := List.length_eq_zero_iff.1 hP'
  have ha : a.length = G.nArg := ha
  have hb : b.length = G.outs.length := hb
  have hb' := hR a f b _ ha hab fun p hp => hpre p (List.mem_append_left _ hp)
  have h2 : ∀ k, (G.coords y (a ++ [f]) k).length = 2 := fun _ => rfl
  have hlen : (a ++ [f] ++ b).length = G.off := by simp [Gather.off, ha, hb]; omega
  refine ⟨G.picks.flatMap (G.coords y (a ++ [f])), length_flat _ h2 _, fun p hp => ?_⟩
  have hf : ∀ r : List C.F, (a ++ [f] ++ r).getD G.nArg ((0 : ℤ) : C.F) = f := fun r => by
    rw [List.append_assoc, List.getD_append_right _ _ _ _ ha.le, ha, Nat.sub_self]; rfl
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨⟨l, i⟩, he, rfl⟩ := List.mem_map.1 hp
    have hi := List.mem_zipIdx_iff_getElem?.1 he
    have hi' : i < G.outs.length := (List.getElem?_eq_some_iff.1 hi).1
    refine h0.intro (Q' := 0) (l' := [_, _]) rfl rfl ?_
    show Expr.eval _ _ = Expr.eval _ _
    rw [linE_eval _ _ _ hlen, Expr.eval, List.getD_append _ _ _ _ (by rw [hlen, Gather.off]; omega),
      List.getD_append_right _ _ _ _ (by simp [ha]), hb']
    simp only [List.length_append, ha, List.length_singleton, Nat.add_sub_cancel_left, Gather.result,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only at hi
    rw [hi]; rfl
  · obtain ⟨⟨k, j⟩, he, hp⟩ := List.mem_flatMap.1 hp
    have hk : G.picks[j]? = some k := List.mem_zipIdx_iff_getElem?.1 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    swap
    · exact h3.intro rfl rfl trivial
    have hok := List.all_eq_true.1 hG k (List.mem_of_getElem? hk)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨c1, c2⟩ := getD_flat _ h2 ((0 : ℤ) : C.F) _ j k hk
    have hmem : G.tab k ∈ G.tabs := by
      rw [Gather.tab, List.getD_eq_getElem _ _ hok.1]; exact List.getElem_mem _
    have hent := hpre _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem,
      List.mem_map.2 ⟨index y (k.top.eval y) k.low, List.mem_range.2 (hok.2 ▸ index_lt ..), rfl⟩⟩))
    have hpt : Lin.eval ([B] ++ G.spec.looks.map (Look.val y [B])) [(1, 1 + j)] =
        if k.top.eval y then (G.tab k).tbl.entry (index y (k.top.eval y) k.low) • B
        else -((G.tab k).tbl.entry (index y (k.top.eval y) k.low) • B) := by
      simp only [Lin.eval, one_smul, add_zero, Gather.spec, List.map_map]
      rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD, List.getElem?_map]
      simp [hk, Look.val, Lin.eval]
    have v1 : ∀ i, (Expr.var (G.off + i)).eval (a ++ [f] ++ b ++ G.picks.flatMap (G.coords y (a ++ [f]))) =
        (G.picks.flatMap (G.coords y (a ++ [f]))).getD i ((0 : ℤ) : C.F) := fun i => by
      rw [Expr.eval, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]
    have v2 : (Expr.var G.nArg).eval (a ++ [f] ++ b ++ G.picks.flatMap (G.coords y (a ++ [f]))) = f := by
      rw [Expr.eval, List.append_assoc _ b, hf]
    have v3 : (Expr.var G.nArg).eval (a ++ [f]) = f := by simpa [Expr.eval] using hf []
    have hB : Lin.eval ([B] ++ G.spec.looks.map (Look.val y [B]))
        [((G.tab k).tbl.entry (index y (k.top.eval y) k.low), 0)] =
        (G.tab k).tbl.entry (index y (k.top.eval y) k.low) • B := by simp [Lin.eval]
    cases hy : (G.tab k).ys.isSome
    all_goals
      simp only [point, hy, cond, Pat.Holds, List.map_cons, List.map_nil, Nat.add_assoc, v1, v2, v3, c1, c2, hpt, hB]
        at hent ⊢
    · obtain ⟨u, w, h, hz, e⟩ := hx.elim hent rfl rfl
      refine hx.intro rfl rfl (show Rep.jacX _ _ _ from ?_)
      split
      · exact ⟨u, w, h, hz, e⟩
      · exact ⟨u, -w, h.neg, hz, e⟩
    · obtain ⟨u, w, h, hz, e, e'⟩ := hj.elim hent rfl rfl
      refine hj.intro rfl rfl (show Rep.jac _ _ _ _ from ?_)
      simp only [Gather.coords, List.getD_cons_zero, List.getD_cons_succ]
      split
      · exact ⟨u, w, h, hz, e, e'⟩
      · exact ⟨u, -w, h.neg, hz, e, by rw [e']; ring⟩

/-! ## Stored tables -/

/-- A stage that reads stored multiples of the base point (point 0 of the table lookups). -/
structure Stored where
  nArg : Nat
  mark : Int := 0
  pre : List Pat := []
  looks : List Look
  outs : List (List (Int × Nat))
  /-- constants that are added to the results -/
  consts : List Int := []
  deriving Repr, Inhabited

def Stored.spec (G : Stored) : Spec where
  nArg := G.nArg
  nOut := G.outs.length
  nH := 2 * G.looks.length
  nPt := 1
  abs := true
  looks := G.looks
  pre := { rep := 7, pt := [(1, 0)] } :: G.pre
  post :=
    G.outs.zipIdx.map (fun e => { rep := 0, args := [.var (G.nArg + e.2),
      .add (linE (G.nArg + G.outs.length) e.1) (.const (G.consts.getD e.2 0))] }) ++
    G.looks.zipIdx.flatMap fun e =>
      let o := G.nArg + G.outs.length + 2 * e.2
      [{ rep := Id.jac, pt := [(1, 1 + e.2)], args := [.var o, .var (o + 1), .const 1] },
        { rep := 50, bits := e.1.top :: e.1.low, args := [.const G.mark, .var o, .var (o + 1)] }]

/-- The results are the stated linear forms in the affine coordinates of the points of the table lookups. -/
def Stored.Rel (C : Curve) (G : Stored) (H : C.Point) (x : Nat) (b : List C.F) : Prop :=
  ∃ h : List C.F, h.length = 2 * G.looks.length ∧
    (∀ j l, G.looks[j]? = some l → IsAff (l.val x [H]) (h.getD (2 * j) 0) (h.getD (2 * j + 1) 0)) ∧
    b = G.outs.zipIdx.map fun e => (linE 0 e.1).eval h + (G.consts.getD e.2 0 : C.F)

/-- STATUS: The rule of a stage that returns linear forms in the coordinates of stored multiples of `H`. -/
theorem Stored.sound (C : Curve) (I : Interp C.Point C.F) (x : Nat) (G : Stored) (H : C.Point)
    {R : List C.F → List C.F → Prop}
    (hR : ∀ a b P, a.length = G.nArg → R a b → (∀ p ∈ G.pre, p.Holds I x P a) → G.Rel C H x b)
    (h0 : Has I (E.eq C) := by rfl) (h3 : Has I (E.tag C) := by rfl) (hj : Has I (E.jac C) := by rfl)
    (h7 : Has I (E.base C H) := by rfl) : G.spec.Sound I x R := by
  intro a g b P y ha hg hb hP hy hab hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  have ha : a.length = G.nArg := ha
  have hb : b.length = G.outs.length := hb
  simp only [List.append_nil] at hpre ⊢
  obtain rfl : B = H := by simpa [E.base, Lin.eval] using h7.elim (hpre _ (List.mem_cons_self ..)) rfl rfl
  obtain ⟨h, hl, hp, hb'⟩ := hR a b _ ha hab fun p hp => hpre p (List.mem_cons_of_mem _ hp)
  have hlen : (a ++ b).length = G.nArg + G.outs.length := by simp [ha, hb]
  refine ⟨h, hl, fun p hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨l, i⟩, he, rfl⟩ := List.mem_map.1 hm
    have hi := List.mem_zipIdx_iff_getElem?.1 he
    have hi' : i < G.outs.length := (List.getElem?_eq_some_iff.1 hi).1
    refine h0.intro (Q' := 0) (l' := [_, _]) rfl rfl ?_
    show Expr.eval _ _ = Expr.eval _ _
    simp only at hi
    simp only [Expr.eval]
    rw [linE_eval _ _ _ hlen, List.getD_append _ _ _ _ (by rw [hlen]; omega),
      List.getD_append_right _ _ _ _ (by simp [ha]), hb']
    simp [ha, List.getD_eq_getElem?_getD, hi]
  · obtain ⟨⟨k, j⟩, he, hm⟩ := List.mem_flatMap.1 hm
    have hk : G.looks[j]? = some k := List.mem_zipIdx_iff_getElem?.1 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    swap
    · exact h3.intro rfl rfl trivial
    have v1 : ∀ i, (Expr.var (G.nArg + G.outs.length + i)).eval (a ++ b ++ h) = h.getD i 0 := fun i => by
      rw [Expr.eval, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]; simp
    refine hj.intro (Q' := k.val y [B]) (l' := [h.getD (2 * j) 0, h.getD (2 * j + 1) 0, 1]) ?_ ?_
      ⟨_, _, hp j k hk, one_ne_zero, by ring, by ring⟩
    · simp only [Lin.eval, one_smul, add_zero, Stored.spec]
      rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD, List.getElem?_map]
      simp [hk]
    · simp only [List.map_cons, List.map_nil, Nat.add_assoc (G.nArg + _), v1]; simp [Expr.eval]

/-! ## Stages whose effect is known in a given case -/

/-- A stage that returns given expressions in its arguments if `pre` holds, such as a selection under a known mask. -/
structure Fixed where
  nArg : Nat
  pre : List Pat := []
  outs : List Expr
  deriving Repr, Inhabited

def Fixed.spec (G : Fixed) : Spec where
  nArg := G.nArg
  nOut := G.outs.length
  abs := true
  pre := G.pre
  post := G.outs.zipIdx.map fun e => { rep := 0, args := [.var (G.nArg + e.2), e.1] }

def exprBelow (n : Nat) : Expr → Bool
  | .var i => i < n
  | .const _ => true
  | .add a b | .sub a b | .mul a b => exprBelow n a && exprBelow n b
  | .neg a | .smul _ a | .sq a => exprBelow n a

theorem expr_append {F : Type} [CommRing F] (a b : List F) :
    ∀ {e : Expr}, exprBelow a.length e = true → e.eval (a ++ b) = e.eval a
  | .var i, h => List.getD_append _ _ _ _ (by simpa [exprBelow] using h)
  | .const _, _ => rfl
  | .add u w, h | .sub u w, h | .mul u w, h => by
    simp only [exprBelow, Bool.and_eq_true] at h
    simp only [Expr.eval, expr_append a b h.1, expr_append a b h.2]
  | .neg u, h | .smul _ u, h | .sq u, h => by simp only [Expr.eval, expr_append a b (e := u) h]

theorem Fixed.sound (C : Curve) (I : Interp C.Point C.F) (x : Nat) (G : Fixed)
    (hG : G.outs.all (exprBelow G.nArg) = true) {R : List C.F → List C.F → Prop}
    (hR : ∀ a b P, a.length = G.nArg → R a b → (∀ p ∈ G.pre, p.Holds I x P a) → b = G.outs.map (Expr.eval a))
    (h0 : Has I (E.eq C) := by rfl) : G.spec.Sound I x R := by
  intro a g b P y ha hg hb hP hy hab hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  have ha : a.length = G.nArg := ha
  simp only [List.append_nil] at hpre
  have hb' := hR a b _ ha hab hpre
  refine ⟨[], rfl, fun p hm => ?_⟩
  obtain ⟨⟨l, i⟩, he, rfl⟩ := List.mem_map.1 hm
  have hi : G.outs[i]? = some l := List.mem_zipIdx_iff_getElem?.1 he
  refine h0.intro (Q' := 0) (l' := [_, _]) rfl rfl ?_
  show Expr.eval _ _ = Expr.eval _ _
  simp only [List.append_nil]
  rw [expr_append _ _ (e := l) (ha ▸ List.all_eq_true.1 hG l (List.mem_of_getElem? hi)), Expr.eval,
    List.getD_append_right _ _ _ _ (by omega), hb']
  simp [ha, List.getD_eq_getElem?_getD, hi]

/-- The entries of the tables are expressions in the arguments alone. -/
def Gather.closed (G : Gather) : Bool :=
  G.tabs.all fun t => t.xs.all (exprBelow G.nArg) && (t.ys.getD []).all (exprBelow G.nArg)

theorem Gather.result_append {F : Type} [CommRing F] {G : Gather} (hG : G.ok = true) (h : G.closed = true) (x : Nat)
    {a : List F} (ha : a.length = G.nArg) (c : List F) : G.result x (a ++ c) = G.result x a := by
  have key : ∀ (l : List Expr) i, l.all (exprBelow G.nArg) = true →
      (l.getD i (.const 0)).eval (a ++ c) = (l.getD i (.const 0)).eval a := fun l i hl => by
    refine expr_append _ _ ?_
    rw [List.getD_eq_getElem?_getD, ha]
    cases e : l[i]? with
    | none => rfl
    | some u => exact List.all_eq_true.1 hl u (List.mem_of_getElem? e)
  unfold Gather.result
  rw [List.flatMap_congr (g := G.coords x a) fun k hk => ?_]
  have hok := List.all_eq_true.1 hG k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hmem : G.tab k ∈ G.tabs := by
    rw [Gather.tab, List.getD_eq_getElem _ _ hok.1]; exact List.getElem_mem _
  have := List.all_eq_true.1 h _ hmem
  rw [Bool.and_eq_true] at this
  simp only [Gather.coords, key _ _ this.1, key _ _ this.2]

end NistP.Link
