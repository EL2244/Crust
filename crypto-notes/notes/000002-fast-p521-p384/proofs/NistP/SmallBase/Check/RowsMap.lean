import NistP.SmallBase.Check.ModelMap
import NistP.SmallBase.Check.Rows
/-! # The model of Rows commutes with homomorphisms -/
namespace NistP.SmallBase
variable {α β : Type}

def two (f : α → β) (p : (α × α) × (α × α)) : (β × β) × (β × β) := (both f p.1, both f p.2)
def over (f : α → β) (p : (α × α) × α) : (β × β) × β := (both f p.1, f p.2)
def lists (f : α → β) (p : List (α × α) × List (α × α)) : List (β × β) × List (β × β) := (p.1.map (both f), p.2.map (both f))
def Turn.map (f : α → β) (s : Turn α) : Turn β := ⟨f s.z, f s.e, f s.X, f s.w, f s.b⟩

namespace Hom
variable {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem dbl (a) : f (A.dbl a) = B.dbl (f a) := H.add ..
theorem triple (a) : f (A.triple a) = B.triple (f a) := by simp [Ops.triple, H.add, H.dbl]

theorem nth (l i) : B.nth (l.map (both f)) i = both f (A.nth l i) := by
  simp only [Ops.nth, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp [both, H.zero]

theorem others (h : List α) : B.others (h.map f) = ((A.others h).1.map f, f (A.others h).2) := by
  match h with
  | [q] => simp [Ops.others, H.one]
  | [] => exact H.cofactors []
  | a :: b :: l => exact H.cofactors (a :: b :: l)

theorem secants (w c l ps) : B.secants (f w) (f c) (l.map f) (ps.map (two f)) = (A.secants w c l ps).map (both f) := by
  simp [Ops.secants, Ops.secant, List.zipWith_map, List.map_zipWith, two, both, H.mul, H.add, H.sub]

theorem adds (b ps more) : B.adds b (ps.map (two f)) (more.map (both f)) =
    ((A.adds b ps more).1.map (both f), (A.adds b ps more).2.1.map (both f), f (A.adds b ps more).2.2) := by
  have e : (ps.map (two f)).map (fun p => B.sub p.1.1 p.2.1) = (ps.map fun p => A.sub p.1.1 p.2.1).map f := by simp [two, both, H.sub]
  have n : (ps.map (two f)).map (fun p => (p.1, B.neg p.2)) = (ps.map fun p => (p.1, A.neg p.2)).map (two f) := by simp [two, H.neg]
  simp only [Ops.adds, e, n, H.others, ← H.dbl, ← H.mul, H.secants]
  cases b <;> simp [both, H.mul, H.dbl]

theorem merge (ps : List (((α × α) × (α × α)) × α)) : B.merge (ps.map fun p => (two f p.1, f p.2)) = state f (A.merge ps) := by
  have e : (ps.map fun p => (two f p.1, f p.2)).map (fun p => B.sub p.1.1.1 p.1.2.1) = (ps.map fun p => A.sub p.1.1.1 p.1.2.1).map f := by simp [two, both, H.sub]
  have z (h : List α) : List.zipWith (fun p h => B.dbl (B.mul p.2 h)) (ps.map fun p => (two f p.1, f p.2)) (h.map f) = (List.zipWith (fun p h => A.dbl (A.mul p.2 h)) ps h).map f := by
    simp [List.zipWith_map, List.map_zipWith, H.dbl, H.mul]
  have s (w c l p) : B.secants (f w) (f c) [f l] [two f p] = _ := H.secants w c [l] [p]
  simp only [Ops.merge, e, z, H.cofactors]
  simp only [List.zip_map, List.zipWith_map_left, List.zipWith_map_right (f := Prod.map f f), Prod.map, ← H.mul, ← H.dbl, s, state, both, List.map_flatten, List.map_zipWith]

omit H in
theorem zip (p q : List (α × α)) : (p.map (both f)).zip (q.map (both f)) = (p.zip q).map (two f) := List.zip_map

theorem thin : ∀ d (st : List (α × α) × α), B.thin d (st.1.map (both f), f st.2) = ((A.thin d st).1.map (both f), f (A.thin d st).2)
  | 0, _ => rfl
  | d + 1, st => by
    simp only [Ops.thin, List.length_map]
    split
    · rfl
    · rw [← thin d]; simp only [← List.map_take, ← List.map_drop, zip, H.adds, List.map_append, H.mul]

theorem cols (c ps) : B.cols c (ps.map (both f)) = state f (A.cols c ps) := by
  have e (d) (g : Nat → Nat) (l : List Nat) := H.thin d (l.map fun m => A.nth ps (g m), A.one)
  simp only [List.map_map, Function.comp_def, H.one] at e
  simp only [Ops.cols, List.length_map, H.nth, e, ← H.merge, List.map_map, Function.comp_def, two]

theorem turn (s m t v) : B.turn (s.map f) (f m) (both f t) (f v) = (A.turn s m t v).map f := by
  simp [Ops.turn, Turn.map, both, H.mul, H.add, H.sub, H.dbl]

theorem turns : ∀ (l : List (α × α)) s m, B.turns (s.map f) (f m) (l.map (both f)) = ((A.turns s m l).1.map f, f (A.turns s m l).2)
  | [], _, _ => rfl
  | t :: r, s, m => by rw [List.map_cons, Ops.turns, Ops.turns, H.nth, ← turns r, ← H.turn]; rfl

theorem chainUp (b r z ts) : B.chainUp b (both f r) (both f z) (ts.map (both f)) = two f (A.chainUp b r z ts) := by
  have := H.turns ts.reverse ⟨z.1, z.2, r.1, r.2, if b then A.mul (A.nth ts.reverse 0).1 z.1 else (A.nth ts.reverse 0).1⟩ A.zero
  simp only [Turn.map, apply_ite f, H.mul, H.zero] at this
  simp only [Ops.chainUp, ← List.map_reverse, H.nth, both, this, two, H.sub, H.mul]

theorem ones : (B.one, B.one) = both f (A.one, A.one) := by simp [both, H.one]

theorem rowsSum (c s ps) : B.rowsSum c (both f s) (ps.map (both f)) = two f (A.rowsSum c s ps) := by
  simp only [Ops.rowsSum, List.length_map, H.ones, H.cols, state, H.raise, H.chainUp]
  split <;> simp only [two, H.raise]

theorem topSum (c ps) : B.topSum c (ps.map (both f)) = two f (A.topSum c ps) := by
  simp only [Ops.topSum, H.ones, H.cols, state, H.nth, ← List.map_take, H.chainUp, two, H.raise]

theorem thin4 : ∀ d (st : List (α × α) × α), B.thin4 d (st.1.map (both f), f st.2) = ((A.thin4 d st).1.map (both f), f (A.thin4 d st).2)
  | 0, _ => rfl
  | d + 1, st => by
    simp only [Ops.thin4, List.length_map]
    split
    · rfl
    · rw [← thin4 d]; simp only [← List.map_take, ← List.map_drop, zip, H.adds, List.map_append, H.mul]

theorem meet (Q l p q) : B.meet (f Q) (f l) (both f p) (both f q) = both f (A.meet Q l p q) := by simp [Ops.meet, Ops.secant, both, H.mul, H.add, H.sub, H.dbl]
theorem ahead4 (t : List (α × α) × α) : B.ahead4 (t.1.map (both f), f t.2) = f (A.ahead4 t) := by simp only [Ops.ahead4, H.nth]; simp [both, H.mul, H.sub, H.dbl]
theorem twoUp : ∀ (l : List (List (α × α) × α)) R z, B.twoUp (R.map (both f)) (f z) (l.map fun t => (t.1.map (both f), f t.2)) = (both f (A.twoUp R z l).1, f (A.twoUp R z l).2)
  | [], R, z => by cases R <;> simp [Ops.twoUp, both, H.zero]
  | t :: l, R, z => by
    have s (p q : α × α) : B.sub (both f p).1 (both f q).1 = f (A.sub p.1 q.1) := (H.sub ..).symm
    simp only [List.map_cons, Ops.twoUp]
    rw [← twoUp l]
    cases R <;> cases l <;> simp only [Option.map, List.map_cons, List.map_nil, List.head?_nil, List.head?_cons, Option.elim, H.nth, H.ahead4, s, ← H.mul, ← H.dbl, ← H.one, H.meet]
theorem twoSums (c ps) : B.twoSums c (ps.map (both f)) = two f (A.twoSums c ps) := by
  have e (d) (g : Nat → Nat) (l : List Nat) := H.thin4 d (l.map fun m => A.nth ps (g m), A.one)
  have u (l) := H.twoUp l none A.one
  simp only [List.map_map, Function.comp_def, H.one, Option.map] at e u
  simp only [Ops.twoSums, List.length_map, H.nth, e]
  rw [← Function.comp_def (fun t : List (α × α) × α => (t.1.map (both f), f t.2)), ← List.map_map, u]
  simp [two, both, H.mul]

theorem raised (l : List (α × α)) (z) : (l.map (both f)).map (B.raise · (both f z)) = (l.map (A.raise · z)).map (both f) := by simp [H.raise]

theorem bothSum (c ps s z ks) : B.bothSum c (ps.map (both f)) (both f s) (both f z) (ks.map (both f)) = two f (A.bothSum c ps s z ks) := by
  have a (l x) : B.adds false (List.map (two f) l) [both f x] = _ := H.adds false l [x]
  simp only [Ops.bothSum, H.ones, H.cols, state, ← List.map_take, ← List.map_drop, H.raised, zip, a, H.nth, H.chainUp, two, H.raise]

theorem plane (σ η t h) : B.plane (f σ) (f η) (f t) (f h) = (A.plane σ η t h).map f := by simp [Ops.plane, Plane.map, H.sub]

theorem entry6 (x n) : B.entry6 (f x) (f n) = ((A.entry6 x n).1.map f, f (A.entry6 x n).2) := by
  simp [Ops.entry6, H.mul, H.sub, H.dbl, H.triple, H.one]

theorem exit3 (p) : B.exit3 (p.map f) = over f (A.exit3 p) := by simp [Ops.exit3, Plane.map, over, both, H.mul, H.add, H.sub, H.dbl, H.triple]

theorem common3 (ps) : B.common3 (ps.map (over f)) = state f (A.common3 ps) := by
  have e : (ps.map (over f)).map (·.2) = (ps.map (·.2)).map f := by simp [over]
  simp only [Ops.common3, e, H.cofactors]
  simp [state, over, both, List.zipWith_map, List.map_zipWith, H.mul, H.triple]

theorem states (s p) : B.states s (p.map f) = ((A.states s p).1.map f, (A.states s p).2.map (·.map f)) := by
  simp only [Ops.states, H.double, H.doubles, H.chain]; split <;> simp [List.map_dropLast]

theorem picked (pool l) : B.picked (pool.map (both f)) l = (A.picked pool l).map (two f) := by simp [Ops.picked, H.nth, two]

theorem next (st L) : B.next (lists f st) L = lists f (A.next st L) := by
  have e : L.pass.map (B.nth (st.1.map (both f))) = (L.pass.map (A.nth st.1)).map (both f) := by simp [H.nth]
  simp only [Ops.next, lists, H.picked, e, ← List.map_append, H.adds, ← List.map_take, ← List.map_drop]

theorem made (P teeth more) : B.made P (teeth.map (both f)) (more.map (both f)) = (A.made P teeth more).map (lists f) := by
  have e : ∀ (l : List Level) st, l.foldl B.next (lists f st) = lists f (l.foldl A.next st) := fun l => by induction l <;> simp [H.next, *]
  have := e P.levels (teeth, more)
  simp only [lists] at this
  simp only [Ops.made, this, H.picked, H.adds, List.map_map, Function.comp_def, lists]

theorem exits (l : List (Plane α)) : (l.map (·.map f)).map B.exit3 = (l.map A.exit3).map (over f) := by simp [H.exit3]

theorem keptComb (s p) : B.keptComb s (p.map f) = (A.keptComb s p).map (state f) := by
  have i (c : Prop) [Decidable c] (x : Plane α) : (if c then [x.map f] else []) = (if c then [x] else []).map (·.map f) := by split <;> rfl
  have m (P l x) : B.made P (List.map (both f) l) [both f x] = _ := H.made P l [x]
  simp only [Ops.keptComb, H.states, i, ← List.map_take, ← List.map_drop, ← List.map_append, H.exits, H.common3, state, List.length_map, m, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun m => ?_)
  split <;> simp [lists, state, H.nth, List.map_flatMap, Function.comp_def]

theorem onceComb (s p x) : B.onceComb s (p.map f) (f x) = ((A.onceComb s p x).1.map (both f), two f (A.onceComb s p x).2) := by
  have g (l : List (Plane α)) : sixOrder.map ((l.map (·.map f)).getD · (p.map f)) = (sixOrder.map (l.getD · p)).map (·.map f) := by simp
  have z : [((B.zero, B.zero), f x)] = [((A.zero, A.zero), x)].map (over f) := by simp [over, both, H.zero]
  have o (y : Plane α) : [y.map f] = [y].map (·.map f) := rfl
  have m (P l x y) : B.made P (List.map (both f) l) [both f x, both f y] = _ := H.made P l [x, y]
  simp only [Ops.onceComb, H.states, g, o, z, ← List.map_append, H.exits, H.common3, state, ← List.map_take, H.nth, m]
  cases A.made _ _ _ <;> simp [lists, two, ← H.nth]

end Hom
end NistP.SmallBase
