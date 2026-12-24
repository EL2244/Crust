import NistP.GoSmall.Check.Model
import NistP.SmallBase.Check.RowsMap
/-! # The model commutes with homomorphisms -/
namespace NistP.GoSmall
export SmallBase (Hom both state two lists over)
end NistP.GoSmall

namespace NistP.SmallBase.Hom
variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem entered (x n) : B.entered (f x) (f n) = (A.entered x n).map f := by
  simp only [Ops.entered, ← H.plane, H.mul, H.sub, H.dbl, H.triple, H.one]

theorem prongs (k k' s x y) : B.prongs (f k) (f k') s (f x) (f y) = (A.prongs k k' s x y).map (over f) := by
  simp [Ops.prongs, ← H.add, H.entered, H.states, H.leave, over]

theorem sorted (t m) : B.sorted (t.map (both f)) (m.map (both f)) = lists f (A.sorted t m) := by
  simp only [Ops.sorted, H.made, List.length_map]
  cases A.made _ _ _ <;> simp [lists, H.nth]

theorem powers (a : Option α) : B.powers (a.map f) = both f (A.powers a) := by cases a <;> simp [Ops.powers, both, H.mul, H.one]

theorem commons (p : List ((α × α) × α)) : B.common ((p.map (over f)).map (·.1)) ((p.map (over f)).map (·.2)) = state f (A.common (p.map (·.1)) (p.map (·.2))) := by
  rw [← H.common]; simp [over, Function.comp_def]

theorem together (k k' s x y) : B.together (f k) (f k') s (f x) (f y) = state f (A.together k k' s x y) := by
  simp only [Ops.together, H.prongs, H.commons]

theorem tabled (s t m) : B.tabled s (t.map (both f)) m = state f (A.tabled s t m) := by
  have e (l x) : B.sorted (List.map (both f) l) [both f x] = _ := H.sorted l [x]
  simp only [Ops.tabled, ← List.map_take, ← List.map_drop, H.ones, e, lists, H.nth, state]

theorem kept {i j} (h : ∀ a, j (f a) = f (i a)) (k k' s x y) (a : Option α) :
    B.kept j (f k) (f k') s (f x) (f y) (a.map f) = (two f (A.kept i k k' s x y a).1, (A.kept i k k' s x y a).2.map (·.map (both f))) := by
  have e (r : List (α × α) × α × α) : B.affine (state f r) (j (state f r).2.2) = (A.affine r (i r.2.2)).map (both f) := by rw [← H.affine, ← h]; rfl
  simp only [Ops.kept, H.together, e, H.powers, H.nth, H.raise, H.tabled, H.raised, two, List.map_map, Function.comp_def]

theorem seen (k k' s x y a) : B.seen (f k) (f k') s (f x) (f y) (f a) = (two f (A.seen k k' s x y a).1, (A.seen k k' s x y a).2.map (both f)) := by
  have z : [((B.zero, B.zero), f a)] = [((A.zero, A.zero), a)].map (over f) := by simp [over, both, H.zero]
  have e (l x y) : B.sorted (List.map (both f) l) [both f x, both f y] = _ := H.sorted l [x, y]
  simp only [Ops.seen, H.prongs, z, ← List.map_append, H.commons, state, ← List.map_take, H.nth, e, lists, two]

theorem summed (c h ps) : B.summed c (two f h) (ps.map (both f)) = two f (A.summed c h ps) := by
  simp only [Ops.summed, List.length_map]
  split <;> simp only [two, H.ones, H.cols, state, H.raise, H.chainUp]

end NistP.SmallBase.Hom
