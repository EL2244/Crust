import NistP.Small.Check.ExtraBatch
import NistP.Small.Extra.LiftMap
/-! # The models of batches commute with homomorphisms -/
namespace NistP.SmallBase.Hom
variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem getD (l : List α) (i) : (l.map f).getD i B.zero = f (l.getD i A.zero) := by simp [← H.zero]
theorem unchain (u) : ∀ r l, B.unchain (f u) (f l) (r.map f) = ((A.unchain u l r).1.map f, f (A.unchain u l r).2)
  | [], _ => rfl
  | h :: r, l => by simp only [List.map_cons, Ops.unchain, ← H.mul, unchain u r]
theorem strand (n h c) : B.strand n (h.map f) c = (A.strand n h c).map f := by simp only [Ops.strand, List.length_map, H.getD, List.map_map, Function.comp_def]
theorem foldl : ∀ (l : List α) a, (l.map f).foldl B.mul (f a) = f (l.foldl A.mul a)
  | [], _ => rfl
  | x :: l, a => by rw [List.map_cons, List.foldl_cons, ← H.mul, foldl l, List.foldl_cons]
theorem ends (n h) : B.ends n (h.map f) = ((A.ends n h).1.map f, f (A.ends n h).2) := by
  simp only [Ops.ends, ← H.others, H.strand, H.getD, H.foldl, List.map_map, Function.comp_def]
theorem inverses (n h i) : B.inverses n (h.map f) (f i) = (A.inverses n h i).map f := by
  simp only [Ops.inverses, H.ends, H.getD, H.strand, ← H.mul, H.unchain, List.length_map, List.map_map, Function.comp_def, ← List.map_cons]
  refine List.map_congr_left fun j _ => ?_
  rw [← H.getD]
  by_cases c : j % n < n <;> simp [c]
theorem gaps (ps) : B.gaps (ps.map (two f)) = (A.gaps ps).map f := by simp [Ops.gaps, two, both, H.sub]
theorem row (n ps i) : B.row n (ps.map (two f)) (f i) = (A.row n ps i).map (both f) := by
  simp [Ops.row, H.gaps, H.inverses, List.map_zipWith, List.zipWith_map, Ops.plus, two, both, H.sub, H.mul, H.dbl]
theorem offAll (g b o ps) : B.offAll g (f b) (f o) (ps.map (both f)) = f (A.offAll g b o ps) := by simp [Ops.offAll, H.sub, H.zero, H.allZero, H.cubic, H.mul, H.nth, both, Function.comp_def]
theorem levels : ∀ (L : List Level) st, L.foldl B.next (lists f st) = lists f (L.foldl A.next st)
  | [], _ => rfl
  | x :: L, st => by rw [List.foldl_cons, H.next, levels L, List.foldl_cons]
theorem heads (g ts) : B.heads g (ts.map (both f)) = state f (A.heads g ts) := by
  have := H.levels (headLevels g) (ts, [(A.one, A.one)])
  simp only [lists, List.map_cons, List.map_nil, ← H.ones] at this
  simp only [Ops.heads, this, H.nth, state, both, H.dbl, H.sub, H.zero]
theorem halves (g a n l) : B.halves g a n (l.map (both f)) = (A.halves g a n l).map (two f) := by
  simp only [Ops.halves, H.nth, List.map_map]
  exact List.map_congr_left fun e _ => by simp only [Function.comp, two]; split <;> simp [Ops.neg, both, H.sub, H.zero]
theorem twiceY (l) : B.twiceY (l.map (both f)) = (A.twiceY l).map (both f) := by simp [Ops.twiceY, both, H.add]
end NistP.SmallBase.Hom

