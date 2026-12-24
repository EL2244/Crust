import NistP.Small.Check.ExtraLift
import NistP.SmallBase.Check.RowsMap
import NistP.SmallBase.Trace.Tie
/-! # LIFT commutes with homomorphisms -/
namespace NistP.SmallBase.Hom
variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem squared : ∀ k a, f (A.squared k a) = B.squared k (f a)
  | 0, _ => rfl
  | k + 1, a => by rw [Ops.squared, squared k, H.mul, Ops.squared]
theorem squares (a k b) : f (A.squares a k b) = B.squares (f a) k (f b) := by rw [Ops.squares, H.mul, H.squared, Ops.squares]
theorem cubic (b x) : f (A.cubic b x) = B.cubic (f b) (f x) := by simp [Ops.cubic, H.add, H.dbl, H.mul, H.sub, H.triple, H.one]
theorem root (n a) : f (A.root n a) = B.root n (f a) := by unfold Ops.root; split <;> simp only [H.squared, H.squares]
theorem allZero : ∀ k v, f (A.allZero k v) = B.allZero k (v.map f)
  | 0, v => by cases v <;> simp [Ops.allZero, H.zero]
  | k + 1, v => by
    simp only [Ops.allZero, List.length_map]
    split
    · cases v <;> simp [H.zero]
    · rw [allZero k]; simp [List.map_zipWith, List.zipWith_map, ← List.map_take, ← List.map_drop, H.add, H.mul]
theorem lifted (n b h xs) : B.lifted n (f b) (f h) (xs.map f) = (f (A.lifted n b h xs).1, (A.lifted n b h xs).2.map f) := by
  simp [Ops.lifted, H.allZero, H.sub, H.mul, H.root, H.cubic, Function.comp_def]
theorem signed (h v y r t) : f (A.signed h v y r t) = B.signed (f h) (f v) (f y) (f r) (f t) := by simp [Ops.signed, H.mul, H.sub, H.dbl, H.one]
end NistP.SmallBase.Hom

namespace NistP.Small.Lift
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (H : SigHom S T φ g)
include H
theorem f_map (n l) : g (f S n l) = f T n (l.map g) := H.call ..
theorem set_map (d) : φ (set S d) = set T (g d) := by simp [set, H.cast, f_map H]
theorem two_map : g (two S) = two T := by simp [two, f_map H, H.num]
theorem four_map : g (four S) = four T := by simp [four, f_map H, two_map H]
theorem five_map : g (five S) = five T := by simp [five, f_map H, four_map H, H.num]
theorem halved_map (h y) : (halved S h y).map g = halved T h (φ y) := by simp [halved, H.num, H.get, H.toHom.mul, set_map H]
theorem bytes_map (n a b) : (bytes S n a b).map g = bytes T n (g a) (g b) := by simp [bytes, H.call, H.num, Function.comp_def]
variable (u : Nat → Nat → δ)
theorem tag_map (i) : g (tag S u i) = tag T (g <| u · ·) i := by simp [tag, f_map H]
theorem abscissa_map (n i) : g (abscissa S n u i) = abscissa T n (g <| u · ·) i := by simp [abscissa, f_map H, Function.comp_def]
theorem again_map (n i) : g (again S n u i) = again T n (g <| u · ·) i := by simp [again, H.get, set_map H, abscissa_map H]
theorem tags_map : ∀ n, g (tags S u n) = tags T (g <| u · ·) n
  | 0 => H.num _
  | n + 1 => by simp [tags, f_map H, tags_map n, tag_map H, four_map H, H.num]
theorem found_map (a b c d n) : found T a b c (g d) (g <| u · ·) n = (φ (found S a b c d u n).1, (found S a b c d u n).2.map φ) := by
  simp only [found, ← H.toHom.lifted, set_map H, H.num, List.map_map, Function.comp_def, abscissa_map H]
theorem ordinate_map (h y i) : g (ordinate S h u y i) = ordinate T h (g <| u · ·) (φ y) i := by simp [ordinate, H.get, H.toHom.signed, set_map H, H.num, five_map H, f_map H, halved_map H, tag_map H]
theorem treeOn_map (a b c d n) : (treeOn S a b c d u n).map g = treeOn T a b c (g d) (g <| u · ·) n := by
  simp [treeOn, found_map H, RTree.map, List.zipIdx_map, List.map_flatMap, List.flatMap_map, f_map H, H.num, H.get, five_map H, two_map H, tags_map H, tag_map H, abscissa_map H,
    halved_map H, ordinate_map H, bytes_map H, again_map H]
omit u in
theorem tree_map (a b c n) : (tree S a b c n).map g = tree T a b c n := by simp [tree, treeOn_map H, H.inp, H.call]
end NistP.Small.Lift
