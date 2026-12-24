import NistP.SmallBase.Check.RowsMap
import NistP.SmallBase.Check.Windows
/-! # The model of Windows commutes with homomorphisms -/
namespace NistP.SmallBase
variable {α β : Type}

def Tangent.map (f : α → β) (s : Tangent α) : Tangent β := ⟨f s.X, f s.N, f s.Z, f s.U, f s.V, f s.F⟩

namespace Hom
variable {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem opened (p t) : B.opened (both f p) (f t) = (A.opened p t).map f := by simp [Ops.opened, Tangent.map, both, H.one, H.triple, H.add, H.mul]
theorem flip (s : Tangent α) : B.flip (s.map f) = (A.flip s).map f := by simp [Ops.flip, Tangent.map, H.triple, H.dbl, H.add, H.sub, H.mul]
theorem flips (s : Tangent α) : ∀ k, B.flips k (s.map f) = (A.flips k s).map f
  | 0 => rfl
  | k + 1 => by rw [Ops.flips, flips s k, H.flip, Ops.flips]
theorem touch (s : Tangent α) (t) : B.touch (s.map f) (both f t) = (A.touch s t).map f := by simp [Ops.touch, Tangent.map, both, H.triple, H.dbl, H.add, H.sub, H.mul, H.zero]

theorem ladder (ts zz) : B.ladder (ts.map (both f)) (f zz) = two f (A.ladder ts zz) := by
  have e (l : List (α × α)) : ∀ s : Tangent α, (l.map (both f)).foldl (fun s t => B.touch (B.flips 6 s) t) (s.map f) = (l.foldl (fun s t => A.touch (A.flips 6 s) t) s).map f := by
    induction l with
    | nil => exact fun _ => rfl
    | cons t l ih => intro s; rw [List.map_cons, List.foldl_cons, H.flips, H.touch, ih, List.foldl_cons]
  simp only [Ops.ladder, ← List.map_reverse, ← List.map_tail, H.nth, ← H.mul, H.opened, e]
  simp [two, both, Tangent.map, H.mul]

theorem bothWindows (c ps z ks) : B.bothWindows c (ps.map (both f)) (both f z) (ks.map (both f)) = two f (A.bothWindows c ps z ks) := by
  have l (a b z) : B.adds false [(both f a, both f b)] [both f z] = _ := H.adds false [(a, b)] [z]
  have p (a b) : (f a, f b) = both f (a, b) := rfl
  have q : (both f z).1 = f z.1 := rfl
  simp only [Ops.bothWindows, H.cols, state, q, ← List.map_tail, H.ladder, two, H.raised, H.nth, H.raise, l, ← H.mul, p, ← List.map_set, H.chainUp]

theorem lift (s : Tangent α) (a) : ∀ j, B.lift (s.map f) (f a) j = f (A.lift s a j)
  | 0 => rfl
  | j + 1 => by rw [Ops.lift, lift s a j, H.flips, Ops.lift, H.mul]; rfl

theorem scaled (q l) : B.scaled (both f q) (f l) = both f (A.scaled q l) := by simp [Ops.scaled, both, H.mul]
theorem tooth (s : Tangent α) (a v) : B.tooth (s.map f) (f a) v = both f (A.tooth s a v) := by
  have t (s : Tangent α) : ((s.map f).X, (s.map f).N) = both f (s.X, s.N) := rfl
  simp only [Ops.tooth, H.flips, t, H.neg, ← apply_ite (both f), H.lift, H.scaled]

theorem windowComb (p a) : B.windowComb (both f p) (f a) = ((A.windowComb p a).1.map (both f), two f (A.windowComb p a).2) := by
  have m (P l x y) : B.made P (List.map (both f) l) [both f x, both f y] = _ := H.made P l [x, y]
  have g (s : Tangent α) : sixOrder.map (B.tooth (s.map f) (f a)) = (sixOrder.map (A.tooth s a)).map (both f) := by simp [H.tooth]
  simp only [Ops.windowComb, H.ones]
  simp only [← H.one, H.opened, g, H.tooth, H.lift, H.scaled, m]
  cases A.made _ _ _ <;> simp [lists, two, ← H.nth]

end Hom
end NistP.SmallBase
