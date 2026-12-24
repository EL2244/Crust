import NistP.SmallBase.Check.Model
/-! # The model commutes with homomorphisms -/
namespace NistP.SmallBase

structure Hom {α β : Type} (A : Ops α) (B : Ops β) (f : α → β) : Prop where
  zero : f A.zero = B.zero
  one : f A.one = B.one
  add : ∀ a b, f (A.add a b) = B.add (f a) (f b)
  sub : ∀ a b, f (A.sub a b) = B.sub (f a) (f b)
  mul : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)

variable {α β : Type}
def both (f : α → β) (p : α × α) : β × β := (f p.1, f p.2)
def state (f : α → β) (s : List (α × α) × (α × α)) : List (β × β) × (β × β) := (s.1.map (both f), both f s.2)
def Plane.map (f : α → β) (p : Plane α) : Plane β := ⟨f p.e, f p.t, f p.w, f p.σ, f p.η⟩

namespace Hom
variable {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem cofactors (h : List α) : B.cofactors (h.map f) = ((A.cofactors h).1.map f, f (A.cofactors h).2) := by
  induction hn : h.length using Nat.strongRecOn generalizing h with
  | _ n ih =>
    rw [Ops.cofactors.eq_def B, Ops.cofactors.eq_def A h, List.length_map]
    split
    · have := ih _ (by simp only [← hn, List.length_append, List.length_zipWith, List.length_take, List.length_drop]; omega)
        (List.zipWith A.mul (h.take (h.length / 2)) (h.drop (h.length - h.length / 2)) ++ (h.take (h.length - h.length / 2)).drop (h.length / 2)) rfl
      simp only [List.map_append, List.map_zipWith, H.mul, List.map_drop, List.map_take] at this
      simp only [List.length_map, ← List.map_take, ← List.map_drop, List.zipWith_map] at this ⊢
      rw [this]
      simp only [List.map_append, List.map_zipWith, H.mul, ← List.map_take, ← List.map_drop, List.zipWith_map]
    · match h with
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [H.mul, H.zero]

theorem chord (w c m s) : B.chord (f w) (f c) (f m) (both f s) = both f (A.chord w c m s) := by
  simp [Ops.chord, both, H.mul, H.add, H.sub]

theorem slopes (h e : List α) : B.slopes (h.map f) (e.map f) = ((A.slopes h e).1.map f, f (A.slopes h e).2) := by
  match h with
  | [q] => rfl
  | [] =>
    have := H.cofactors []; simp only [List.map_nil] at this
    simp [Ops.slopes, this, List.map_zipWith, H.mul, List.zipWith_map]
  | a :: b :: l =>
    have := H.cofactors (a :: b :: l); simp only [List.map_cons] at this
    simp [Ops.slopes, this, List.map_zipWith, H.mul, List.zipWith_map]

theorem sums (p q) : B.sums (p.map (both f)) (q.map (both f)) = ((A.sums p q).1.map (both f), f (A.sums p q).2) := by
  have e := H.slopes (List.zipWith (fun a b => A.sub b.1 a.1) p q) (List.zipWith (fun a b => A.sub b.2 a.2) p q)
  simp only [List.map_zipWith, H.sub] at e
  simp only [Ops.sums, List.zipWith_map, both, e, List.map_zipWith, ← H.mul, ← H.add, Prod.mk.injEq, and_true]
  have e2 : List.zipWith (fun a b => (f (A.add a.1 b.1), f (A.add a.2 b.2))) p q =
    (List.zipWith (fun a b => (A.add a.1 b.1, A.add a.2 b.2)) p q).map (both f) := by simp [List.map_zipWith, both]
  rw [e2, List.zipWith_map]
  simp only [H.chord]
  rfl

theorem level (p q z) : B.level (p.map (both f)) (q.map (both f)) (both f z) = state f (A.level p q z) := by
  simp [Ops.level, H.sums, state, both, H.mul, H.add]

theorem common (ps zs) : B.common (ps.map (both f)) (zs.map f) = state f (A.common ps zs) := by
  simp [Ops.common, H.cofactors, state, both, List.zipWith_map, List.map_zipWith, H.mul]

theorem enter (k x n) : B.enter (f k) (f x) (f n) = (A.enter k x n).map f := by
  simp [Ops.enter, Plane.map, H.mul, H.add, H.sub, H.one]

theorem double (p) : B.double (p.map f) = (A.double p).map f := by
  simp [Ops.double, Plane.map, H.mul, H.sub]

theorem leave (k k' p) : B.leave (f k) (f k') (p.map f) = (both f (A.leave k k' p).1, f (A.leave k k' p).2) := by
  simp [Ops.leave, Plane.map, both, H.mul, H.add, H.sub]

theorem doubles : ∀ k p, B.doubles k (p.map f) = (A.doubles k p).map f
  | 0, _ => rfl
  | k + 1, p => by rw [Ops.doubles, Ops.doubles, H.double, doubles k]

theorem chain (c) : ∀ t p, B.chain c t (p.map f) = (A.chain c t p).map (·.map f)
  | 0, _ => rfl
  | t + 1, p => by rw [Ops.chain, Ops.chain, H.doubles, chain c t, List.map_cons]

theorem raise (p z) : B.raise (both f p) (both f z) = both f (A.raise p z) := by simp [Ops.raise, both, H.mul]
theorem neg (p) : B.neg (both f p) = both f (A.neg p) := by simp [Ops.neg, both, H.sub, H.zero]

theorem affine (r i) : B.affine (state f r) (f i) = (A.affine r i).map (both f) := by
  simp [Ops.affine, state, Ops.raise, both, H.mul, Function.comp_def]

end Hom
end NistP.SmallBase
