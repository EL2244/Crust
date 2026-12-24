import NistP.SmallBase.Check.WindowsMap
import NistP.SmallBase.Check.Chains
/-! # The model of Chains commutes with homomorphisms -/
namespace NistP.SmallBase.Hom
variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β} (H : Hom A B f)
include H

theorem fetch (r i) : B.fetch (r.map f) i = f (A.fetch r i) := by unfold Ops.fetch; split <;> simp [H.one, ← H.zero]
theorem move (r s) : B.move (r.map f) s = (A.move r s).map f := by
  have e (l : List (α × Nat)) : ∀ r : List α, (l.map fun x => (f x.1, x.2)).foldl (fun r x => r.set (s.d + x.2) x.1) (r.map f) = (l.foldl (fun r x => r.set (s.d + x.2) x.1) r).map f := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro r; simp only [List.map_cons, List.foldl_cons, ← List.map_set, ih]
  simp only [Ops.move, H.fetch, ← H.mul, ← H.add, ← H.sub, ← apply_ite f, ← e]
  congr 1
  exact List.ext_getElem (by simp) (by simp)
theorem play (l) : ∀ r, B.play l (r.map f) = (A.play l r).map f := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => intro r; exact (congrArg (B.play l) (H.move r a)).trans (ih _)
theorem plays (l r) : ∀ k, B.plays l k (r.map f) = (A.plays l k r).map f
  | 0 => rfl
  | k + 1 => by rw [Ops.plays, plays l r k, H.play, Ops.plays]
omit H in
theorem give (r t) : Ops.give (r.map f) (both f t) = (Ops.give r t).map f := by simp [Ops.give, both, List.map_set]
theorem many (a) : ∀ k, B.many (f a) k = f (A.many a k)
  | 0 => H.zero.symm
  | k + 1 => by rw [Ops.many, many a k, Ops.many, H.add]
theorem stored (h t) : B.stored h (both f t) = both f (A.stored h t) := by simp only [Ops.stored, Ops.by', both, H.many, apply_ite f, H.sub, H.zero]
theorem opening (h t u z) : B.opening h (both f t) (both f u) (f z) = (A.opening h t u z).map f := by
  simp only [Ops.opening, H.stored, ← H.play, List.map_set, ← give, List.map_replicate, H.zero]; rfl
theorem window (h r t) : B.window h (r.map f) (both f t) = (A.window h r t).map f := by simp only [Ops.window, H.stored, H.plays, give, H.play]
theorem closing (h r t) : B.closing h (r.map f) (both f t) = two f (A.closing h r t) := by simp only [Ops.closing, H.plays, give, H.play, H.fetch]; rfl

theorem columnsOf (h c ps z) : B.columnsOf h c (ps.map (both f)) (both f z) = let t := A.columnsOf h c ps z; (t.1.map (both f), both f t.2.1, f t.2.2) := by
  have o : (B.zero, B.zero) = both f (A.zero, A.zero) := by simp [both, H.zero]
  unfold Ops.columnsOf
  split
  · have := H.adds false ((ps.take (c - h.parts.toNat)).zip ((ps.drop c).take (c - h.parts.toNat))) ((if h.parts then [A.nth ps (c - 1), A.nth ps (2 * c - 1)] else []) ++ [z])
    simp only [List.map_append, apply_ite (List.map (both f)), List.map_cons, List.map_nil, ← H.nth] at this
    simp only [← List.map_take, ← List.map_drop, List.zip_map]
    erw [this]
    simp only [o, H.nth, List.map_append, List.map_take, apply_ite (both f)]; rfl
  split
  · have l (a b d e) : B.adds false [(both f a, both f b), (both f d, both f e)] [] = _ := H.adds false [(a, b), (d, e)] []
    have := H.merge ((List.range c).map fun j => let l := A.adds false [(A.nth ps j, A.nth ps (2 * c + j)), (A.nth ps (c + j), A.nth ps (3 * c + j))] []; ((A.nth l.1 0, A.nth l.1 1), l.2.2))
    simp only [List.map_map, Function.comp_def] at this
    simp only [H.nth, l]
    erw [this]
    simp only [o, state, both, H.mul]
  · rw [o]; rfl

theorem windowSum (h c ps z s n) : B.windowSum h c (ps.map (both f)) (both f z) (f s) (f n) = both f (A.windowSum h c ps z s n) := by
  have e (l : List (α × α)) : ∀ r : List α, (l.map (both f)).foldl (B.window h) (r.map f) = (l.foldl (A.window h) r).map f := by
    induction l with
    | nil => exact fun _ => rfl
    | cons t l ih => intro r; rw [List.map_cons, List.foldl_cons, H.window, ih, List.foldl_cons]
  have u (a b t) : B.chainUp true (both f a) (both f b) [both f t] = _ := H.chainUp true a b [t]
  simp only [Ops.windowSum, H.columnsOf, H.nth, ← List.map_take, ← List.map_tail, ← List.map_reverse, H.opening, e, H.closing, two, u]
  split <;> simp [both, H.mul, H.add, H.sub]

theorem along : ∀ (l) (p : Plane α), B.along l (p.map f) = (A.along l p).map (·.map f)
  | [], _ => rfl
  | k :: l, p => by simp only [Ops.along, H.doubles, along l, List.map_cons]
theorem spreadBy (g) : ∀ k (a b : List (α × α)), B.spreadBy g k (a.map (both f), b.map (both f)) = ((A.spreadBy g k (a, b)).1.map (both f), (A.spreadBy g k (a, b)).2.map (both f))
  | 0, _, _ => rfl
  | k + 1, a, b => by
    have := H.adds true (a.zipIdx.map fun x => (x.1, A.nth b (x.2 % g))) (b.drop g)
    simp only [List.map_map, Function.comp_def] at this
    simp only [Ops.spreadBy, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id, H.nth, ← List.map_drop]
    erw [this]
    exact spreadBy g k ..
theorem windowTables (h bits) (p : Plane α) (z) : B.windowTables h bits (p.map f) (f z) = state f (A.windowTables h bits p z) := by
  have c (l : List Nat) (g : Nat → Nat) (st : List (Plane α)) : l.map (fun q => B.exit3 ((st.map (·.map f)).getD (g q) (p.map f))) ++ [((B.zero, B.zero), f z)] =
      (l.map (fun q => A.exit3 (st.getD (g q) p)) ++ [((A.zero, A.zero), z)]).map (over f) := by
    have d (i) : (st.map (·.map f)).getD i (p.map f) = (st.getD i p).map f := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases st[i]? <;> rfl
    simp only [d, H.exit3, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; simp [over, both, H.zero]
  have s (a : List (α × α)) (y) : a.map (both f) ++ [both f y] = (a ++ [y]).map (both f) := by simp
  simp only [Ops.windowTables, H.along, c, H.common3, state, ← List.map_take, ← List.map_drop, s, H.spreadBy, H.nth]

end NistP.SmallBase.Hom
