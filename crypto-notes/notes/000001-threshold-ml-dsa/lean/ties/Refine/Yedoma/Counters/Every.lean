import Refine.Yedoma.Counters.Lists
/-! # The product of a list

Since each turn takes two members and adds their product, the number of turns that leaves one member is the length less one. -/
noncomputable section
namespace Refine.Yedoma.Counters
variable {σ W S : Type} (G : Gates σ W S)

/-- At most k turns, which stop when one member is left. -/
def merges : ℕ → List (Member W) → Does σ (List (Member W))
  | 0, l => pure l
  | k + 1, l => if l.length ≤ 1 then pure l else do
    let (a, l) ← G.first l
    let (b, l) ← G.first l
    merges k (l ++ [← G.mul a b])
theorem fold_merges (k : ℕ) : ∀ (L : List ℕ) (l : List (Member W)), L.length = l.length - 1 →
    (L.foldlM (init := l) fun l _ => do
      let (a, l) ← G.first l
      let (b, l) ← G.first l
      pure (l ++ [← G.mul a b])) = merges G (L.length + k) l
  | [], l, h => by
    cases k with
    | zero => rfl
    | succ k => rw [List.length_nil, Nat.zero_add, merges, if_pos (by simp at h; omega)]; rfl
  | _ :: L, l, h => by
    rw [List.length_cons] at h
    rw [List.foldlM_cons, List.length_cons, Nat.add_right_comm, merges, if_neg (by omega)]
    simp only [bind_assoc, pure_bind]
    refine bind_same fun _ x _ e₁ => bind_same fun _ y _ e₂ => bind_same fun _ z _ _ => ?_
    have := length_first G e₁; have := length_first G e₂
    simpa only [bind_assoc, pure_bind] using fold_merges k L (y.2 ++ [z]) (by simp; omega)

/-- The product makes the calls of turns that stop at one member, at each count from the length less one on. -/
theorem every_same (l : List (Member W)) (k : ℕ) : G.every l = (·.headD .One) <$> merges G (l.length - 1 + k) l := by
  have := fold_merges G k (List.range (l.length - 1)) l (by simp)
  rw [List.length_range] at this
  rw [← this, map_eq_pure_bind]; rfl
end Refine.Yedoma.Counters
