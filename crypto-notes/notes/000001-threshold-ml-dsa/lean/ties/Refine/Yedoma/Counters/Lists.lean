import Refine.Yedoma.Statement.Adders
import Refine.Yedoma.Statement.Pool
/-! # Counters in the statements on `yedoma`

The passes over a pool and the adders of a column are recursions on a counter that starts at the length of a list. Because
each step shortens the rest of the list, the list ends first. -/
noncomputable section
namespace Refine.Yedoma.Counters
open Classical

theorem length_swapOut {α : Type} (l : List α) (i : ℕ) : (swapOut l i).length = l.length - 1 := by
  unfold swapOut
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.1 h]
  | some z => simp

/-- A pass from place `i` is the same at each count from the number of places left on. -/
theorem thin_same {α : Type} (gone : α → Prop) : ∀ (k k' i : ℕ) (l : List α), l.length ≤ i + k → l.length ≤ i + k' →
    thin gone k i l = thin gone k' i l := by
  have done (k i : ℕ) (l : List α) (h : l.length ≤ i) : thin gone k i l = (l, []) := by
    cases k with
    | zero => rfl
    | succ k => rw [thin, List.getElem?_eq_none h]; rfl
  intro k
  induction k with
  | zero => intro k' i l h _; rw [done _ i _ h, done _ i _ h]
  | succ k ih =>
    intro k' i l h h'
    cases k' with
    | zero => rw [done _ i _ h', done _ i _ h']
    | succ k' =>
      have := length_swapOut l i
      rw [thin, thin, ih k' i (swapOut l i) (by omega) (by omega), ih k' (i + 1) l (by omega) (by omega)]

theorem length_unhook (P : Pool) (s : Pool.State) : (P.unhook s).parts.length = P.parts.length := by
  cases s with
  | bound a =>
    simp only [Pool.unhook]
    cases P.attempt a <;> simp [Pool.closed, Pool.release]
  | _ => rfl

/-- The drop of parts from place `i` is the same at each count from the number of places left on. -/
theorem dropParts_same (short : Common.Bytes) : ∀ (k k' i : ℕ) (P : Pool), P.parts.length ≤ i + k → P.parts.length ≤ i + k' →
    Pool.dropParts short k i P = Pool.dropParts short k' i P := by
  have done (k i : ℕ) (P : Pool) (h : P.parts.length ≤ i) : Pool.dropParts short k i P = P := by
    cases k with
    | zero => rfl
    | succ k => rw [Pool.dropParts, List.getElem?_eq_none h]; rfl
  intro k
  induction k with
  | zero => intro k' i P h _; rw [done _ i _ h, done _ i _ h]
  | succ k ih =>
    intro k' i P h h'
    cases k' with
    | zero => rw [done _ i _ h', done _ i _ h']
    | succ k' =>
      have := length_swapOut P.parts i
      have step (s) := ih k' i (Pool.unhook { P with parts := swapOut P.parts i } s) (by rw [length_unhook]; dsimp only; omega)
        (by rw [length_unhook]; dsimp only; omega)
      simp only [Pool.dropParts, step, ih k' (i + 1) P (by omega) (by omega)]

variable {σ W S : Type} (G : Gates σ W S)
theorem bind_same {α β : Type} {x : Does σ α} {f g : α → Does σ β} (h : ∀ s a s', x s = some (a, s') → f a = g a) :
    x >>= f = x >>= g := by
  funext s
  show (x s).bind _ = (x s).bind _
  cases e : x s with
  | none => rfl
  | some y => exact congrFun (h s y.1 y.2 e) y.2
theorem of_bind {α β : Type} {x : Does σ α} {f : α → Does σ β} {s y} (h : (x >>= f) s = some y) :
    ∃ a t, x s = some (a, t) ∧ f a t = some y := by
  obtain ⟨⟨a, t⟩, e, h⟩ := Option.bind_eq_some_iff.1 (show (x s).bind (fun z => f z.1 z.2) = some y from h)
  exact ⟨a, t, e, h⟩
theorem length_first {l : List (Member W)} {s a s'} (h : G.first l s = some (a, s')) : a.2.length + 1 = l.length := by
  obtain ⟨i, t, -, h⟩ := of_bind h
  obtain ⟨x, u, e, h⟩ := of_bind h
  cases h
  have : i < l.length := by
    by_contra c
    simp [entry, List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
  simp only [List.length_eraseIdx, this, if_true]; omega
theorem length_next {l : List (Member W)} {c s a s'} (h : G.next l c s = some (a, s')) : a.2.length ≤ l.length := by
  unfold Gates.next at h
  split at h
  · cases h; exact le_rfl
  · have := length_first G h; omega

/-- The adders of a column are the same calls at each count from the number of members on. -/
theorem adders_same : ∀ (k k' : ℕ) (here : List (Member W)) (one : Bool) (up : List (Member W)),
    here.length ≤ k → here.length ≤ k' → G.adders k here one up = G.adders k' here one up := by
  intro k
  induction k with
  | zero => intro k' here one up h _; obtain rfl : here = [] := List.eq_nil_of_length_eq_zero (by omega); cases k' <;> rfl
  | succ k ih =>
    intro k' here one up h h'
    match here, k' with
    | [], _ => simp only [Gates.adders]
    | [_], _ => simp only [Gates.adders]
    | _ :: _ :: _, 0 => simp at h'
    | a :: b :: l, k' + 1 =>
      simp only [Gates.adders]
      refine bind_same fun _ x _ e₁ => bind_same fun _ y _ e₂ => bind_same fun _ z _ e₃ => ?_
      have := length_first G e₁; have := length_first G e₂; have := length_next G e₃
      refine bind_same fun _ _ _ _ => bind_same fun _ _ _ _ => bind_same fun _ _ _ _ => bind_same fun _ _ _ _ => ?_
      exact ih _ _ _ _ (by simp at *; omega) (by simp at *; omega)
end Refine.Yedoma.Counters
