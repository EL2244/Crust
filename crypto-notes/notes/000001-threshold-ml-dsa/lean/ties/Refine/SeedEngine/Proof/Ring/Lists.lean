import Refine.SeedEngine.Proof.Check.Values
import Refine.SeedEngine.Proof.Check.BatchSmall
/-! # Tables of products, and sums over lists -/
noncomputable section
namespace Refine.SeedEngine.Polys.Ring
open Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (inSlot)
open seed_engine.program (Line)
open Finset
variable {R : Type} [CommRing R]

/-- The table p gives the same diagonal and the same form as c. -/
def Forms (b : ℕ) (p c : ℕ → ℕ → R) : Prop := (∀ m < b, p m m = c m m) ∧
  ∀ a : ℕ → R, ∑ m ∈ range b, a m * ∑ n ∈ range b, a n * p m n = ∑ m ∈ range b, a m * ∑ n ∈ range b, a n * c m n
def tri (c : ℕ → ℕ → R) (m n : ℕ) : R := if m = n then c m m else if m < n then c m n + c n m else 0
theorem forms_tri (b : ℕ) (c : ℕ → ℕ → R) : Forms b (tri c) c := ⟨fun m _ => if_pos rfl, fun a => sum_pairs a c b⟩
theorem Forms.add {b} {p c p' c' : ℕ → ℕ → R} (h : Forms b p c) (h' : Forms b p' c') :
    Forms b (fun m n => p m n + p' m n) fun m n => c m n + c' m n :=
  ⟨fun m hm => by dsimp only; rw [h.1 m hm, h'.1 m hm], fun a => by simp only [mul_add, sum_add_distrib, h.2 a, h'.2 a]⟩
theorem Forms.congr {b} {p c p' : ℕ → ℕ → R} (h : Forms b p c) (e : ∀ m < b, ∀ n < b, p' m n = p m n) : Forms b p' c :=
  ⟨fun m hm => by rw [e m hm m hm, h.1 m hm], fun a => by
    rw [← h.2 a]
    exact sum_congr rfl fun m hm => congrArg _ (sum_congr rfl fun n hn => by rw [e m (mem_range.1 hm) n (mem_range.1 hn)])⟩
theorem forms_self (b : ℕ) (c : ℕ → ℕ → R) : Forms b c c := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem range_mul {α : Type} (c n : ℕ) (H : ℕ → α) :
    (List.range (c * n)).map H = (List.range n).flatMap fun g => (List.range c).map fun b => H (c * g + b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]; simp
theorem sum_range_le (G : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) : ((List.range k).map G).sum ≤ ((List.range n).map G).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.map_append, List.sum_append]; omega
theorem dot_flatMap {α : Type} (l : List α) (F G : α → List R) (h : ∀ a, (F a).length = (G a).length) :
    dot (l.flatMap F) (l.flatMap G) = (l.map fun a => dot (F a) (G a)).sum := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, dot_append (h a), ih, List.map_cons, List.sum_cons]
theorem dot_range (n : ℕ) (F G : ℕ → R) : dot ((List.range n).map F) ((List.range n).map G) = ∑ i ∈ range n, F i * G i := by
  rw [dot_getD _ _ (n := n) (by simp)]
  exact sum_congr rfl fun i hi => by rw [getD_range_map, getD_range_map, if_pos (mem_range.1 hi), if_pos (mem_range.1 hi)]
theorem sum_filter' {α : Type} (l : List α) (p : α → Bool) (G : α → R) :
    ((l.filter p).map G).sum = (l.map fun a => if p a then G a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem sum_swap {α : Type} (l : List α) (n : ℕ) (a : ℕ → R) (G : α → ℕ → R) :
    (l.map fun p => ∑ i ∈ range n, a i * G p i).sum = ∑ i ∈ range n, a i * (l.map fun p => G p i).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, mul_add, sum_add_distrib]
theorem inSlot_iff (s : ℕ) (l : Line × List R) : inSlot s l = true ↔ slotOf l.1 = s := by simp [inSlot, slotOf]

end Refine.SeedEngine.Polys.Ring
