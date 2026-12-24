import Refine.LargeEngine.Proof.Supply.Pairs
import Refine.LargeEngine.Statement.Supplies
/-! Turns and extended values against the words of specs/large-engine.md. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

theorem turns_best (a : ℕ → ℕ) : ∀ m, 1 ≤ m → let τ := ((List.range (m + 1)).drop 2).foldl (init := 1) fun t k => if a t * k < a k * t then k else t
    1 ≤ τ ∧ τ ≤ m ∧ ∀ k, 1 ≤ k → k ≤ m → a k * τ ≤ a τ * k ∧ (k < τ → a k * τ < a τ * k) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, fun k h h' => by obtain rfl : k = 1 := by omega
                                                    simp⟩
  | succ m hm ih =>
    rw [List.range_succ, List.drop_append_of_le_length (by simp; omega), List.foldl_append]
    generalize List.foldl _ 1 _ = τ at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rename_i c
      have less (k : ℕ) (h : 1 ≤ k) (h' : k ≤ m) : a k * (m + 1) < a (m + 1) * k := by
        refine Nat.lt_of_mul_lt_mul_right (a := τ) ?_
        calc a k * (m + 1) * τ = a k * τ * (m + 1) := by ring
          _ ≤ a τ * k * (m + 1) := Nat.mul_le_mul_right _ (h3 k h h').1
          _ = a τ * (m + 1) * k := by ring
          _ < a (m + 1) * τ * k := Nat.mul_lt_mul_of_pos_right c h
          _ = _ := by ring
      refine ⟨by omega, le_rfl, fun k h h' => ⟨?_, fun c => less k h (by omega)⟩⟩
      rcases Nat.lt_or_ge m k with c | c
      · obtain rfl : k = m + 1 := by omega
        rfl
      · exact (less k h c).le
    · refine ⟨h1, by omega, fun k h h' => ?_⟩
      rcases Nat.lt_or_ge m k with c | c
      · obtain rfl : k = m + 1 := by omega
        exact ⟨by omega, by omega⟩
      · exact h3 k h c
variable {ρ : Ring}
theorem point_rows (x : Grid) (a len k i : ℕ) : (x.rows (a * coords ρ) len).point ρ k i = x.point ρ (a + k) i := by
  simp only [Grid.point, rows_val, Nat.add_mul, Nat.add_assoc]
theorem point_addRows (x g : Grid) (e : g.planes = coords ρ) (p a k i : ℕ) : (x.addRows (p * coords ρ) a g).point ρ k i =
    x.point ρ k i + if k = p ∧ a ≤ i ∧ i < a + g.count then g.point ρ 0 (i - a) else 0 := by
  simp only [Grid.point, Grid.addRows, elem_add, e, Nat.zero_mul, Nat.zero_add]
  congr 1
  split
  · rename_i h
    exact elem_congr fun c hc => by rw [h.1, if_pos ⟨by omega, by omega, h.2⟩, Nat.add_sub_cancel_left]
  · rename_i h
    refine (elem_congr fun c hc => ?_).trans elem_zero
    rw [if_neg fun c' => h ⟨?_, c'.2.2⟩]
    have := ((block_iff (a := k * coords ρ + c) (j := p) (c := k * coords ρ + c - p * coords ρ) (w := coords ρ) (by omega)).1 (by omega)).1
    rwa [((block_iff hc).1 rfl).1] at this
/-- One span. -/
def mend (ρ : Ring) (y : List (Pt ρ)) (nodes : ℕ) (gap x : Grid) (s : ℕ × ℕ × ℕ) : Grid := if s.2.2 < nodes then
  x.addRows (s.2.2 * coords ρ) s.1 ((expand ρ [Ring.inverse (y.getD s.2.2 0)] 1).times (gap.part s.1 s.2.1)) else x
theorem point_mend (ne : ρ ≠ .Huge) (y : List (Pt ρ)) (nodes : ℕ) (gap x : Grid) (s : ℕ × ℕ × ℕ) (k i : ℕ) : (mend ρ y nodes gap x s).point ρ k i =
    x.point ρ k i + if s.2.2 < nodes ∧ k = s.2.2 ∧ s.1 ≤ i ∧ i < s.1 + s.2.1 then Ring.inverse (y.getD s.2.2 0) * gap.point ρ 0 i else 0 := by
  unfold mend
  split
  · rename_i h
    rw [point_addRows _ _ (by simp), (laned_holds ρ ne).2.2]
    simp only [h, true_and, times_count, part_count, sum_range_one, Nat.zero_mul, Nat.add_zero, List.getD_cons_zero]
    congr 1
    split
    · rename_i c
      simp only [Grid.point, part_val, Nat.add_sub_cancel' c.2.1]
    · rfl
  · simp [*]
theorem point_past (ne : ρ ≠ .Huge) (y : List (Pt ρ)) (nodes : ℕ) (gap : Grid) (k i : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (x : Grid), (∀ s ∈ l, i < s.1) →
    (l.foldl (mend ρ y nodes gap) x).point ρ k i = x.point ρ k i
  | [], _, _ => rfl
  | s :: l, x, h => by
    have := h s (by simp)
    rw [List.foldl_cons, point_past ne y nodes gap k i l _ fun t ht => h t (by simp [ht]), point_mend ne, if_neg (by omega), add_zero]
theorem point_span (ne : ρ ≠ .Huge) (y : List (Pt ρ)) (nodes : ℕ) (gap : Grid) (k i : ℕ) {s : ℕ × ℕ × ℕ} (h1 : s.2.2 < nodes) (h2 : s.1 ≤ i)
    (h3 : i < s.1 + s.2.1) : ∀ (l : List (ℕ × ℕ × ℕ)) (x : Grid), l.Pairwise (fun a b => a.1 + a.2.1 ≤ b.1) → s ∈ l →
    (l.foldl (mend ρ y nodes gap) x).point ρ k i = x.point ρ k i + if k = s.2.2 then Ring.inverse (y.getD s.2.2 0) * gap.point ρ 0 i else 0
  | t :: l, x, h, hs => by
    obtain ⟨h, h'⟩ := List.pairwise_cons.1 h
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [point_past ne _ _ _ _ _ _ _ fun u hu => h3.trans_le (h u hu), point_mend ne]
      simp only [h1, h2, h3, true_and, and_true]
    · have := h s hs
      rw [point_span ne y nodes gap k i h1 h2 h3 l _ h' hs, point_mend ne, if_neg (by omega), add_zero]
theorem meant_holds : Meant := by
  refine ⟨fun n idle hn => turns_best (fun k => idle * k / n) (min n 16) (by omega), fun ρ x y nodes spans ne h => ?_⟩
  have act := (laned_holds ρ ne).2.2
  have first (r i : ℕ) : (extend ρ x y nodes spans).1.point ρ r i =
      ∑ k ∈ range nodes, y.getD (r * nodes + k) 0 * (extend ρ x y nodes spans).2.point ρ k i :=
    (act ..).trans (sum_congr rfl fun k _ => by simp only [Grid.point, rows_val, Nat.zero_add]; rfl)
  refine ⟨first, fun s hs h1 u i h2 h3 => ?_⟩
  have at' (k : ℕ) := point_span ne y nodes
    ((x.rows (nodes * coords ρ) (coords ρ)).addScaled ((expand ρ (y.take nodes) nodes).times (x.rows 0 (nodes * coords ρ))) (-1)) k i h1 h2 h3 spans x h hs
  refine ⟨?_, fun k hk => (at' k).trans (by rw [if_neg hk, add_zero])⟩
  rw [first, sum_congr rfl fun k _ => congrArg _ (show (extend ρ x y nodes spans).2.point ρ k i = _ from at' k)]
  simp only [Nat.zero_mul, Nat.zero_add, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range, h1, if_true]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ u, one_mul]
  have : ((x.rows (nodes * coords ρ) (coords ρ)).addScaled ((expand ρ (y.take nodes) nodes).times (x.rows 0 (nodes * coords ρ))) (-1)).point ρ 0 i =
      x.point ρ nodes i - ∑ k ∈ range nodes, y.getD k 0 * x.point ρ k i := by
    have := act (y.take nodes) nodes (x.rows 0 (nodes * coords ρ)) 0 i
    simp only [Grid.point, addScaled_val, elem_add, elem_scale, rows_val, Nat.zero_mul, Nat.zero_add] at this ⊢
    rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
    congr 1
    exact sum_congr rfl fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.1 hk), ← List.getD_eq_getElem?_getD]
  rw [this]; ring

end Refine.LargeEngine.Proof.Supply
