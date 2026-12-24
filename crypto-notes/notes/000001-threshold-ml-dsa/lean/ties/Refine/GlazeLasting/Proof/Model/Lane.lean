import Refine.GlazeLasting.Statement.ModelLane
noncomputable section
namespace Refine.GlazeLasting.Model
open Classical Finset
open Glaze (F)
open Check (Claim)
open _root_.Glaze.Lasting (Sq Draw)

variable (L : Layout)
theorem number_lt (s : Sq L.sources L.masks) : L.number s < L.squares := by
  rcases s with i | m
  · have := i.isLt; simp only [Layout.number, Layout.squares]; omega
  · have := m.isLt; simp only [Layout.number, Layout.squares]; omega
theorem all_length : L.all.length = L.squares := by simp [Layout.all, Layout.squares]
theorem all_get {α : Type} [Inhabited α] (f : Sq L.sources L.masks → α) (s) (r : List α) : (L.all.map f ++ r)[L.number s]! = f s := by
  rcases s with i | m
  · have := i.isLt
    simp [Layout.all, Layout.number, List.getElem!_eq_getElem?_getD, List.getElem?_append, this]
  · have := m.isLt
    simp [Layout.all, Layout.number, List.getElem!_eq_getElem?_getD, List.getElem?_append, this]
theorem all_get' {α : Type} [Inhabited α] (f : Sq L.sources L.masks → α) (s) : (L.all.map f)[L.number s]! = f s := by
  simpa using all_get L f s []
theorem sum_all (g : ℕ → F) : ∑ i ∈ range L.squares, g i = ∑ s : Sq L.sources L.masks, g (L.number s) := by
  rw [Fintype.sum_sum_type, Layout.squares, sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => g (L.sources + i))]
  rfl
theorem sum_range_map (n : ℕ) (g : ℕ → F) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]
theorem flat_get {α : Type} [Inhabited α] (n m : ℕ) (f : ℕ → ℕ → α) (r : List α) {l s : ℕ} (hl : l < n) (hs : s < m) :
    (((List.range n).flatMap fun l => (List.range m).map (f l)) ++ r)[l * m + s]! = f l s := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.append_assoc]
    by_cases h : l < n
    · exact ih _ h
    · obtain rfl : l = n := by omega
      have len : ((List.range l).flatMap fun l => (List.range m).map (f l)).length = l * m := by simp [List.length_flatMap]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append, len, hs]

theorem equation : Equation := by
  intro L κ w q t y ρ df lambda link l x hl hy a sp d
  have len : ∀ f : ℕ → ℕ → Claim, ((List.range 5).flatMap fun l => (List.range L.squares).map (f l)).length = 5 * L.squares := by
    intro f; simp [List.length_flatMap]; omega
  refine ⟨fun s => ?_, ?_⟩
  · rw [Lanes.claims, List.append_assoc, flat_get 5 L.squares _ _ hl (number_lt L s)]
    simp only [gap, hy, Lane.of, all_get', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a, sp, d]; ring
  · have e : (y.claims L ρ df lambda link)[5 * L.squares + 4 + l]! = y.equation L ρ df l := by
      rw [Lanes.claims, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [len])]
      simp [len, hl]
    rw [e]
    simp only [gap, Lanes.equation, List.map_append, List.map_map, List.sum_append, Function.comp_def, sum_range_map, sum_range_succ, hy, Lane.of,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_all, all_get, all_get']
    have last : (L.all.map (fun s => -∑ o, κ.ψ 7 w (.inr o) * κ.lin o s) ++ [-∑ o, κ.ψ 7 w (.inr o) * κ.plain o 0])[L.squares]! =
        -∑ o, κ.ψ 7 w (.inr o) * κ.plain o 0 := by
      simp [all_length]
    rw [last]
    have one : ∑ s, (-∑ o, κ.ψ 7 w (.inr o) * κ.lin o s) * a s = -∑ o, κ.ψ 7 w (.inr o) * ∑ s, κ.lin o s * a s := by
      simp only [neg_mul, sum_neg_distrib, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
    have two : ∑ s, -(2 * L.weight (κ.place 7 w s) * d s) * sp (κ.place 7 w s) = -(2 * ∑ s, κ.w 7 w s * d s * sp (κ.place 7 w s)) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun s _ => by simp only [Layout.weight, Glaze.Lasting.Coin.w]; ring
    simp only [a, sp, d] at one two
    rw [one, two]
    simp only [Glaze.Lasting.Coin.Lf, Glaze.Lasting.Coin.rest, Layout.weight, Glaze.Lasting.Coin.w, Layout.plain, a, sp, d,
      Pi.zero_apply, mul_zero, sum_const_zero, zero_add, mul_add, sum_add_distrib, Fin.sum_univ_one, neg_mul, sum_mul, mul_assoc]
    ring

end Refine.GlazeLasting.Model
