import SelfTarget.ShuffleDef
/-! Sizes from a table of thresholds. -/
namespace Threshold.Target
open Skel Skel.Dist Classical
open E2E (unifT)
open MM (FinT univ card)
variable {d d' : Dist Nat} {τ : Nat → Nat} {lo n P : Nat} {δ : Rat}

namespace Tb
theorem mono (h : ∀ i, τ i ≤ τ (i + 1)) {i j : Nat} (l : i ≤ j) : τ i ≤ τ j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h _)
theorem count_lt (n k : Nat) : (List.range n).countP (fun x => decide (x < k)) = min n k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.countP_append, ih]; by_cases h : n < k <;> simp [h] <;> omega
theorem place (h : ∀ i, τ i ≤ τ (i + 1)) {k u : Nat} (hk : k < n) (a : τ k ≤ u) (b : u < τ (k + 1)) :
    (List.range n).countP (fun i => decide (τ (i + 1) ≤ u)) = k := by
  rw [List.countP_congr (q := fun x => decide (x < k)) fun i _ => ?_, count_lt, Nat.min_eq_right (Nat.le_of_lt hk)]
  simp only [decide_eq_true_eq]
  refine ⟨fun z => Nat.lt_of_not_le fun y => ?_, fun z => Nat.le_trans (mono h z) a⟩
  have := mono h (Nat.succ_le_succ y)
  simp only [Nat.succ_eq_add_one] at this
  omega
theorem blocks (h : Steps d τ lo n P) (g : Nat → Rat) {k : Nat} (hk : k ≤ n) :
    lsum (List.range (τ k)) (fun u => g (lo + (List.range n).countP fun i => decide (τ (i + 1) ≤ u))) =
      lsum (List.range k) fun i => ((τ (i + 1) - τ i : Nat) : Rat) * g (lo + i) := by
  induction k with
  | zero => rw [h.zero]; rfl
  | succ k ih =>
    have m := h.mono k
    rw [List.range_succ (n := k), lsum_append, ← ih (Nat.le_of_succ_le hk),
      show List.range (τ (k + 1)) = List.range (τ k + (τ (k + 1) - τ k)) by rw [Nat.add_sub_cancel' m],
      List.range_add, lsum_append, lsum_map, lsum_congr (u := List.range (τ (k + 1) - τ k)) (g := fun _ => g (lo + k)) fun u hu => by
        have := List.mem_range.1 hu
        rw [place h.mono hk (Nat.le_add_right ..) (by omega)], lsum_const, List.length_range]
    simp [lsum]
theorem split (d : Dist Nat) (lo n : Nat) {g : Nat → Rat} (hg : Test g) :
    d.E g ≤ lsum (List.range n) (fun i => d.Pr (· == lo + i) * g (lo + i)) + d.Pr fun x => decide (x < lo ∨ lo + n ≤ x) := by
  have e : lsum (List.range n) (fun i => d.Pr (· == lo + i) * g (lo + i)) =
      d.E fun x => lsum (List.range n) fun i => ind (x == lo + i) * g (lo + i) := by
    rw [E_lsum]
    exact lsum_congr fun i _ => (E_mul_right ..).symm
  unfold Pr at e ⊢
  rw [e, ← E_add]
  refine E_mono _ fun x => ?_
  dsimp only
  have z : ∀ i ∈ List.range n, 0 ≤ ind (x == lo + i) * g (lo + i) := fun i _ => Rat.mul_nonneg (ind_nonneg _) (hg _).1
  by_cases c : x < lo ∨ lo + n ≤ x
  · have := lsum_nonneg z
    have := (hg x).2
    rw [decide_eq_true c, ind_true]
    grind
  · have a := le_lsum_of_mem z (y := x - lo) (List.mem_range.2 (by omega))
    rw [show lo + (x - lo) = x by omega, beq_self_eq_true, ind_true, Rat.one_mul] at a
    rw [decide_eq_false c, ind_false, Rat.add_zero]
    exact a
theorem one {M p a b g : Rat} (M0 : 0 < M) (h : M * p + a ≤ b + 2) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    p * g ≤ M⁻¹ * ((b - a) * g) + M⁻¹ * 2 := by
  have i := inv_nonneg' (Rat.le_of_lt M0)
  have e := Rat.inv_mul_cancel M (Rat.ne_of_gt M0)
  have x := Rat.mul_le_mul_of_nonneg_right h g0
  have y := Rat.mul_le_mul_of_nonneg_left (show M * p * g ≤ (b - a) * g + 2 by grind) i
  have w : M⁻¹ * (M * p * g) = p * g := by rw [← Rat.mul_assoc, ← Rat.mul_assoc, e, Rat.one_mul]
  rw [w, Rat.mul_add] at y
  exact y
theorem last {x s o t u M n : Rat} (h1 : x ≤ s + o) (h2 : s ≤ M⁻¹ * t + n * (M⁻¹ * 2)) (h3 : t ≤ u) (i : 0 ≤ M⁻¹) :
    x ≤ M⁻¹ * u + (o + 2 * n / M) := by
  have := Rat.mul_le_mul_of_nonneg_left h3 i
  rw [Rat.div_def]
  grind
theorem add_const {α : Type} (d : Dist α) {f g : α → Rat} {e : Rat} (he : 0 ≤ e) (h : ∀ x, f x ≤ g x + e) : d.E f ≤ d.E g + e := by
  have a := E_mono d h
  have b := E_le_const d (f := fun _ => e) he fun _ _ => Rat.le_refl
  rw [E_add] at a
  exact Rat.le_trans a (Rat.add_le_add_left.2 b)
theorem prod_close {J : Type} [DecidableEq J] (h0 : 0 ≤ δ) (h : Close δ d d') (l : List J) :
    Close (l.length * δ) (prodF (fun _ => d) (fun _ => 0) l) (prodF (fun _ => d') (fun _ => 0) l) := by
  induction l with
  | nil => exact fun g _ => by simp [prodF]
  | cons j l ih =>
    intro g hg
    simp only [prodF, E_bind, E_map]
    have a := add_const d (Rat.mul_nonneg Rat.natCast_nonneg h0) fun x => ih (fun e => g (setAt e j x)) fun _ => hg _
    have b := h (fun x => (prodF (fun _ => d') (fun _ => 0) l).E fun e => g (setAt e j x)) fun x =>
      ⟨E_test_nonneg _ fun _ => hg _, E_test_le_one _ fun _ => hg _⟩
    rw [List.length_cons, Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind
end Tb

theorem table_close (h : Steps d τ lo n P) :
    Close (d.Pr (fun x => decide (x < lo ∨ lo + n ≤ x)) + 2 * n / 2 ^ P) d (fromTable τ lo n P) := fun g hg => by
  have M0 : (0 : Rat) < 2 ^ P := Rat.pow_pos (by decide)
  have c : ((2 ^ P : Nat) : Rat) = 2 ^ P := by rw [Rat.natCast_pow]; rfl
  rw [fromTable, E_map, E_unif, List.length_range, c]
  refine Tb.last (Tb.split d lo n hg) (t := lsum (List.range n) fun i => ((τ (i + 1) - τ i : Nat) : Rat) * g (lo + i)) ?_ ?_
    (inv_nonneg' (Rat.le_of_lt M0))
  · have e := lsum_const (List.range n) (((2 : Rat) ^ P)⁻¹ * 2)
    rw [List.length_range] at e
    rw [← e, ← lsum_mul_left, ← lsum_add]
    refine lsum_le fun i hi => ?_
    have s : ((τ (i + 1) - τ i : Nat) : Rat) = τ (i + 1) - τ i := by
      have := congrArg (Nat.cast : Nat → Rat) (Nat.sub_add_cancel (h.mono i))
      rw [Rat.natCast_add] at this
      grind
    rw [s]
    exact Tb.one M0 (h.step i (List.mem_range.1 hi)) (hg _).1 (hg _).2
  · rw [← Tb.blocks h g (Nat.le_refl n), show List.range (2 ^ P) = List.range (τ n + (2 ^ P - τ n)) by rw [Nat.add_sub_cancel' h.top],
      List.range_add, lsum_append]
    have := lsum_nonneg (u := (List.range (2 ^ P - τ n)).map (τ n + ·))
      (f := fun u => g (lo + (List.range n).countP fun i => decide (τ (i + 1) ≤ u))) fun _ _ => (hg _).1
    grind
theorem drawn_close {T C : Type} [FinT T] [FinT C] [Nonempty C] {r : Nat} [NeZero r] (h0 : 0 ≤ δ) (h : Close δ d d') (R w : Nat) :
    Close (card C * δ) (drawn (T := T) (C := C) (r := r) R w d) (drawn R w d') := fun g hg => by
  rw [drawn, drawn, E_bind, E_bind]
  refine Tb.add_const _ (Rat.mul_nonneg Rat.natCast_nonneg h0) fun l => ?_
  rw [E_map, E_map]
  exact Tb.prod_close h0 h (univ C) _ fun _ => hg _
end Threshold.Target
