import Ml87.Glaze.Moulin.Proof.Engine.SoundLane
-- A copy of `Moulin.Proof.Engine.SoundLaneSum`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {D : Scene G} {V : Field G → O} {w : Part G → O}

def evAt (v : Var) : Form × Fq →ₗ[Fq] Fq where
  toFun y := y.1.1 v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def gapOn (σ : Var → Fq) : Form × Fq →ₗ[Fq] Fq where
  toFun y := y.2 - (y.1.on σ + y.1.2)
  map_add' y y' := by
    show y.2 + y'.2 - (∑ v, (y.1.1 v + y'.1.1 v) * σ v + (y.1.2 + y'.1.2)) =
      y.2 - (∑ v, y.1.1 v * σ v + y.1.2) + (y'.2 - (∑ v, y'.1.1 v * σ v + y'.1.2))
    simp only [add_mul, sum_add_distrib]; ring
  map_smul' c y := by
    show c * y.2 - (∑ v, c * y.1.1 v * σ v + c * y.1.2) = c * (y.2 - (∑ v, y.1.1 v * σ v + y.1.2))
    simp only [mul_assoc, ← mul_sum]; ring
theorem gapOn_one (σ : Var → Fq) (v : Var) (a : Fq) : gapOn σ (one v, a) = a - σ v := by
  show a - ((one v).on σ + (one v).2) = a - σ v
  simp [Form.on, one, Pi.single_apply]
theorem map_lanes {M : Type} [AddCommGroup M] [Module Fq M] (φ : Form × Fq →ₗ[Fq] M) (cells : Fin 192 → Cell → Fq)
    (seen : List (Form × Fq)) (l : Fin 3) : φ (lanes D cells seen l) =
      ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, D.c2.2 l (.inl x) • φ (one (.inr x), cells x.1 x.2) +
        ∑ i : Fin 2097152, D.c2.2 l (.inr i) • φ (seen.getD i 0) := by
  unfold lanes
  rw [map_add, map_sum, map_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun x _ => map_smul φ _ _) (sum_congr rfl fun x _ => map_smul φ _ _)
theorem sum_lapse (cells : Fin 192 → Cell → Fq) (seen : List (Form × Fq)) (l : Fin 3) :
    ∑ y, D.c2.2 l y * lapse D V w cells seen y = gapOn (truth D V w) (lanes D cells seen l) := by
  rw [map_lanes, Fintype.sum_sum_type, sum_filter]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => ?_) rfl
  by_cases h : D.L.Shown D.t x.1 x.2
  · simp only [lapse, if_pos h, gapOn_one, smul_eq_mul]
  · simp only [lapse, if_neg h, mul_zero]

theorem sum_filter_zero {ι : Type} {s : Finset ι} {p : ι → Prop} {_ : DecidablePred p} {f : ι → Fq}
    (h : ∀ x, p x → f x = 0) : ∑ x ∈ s.filter p, f x = 0 := sum_eq_zero fun x hx => h x (mem_filter.1 hx).2
theorem lane_zero (lay : D.L.Fits D.t) {cells : Fin 192 → Cell → Fq} {seen : List (Form × Fq)} (hl : D.lane = lanes D cells seen)
    (hs : ∀ y ∈ seen, Inside D y.1) (l : Fin 3) {v : Var}
    (hv : ¬ v.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length)) : (D.lane l).1.1 v = 0 := by
  have e := map_lanes (D := D) (evAt v) cells seen l
  rw [← hl] at e
  have both {a b : Fq} (ha : a = 0) (hb : b = 0) : a + b = 0 := by rw [ha, hb, add_zero]
  refine e.trans (both (sum_filter_zero fun x hx => ?_) (sum_eq_zero fun i _ => ?_))
  · have := lay.shown _ _ hx
    show _ * Pi.single (M := fun _ => Fq) (Sum.inr x : Var) 1 v = 0
    rw [Pi.single_apply, if_neg, mul_zero]
    rintro rfl; exact hv this
  · rw [List.getD_eq_getElem?_getD]
    cases h : seen[i.val]? with
    | none => exact (congrArg _ (map_zero (evAt v))).trans (smul_zero _)
    | some y =>
      show _ * y.1.1 v = 0
      by_contra h'
      exact hv (hs y (List.mem_of_getElem? h) v (right_ne_zero_of_mul h'))

set_option maxRecDepth 20000 in
theorem values_inl (σ : Var → Fq) (v : Slot G → O) (x : Spot) :
    D.values σ v (.inl x) = σ (.inl x) + cell (v (.ph x.1)) x.2 := rfl
set_option maxRecDepth 20000 in
theorem values_inr (σ : Var → Fq) (v : Slot G → O) (y : Fin 192 × Cell) : D.values σ v (.inr y) =
    D.values σ v (.inl ((D.pair y.1).1, y.2)) * D.values σ v (.inl ((D.pair y.1).2, y.2)) := rfl
theorem truth_inl (x : Spot) : truth D V w (.inl x) = cell (phases D V w x.1) x.2 := by
  rw [truth, values_inl, Pi.zero_apply, zero_add, phases]
theorem truth_inr (y : Fin 192 × Cell) :
    truth D V w (.inr y) = truth D V w (.inl ((D.pair y.1).1, y.2)) * truth D V w (.inl ((D.pair y.1).2, y.2)) :=
  values_inr _ _ y
theorem on_split (f : Form) (σ : Var → Fq) : f.on σ = ∑ k, ∑ c, f.1 (.inl (k, c)) * σ (.inl (k, c)) +
    ∑ p, ∑ c, f.1 (.inr (p, c)) * σ (.inr (p, c)) := by
  rw [Form.on, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Fintype.sum_prod_type _) (Fintype.sum_prod_type _)
theorem size_weight (l : ℕ) (v : Cell → Var) : size (weight D l v) ≤ 8407562695312 := by
  have : _ < 16476570255361 := size_uncell (fun c => 16384 * (nth D.lane l).1.1 (v c)); unfold weight; omega
theorem digits_sum (l : ℕ) (J : Fin 192 → O) (ph : Fin 176 → O) :
    ∑ d ∈ range 8, 45 ^ d * co (D.weigh l d J ph) 0 = ∑ p ∈ D.pairs, const ((weight D l fun c => .inr (p, c)) * J p) +
      ∑ k ∈ D.cts, const ((weight D l fun c => .inl (k, c)) * ph k) := by
  simp only [co_weigh, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.ofNat_pos, if_true,
    pow_zero, one_mul, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [← const_smul, ← const_sum, ← smul_mul_assoc, ← sum_mul]
  rw [sum_onCo_digit55 (size_weight l _)]
theorem const_weight (l : Fin 3) (v : Cell → Var) (x : O) :
    (const (weight D l v * x) : Fq) = ∑ c, (D.lane l).1.1 (v c) * cell x c := by
  simp only [weight, nth_fin]; exact const_uncell _ x
theorem on_truth (lay : D.L.Fits D.t) {cells : Fin 192 → Cell → Fq} {seen : List (Form × Fq)}
    (hl : D.lane = lanes D cells seen) (hs : ∀ y ∈ seen, Inside D y.1) (l : Fin 3) :
    (D.lane l).1.on (truth D V w) = ((∑ d ∈ range 8, 45 ^ d *
      co (D.weigh l d (fun p => D.dot p (phases D V w) (phases D V w)) (phases D V w)) 0 : ℤ) : Fq) := by
  rw [digits_sum, Int.cast_add, Int.cast_sum, Int.cast_sum, add_comm, on_split]
  refine congrArg₂ (· + ·) ((sum_subset (subset_univ _) fun k _ hk => sum_eq_zero fun c _ => ?_).symm.trans
    (sum_congr rfl fun k _ => ?_)) ((sum_subset (subset_univ _) fun p _ hp => sum_eq_zero fun c _ => ?_).symm.trans
    (sum_congr rfl fun p _ => ?_))
  · rw [lane_zero lay hl hs l (v := .inl (k, c)) fun h => hk (mem_filter.2 ⟨mem_univ _, h⟩), zero_mul]
  · rw [const_weight]
    exact sum_congr rfl fun c _ => by rw [truth_inl]
  · rw [lane_zero lay hl hs l (v := .inr (p, c)) fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩), zero_mul]
  · rw [const_weight]
    exact sum_congr rfl fun c _ => by rw [truth_inr, truth_inl, truth_inl, Scene.dot]; exact congrArg _ (cell_mul _ _ c).symm

theorem lanesHold : Lanes := by
  intro G D j V w γ z lk cells seen hfit hF hC hS hlk hl hs h20 l
  rw [sum_lapse, ← hl]
  have e := (h20 l).2
  have e' : ∀ d ∈ range 8, (45 : ℤ) ^ d * co (cen Q (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) +
      D.weigh l d D.J0 D.ct)) 0 = 45 ^ d * co (D.weigh l d (fun p => D.dot p (phases D V w) (phases D V w))
        (phases D V w)) 0 + 45 ^ d * co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0 := fun d hd => by
    rw [claim_eq hfit hF hC hS hlk h20 l (mem_range.1 hd), mul_add]
  rw [sum_congr rfl e', sum_add_distrib, Int.cast_add] at e
  show (D.lane l).2 - ((D.lane l).1.on (truth D V w) + (D.lane l).1.2) = laneMask D V w l
  rw [on_truth hfit.lay hl hs l, laneMask]
  linear_combination (-1 : Fq) * e
end Moulin.Engine.Sound
