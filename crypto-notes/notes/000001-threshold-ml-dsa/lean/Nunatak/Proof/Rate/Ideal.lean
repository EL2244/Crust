import Nunatak.Proof.Rate.Defs
import Nunatak.Band.Proof.Rate.Tail
import Common.Regularity.Proof.CellsRound
/-! # The chance of a fit when `w` is uniform

With `w` uniform and apart from `y`, the windows of `y` hold with chance `(1047125/2^20)^1280` whatever `w` is. The windows of `w` at
the high bits `a` lie in the cells of `a`, so the chance over `w` is a sum over `a`. For a good `a` the coefficients are
independent, and a product bound leaves at least `0.9098 (523301/q)^1536` after the tail of more than 55 hints. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Finset Common Common.Regularity
open Nunatak.Band.RateProof (expect_pi_prod expect_coord pow_tail hint_tail)
open scoped BigOperators

section Product
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]

/-- The weight of a draw: `s` to the count of coordinates in their sets `Z` if every coordinate lies in its window `W`, and
else `0`. -/
def wt (W Z : ι → Finset α) (s : ℝ) (x : ι → α) : ℝ :=
  ∏ j, (if x j ∈ W j then (if x j ∈ Z j then s else 1) else 0)

omit [DecidableEq ι] [Fintype α] [Nonempty α] in
theorem wt_of_mem {W Z : ι → Finset α} (s : ℝ) {x : ι → α} (h : ∀ j, x j ∈ W j) :
    wt W Z s x = s ^ #{j | x j ∈ Z j} := by
  unfold wt
  rw [Finset.prod_congr rfl (fun j _ => if_pos (h j)), Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]

omit [DecidableEq ι] [Fintype α] [Nonempty α] in
theorem wt_of_not {W Z : ι → Finset α} (s : ℝ) {x : ι → α} (h : ¬ ∀ j, x j ∈ W j) : wt W Z s x = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

theorem expect_wt (W Z : ι → Finset α) (s : ℝ) :
    𝔼 x, wt W Z s x = ∏ j, ((#(W j) + (s - 1) * #(W j ∩ Z j)) / Fintype.card α) := by
  refine (expect_pi_prod (fun j a => if a ∈ W j then (if a ∈ Z j then s else 1) else 0)).trans ?_
  simp only [expect_coord]

theorem expect_wt_one {W : ι → Finset α} (Z : ι → Finset α) {P : ℕ} (hW : ∀ j, #(W j) = P) :
    𝔼 x, wt W Z 1 x = ((P : ℝ) / Fintype.card α) ^ Fintype.card ι := by
  rw [expect_wt]
  simp only [sub_self, zero_mul, add_zero, hW, Finset.prod_const, Finset.card_univ]

/-- **The product bound**, with a window of one size `P` for each coordinate. -/
theorem expect_wt_le {W Z : ι → Finset α} {P : ℕ} (hP : 0 < P) (hW : ∀ j, #(W j) = P) {m : ι → ℕ}
    (hZ : ∀ j, #(Z j) ≤ m j) {s : ℝ} (hs : 1 ≤ s) :
    𝔼 x, wt W Z s x ≤ ((P : ℝ) / Fintype.card α) ^ Fintype.card ι * Real.exp ((s - 1) * (∑ j, (m j : ℝ)) / P) := by
  rw [expect_wt]
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have s0 : 0 ≤ s - 1 := by linarith
  have f : ∀ j, ((#(W j) : ℝ) + (s - 1) * #(W j ∩ Z j)) / Fintype.card α ≤
      (P : ℝ) / Fintype.card α * Real.exp ((s - 1) * m j / P) := by
    intro j
    have hm : (#(W j ∩ Z j) : ℝ) ≤ m j := by exact_mod_cast (card_le_card inter_subset_right).trans (hZ j)
    have h1 := Real.add_one_le_exp ((s - 1) * m j / P)
    have e : ((P : ℝ) + (s - 1) * m j) / Fintype.card α =
        (P : ℝ) / Fintype.card α * ((s - 1) * m j / P + 1) := by
      field_simp
      ring
    rw [hW]
    calc ((P : ℝ) + (s - 1) * #(W j ∩ Z j)) / Fintype.card α ≤ ((P : ℝ) + (s - 1) * m j) / Fintype.card α := by gcongr
      _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∏ j, ((#(W j) : ℝ) + (s - 1) * #(W j ∩ Z j)) / Fintype.card α ≤
        ∏ j, ((P : ℝ) / Fintype.card α * Real.exp ((s - 1) * m j / P)) :=
        Finset.prod_le_prod₀ (fun j _ => div_nonneg (add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg s0 (Nat.cast_nonneg _))) hN.le) (fun j _ => f j)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, Finset.mul_sum,
          Finset.sum_div]

omit [DecidableEq ι] [Fintype α] [Nonempty α] in
/-- The two weights bound the event from below, point by point. -/
theorem wt_lower (W Z : ι → Finset α) (x : ι → α) {r : ℝ} (r0 : 0 ≤ r)
    (r1 : (∀ j, x j ∈ W j) → #{j | x j ∈ Z j} ≤ 55 → 1 ≤ r) :
    wt W Z 1 x - (3 / 4) ^ 56 * wt W Z (4 / 3) x ≤ r := by
  by_cases h : ∀ j, x j ∈ W j
  · rw [wt_of_mem _ h, wt_of_mem _ h, one_pow]
    have p : (0 : ℝ) ≤ (3 / 4) ^ 56 * (4 / 3) ^ #{j | x j ∈ Z j} := by positivity
    by_cases hh : #{j | x j ∈ Z j} ≤ 55
    · linarith [r1 h hh]
    · have t := pow_tail (c := 3 / 4) (d := 4 / 3) (by norm_num) (by norm_num) (not_le.1 hh)
      linarith
  · rw [wt_of_not _ h, wt_of_not _ h, mul_zero, sub_zero]
    exact r0

omit [Nonempty α] in
/-- **A sum over cells.** Let the windows at `a` force the cells to be `a`. Then a test that holds on the windows at the
draw's own cells, with at most 55 coordinates in their sets, has at least the sum of the two-weight bounds as its mean. -/
theorem sum_cells_le {κ : Type} [Fintype κ] (cells : (ι → α) → κ) (good : κ → Prop) (W Z : κ → ι → Finset α)
    (hcell : ∀ a x, (∀ j, x j ∈ W a j) → cells x = a) (F : (ι → α) → ℝ) (F0 : ∀ x, 0 ≤ F x)
    (F1 : ∀ x, good (cells x) → (∀ j, x j ∈ W (cells x) j) → #{j | x j ∈ Z (cells x) j} ≤ 55 → 1 ≤ F x)
    {C : ℝ} (hC : ∀ a, good a → C ≤ (𝔼 x, wt (W a) (Z a) 1 x) - (3 / 4) ^ 56 * 𝔼 x, wt (W a) (Z a) (4 / 3) x) :
    Fintype.card κ * (𝔼 a, if good a then (1 : ℝ) else 0) * C ≤ 𝔼 x, F x := by
  have pt (x : ι → α) : ∑ a, (if good a then wt (W a) (Z a) 1 x - (3 / 4) ^ 56 * wt (W a) (Z a) (4 / 3) x else 0) ≤ F x := by
    rw [Finset.sum_eq_single (cells x) (fun a _ ha => ?_) (fun h => absurd (mem_univ _) h)]
    · split_ifs with hg
      · exact wt_lower _ _ x (F0 x) (F1 x hg)
      · exact F0 x
    · have hn : ¬ ∀ j, x j ∈ W a j := fun h => ha (hcell a x h).symm
      rw [wt_of_not _ hn, wt_of_not _ hn, mul_zero, sub_zero, ite_self]
  refine le_trans ?_ (Finset.expect_le_expect fun x _ => pt x)
  rw [Finset.expect_sum_comm, Fintype.card_mul_expect, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with hg
  · rw [one_mul, Finset.expect_sub_distrib, ← Finset.mul_expect]
    exact hC a hg
  · rw [zero_mul, Finset.expect_const_zero]

omit [Nonempty α] [Fintype α] [DecidableEq α] in
/-- The share of a product of subsets of one size in a power of a set. -/
theorem expect_windows (S : Finset α) (T : ι → Finset α) (hT : ∀ i, T i ⊆ S) {n : ℕ} (hn : ∀ i, #(T i) = n)
    (F : (ι → α) → ℝ) (F1 : ∀ y, (∀ i, y i ∈ T i) → F y = 1) (F0 : ∀ y, ¬ (∀ i, y i ∈ T i) → F y = 0) :
    𝔼 y ∈ Fintype.piFinset (fun _ : ι => S), F y = ((n : ℝ) / #S) ^ Fintype.card ι := by
  have sub : Fintype.piFinset T ⊆ Fintype.piFinset fun _ : ι => S := Fintype.piFinset_subset _ _ hT
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_subset sub fun y _ hy => F0 y fun h => hy (Fintype.mem_piFinset.2 h),
    Finset.sum_congr rfl fun y hy => F1 y (Fintype.mem_piFinset.1 hy), Finset.sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_piFinset, Fintype.card_piFinset, div_pow]
  simp only [hn, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
end Product

theorem card_endSpan (b : ℤ) (m : ℕ) (up : Bool) : #(endSpan b m up) ≤ m := by
  unfold endSpan span
  split_ifs <;> exact card_image_le.trans_eq (card_range m)

/-- A window of `w` lies in its cell. -/
theorem hi_of_window {V : Windows} (hV : V.Placed) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) {x : Fq}
    (hx : x ∈ span (V.start a k) 523301) : hi x = a k := by
  obtain ⟨j, j0, j1, rfl⟩ := mem_span.1 hx
  have := hV.r a k
  unfold Windows.start at j0 j1
  push_cast at j1
  exact hi_of (e := j - 523776 * ((a k).val : ℤ)) (by push_cast; ring) (by omega) (by omega)

theorem count_rate : 147 * (8380417 ^ 1280 * 8380417 ^ 1536) ≤ (8377000 ^ 1280 * 8372816 ^ 1536) * 1000 := by
  set_option exponentiation.threshold 4096 in decide

theorem windows_ge : (147 / 1000 : ℝ) ≤ (8377000 / 8380417) ^ 1280 * (8372816 / 8380417) ^ 1536 := by
  rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast count_rate

/-- The part of a fit that reads `w` alone. -/
def Windows.FitsW (V : Windows) (w : Vec 6 Fq) : Prop :=
  V.good (highBits w) ∧ (∀ k, w k ∈ span (V.start (highBits w) k) 523301) ∧
    #{k | w k ∈ endSpan (V.start (highBits w) k) (V.m (highBits w) k) (V.up (highBits w) k)} ≤ 55

theorem mean_y {V : Windows} (hV : V.Placed) (w : Vec 6 Fq) :
    (𝔼 y ∈ box, if V.Fits y w then (1 : ℝ) else 0) =
      (1047125 / 1048576) ^ 1280 * if V.FitsW w then (1 : ℝ) else 0 := by
  by_cases h : V.FitsW w
  · rw [if_pos h, mul_one]
    have e := expect_windows (span (-524287) 1048576) (fun i => span (V.z (highBits w) i) 1047125)
      (fun i x hx => by
        obtain ⟨j, j0, j1, rfl⟩ := mem_span.1 hx
        have := hV.z (highBits w) i
        push_cast at j1
        exact mem_span.2 ⟨j, by omega, by push_cast; omega, rfl⟩)
      (n := 1047125) (fun i => card_span _ (by norm_num [q])) (fun y => if V.Fits y w then (1 : ℝ) else 0)
      (fun y hy => if_pos ⟨h.1, hy, h.2⟩) (fun y hy => if_neg fun hf => hy hf.2.1)
    rw [card_span _ (by norm_num [q]), Fintype.card_fin] at e
    exact e.trans (by norm_num only)
  · rw [if_neg h, mul_zero]
    exact Finset.expect_eq_zero fun y _ => if_neg fun hf => h ⟨hf.1, hf.2.2⟩

theorem mean_w {V : Windows} (hV : V.Valid) :
    16 ^ 1536 * (𝔼 a, if V.good a then (1 : ℝ) else 0) * ((523301 / 8380417) ^ 1536 * (9098 / 10000)) ≤
      𝔼 w, if V.FitsW w then (1 : ℝ) else 0 := by
  have c6 : Fintype.card (Fin (6 * 256)) = 1536 := Fintype.card_fin _
  have cq : (Fintype.card Fq : ℝ) = 8380417 := Band.RateProof.card_fq
  have ca : (Fintype.card (Vec 6 (ZMod 16)) : ℝ) = 16 ^ 1536 := by
    rw [Fintype.card_fun, ZMod.card, c6, Nat.cast_pow, Nat.cast_ofNat]
  rw [← ca]
  refine sum_cells_le (ι := Fin (6 * 256)) (α := Fq) highBits V.good (fun a k => span (V.start a k) 523301)
    (fun a k => endSpan (V.start a k) (V.m a k) (V.up a k))
    (fun a x h => funext fun k => hi_of_window hV.toPlaced a k (h k)) _ (fun x => by split_ifs <;> norm_num)
    (fun x h1 h2 h3 => (if_pos ⟨h1, h2, h3⟩).ge) fun a ha => ?_
  have hW : ∀ k, #(span (V.start a k) 523301) = 523301 := fun k => card_span _ (by norm_num [q])
  have e1 := expect_wt_one (fun k => endSpan (V.start a k) (V.m a k) (V.up a k)) hW
  have e2 := expect_wt_le (Z := fun k => endSpan (V.start a k) (V.m a k) (V.up a k)) (by norm_num) hW
    (m := V.m a) (fun k => card_endSpan _ _ _) (s := 4 / 3) (by norm_num)
  rw [cq, c6, Nat.cast_ofNat] at e1 e2
  have hm : ∑ k, (V.m a k : ℝ) ≤ 21504000 := by exact_mod_cast hV.calm a ha
  have eh : Real.exp ((4 / 3 - 1) * (∑ k, (V.m a k : ℝ)) / 523301) ≤ Real.exp (1370 / 100) :=
    Real.exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; linarith)
  have t := hint_tail
  rw [e1]
  generalize (𝔼 x, wt (fun k => span (V.start a k) 523301) (fun k => endSpan (V.start a k) (V.m a k) (V.up a k))
    (4 / 3) x) = T at e2 ⊢
  have p0 : (0 : ℝ) ≤ (523301 / 8380417) ^ 1536 := by positivity
  generalize ((523301 / 8380417 : ℝ)) ^ 1536 = P at e2 p0 ⊢
  have c0 : (0 : ℝ) ≤ (3 / 4) ^ 56 := by positivity
  generalize ((3 / 4 : ℝ)) ^ 56 = c at t c0 ⊢
  have e3 : T ≤ P * Real.exp (1370 / 100) := e2.trans (mul_le_mul_of_nonneg_left eh p0)
  have e4 := mul_le_mul_of_nonneg_left e3 c0
  have e5 := mul_le_mul_of_nonneg_left t p0
  have e6 : c * (P * Real.exp (1370 / 100)) = P * (c * Real.exp (1370 / 100)) := mul_left_comm _ _ _
  linarith only [e4, e5, e6]

/-- **With a uniform `w`, a fit has chance at least an eighth of the share of good high bits, over `κ`.** -/
theorem ideal : Ideal := by
  intro V hV
  have swap : (𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0) =
      (1047125 / 1048576) ^ 1280 * 𝔼 w, if V.FitsW w then (1 : ℝ) else 0 :=
    (Finset.expect_comm _ _ _).trans ((Finset.expect_congr rfl fun w _ => mean_y hV.toPlaced w).trans
      (Finset.mul_expect _ _ _).symm)
  rw [swap]
  have hw := mean_w hV
  have s0 : 0 ≤ 𝔼 a, if V.good a then (1 : ℝ) else 0 := Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  generalize (𝔼 a, if V.good a then (1 : ℝ) else 0) = S at hw s0 ⊢
  generalize (𝔼 w, if V.FitsW w then (1 : ℝ) else 0) = T at hw ⊢
  have e1 : Gyre.Online.kappa * (1047125 / 1048576) ^ 1280 = (8377000 / 8380417 : ℝ) ^ 1280 := by
    rw [Gyre.Online.kappa, ← mul_pow]
    congr 1
    norm_num [q]
  have e2 : (16 : ℝ) ^ 1536 * (523301 / 8380417) ^ 1536 = (8372816 / 8380417 : ℝ) ^ 1536 := by
    rw [← mul_pow]
    congr 1
    norm_num
  have hw' : (8372816 / 8380417 : ℝ) ^ 1536 * (S * (9098 / 10000)) ≤ T := by
    rw [← e2]
    refine le_of_eq_of_le ?_ hw
    generalize (16 : ℝ) ^ 1536 = u
    generalize ((523301 / 8380417 : ℝ)) ^ 1536 = v
    ring
  rw [← mul_assoc, e1]
  have n := windows_ge
  have a0 : (0 : ℝ) ≤ (8377000 / 8380417) ^ 1280 := by positivity
  generalize ((8377000 / 8380417 : ℝ)) ^ 1280 = a at n a0 ⊢
  generalize ((8372816 / 8380417 : ℝ)) ^ 1536 = b at n hw' ⊢
  have h1 := mul_le_mul_of_nonneg_left hw' a0
  have h2 := mul_le_mul_of_nonneg_right n s0
  nlinarith
end Nunatak.Protocol.RateProof
