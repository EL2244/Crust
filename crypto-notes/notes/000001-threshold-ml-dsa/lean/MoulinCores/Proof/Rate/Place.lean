import MoulinCores.Proof.Rate.Tilt

/-! # The chance of a hint at one place -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

/-! ## The first two moments of a centred Gaussian -/
theorem sq_le_exps {l : ℝ} (hl : l ≠ 0) (x : ℝ) : x ^ 2 + 2 / l ^ 2 ≤ 1 / l ^ 2 * Real.exp (l * x) + 1 / l ^ 2 * Real.exp (-l * x) := by
  have h : 1 + (l * x) ^ 2 / 2 ≤ Real.cosh (l * x) := by
    have y0 : 0 ≤ |l * x| / 2 := by positivity
    have s := Real.self_le_sinh_iff.2 y0
    have c := Real.cosh_two_mul (|l * x| / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ two_ne_zero, Real.cosh_abs] at c
    rw [c, ← sq_abs]
    nlinarith
  rw [Real.cosh_eq, mul_pow] at h
  have l2 : 0 < l ^ 2 := by positivity
  rw [neg_mul, ← mul_add, one_div_mul_eq_div, le_div_iff₀ l2, add_mul, div_mul_cancel₀ _ l2.ne']
  nlinarith

theorem second_moment {s : ℝ} (hs : 0 < s) : mean (gauss s) (fun x => .ofReal ((x : ℝ) ^ 2)) ≤ .ofReal (s ^ 2 + 1) := by
  set y := 1 / (s ^ 2 + 1) with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; nlinarith
  have ys : s ^ 2 * y ≤ 1 := by rw [hy, mul_one_div, div_le_one (by positivity)]; linarith
  set l := √(2 * y) / s with hl
  have l0 : l ≠ 0 := by positivity
  have l2 : l ^ 2 = 2 * y / s ^ 2 := by rw [hl, div_pow, Real.sq_sqrt (by positivity)]
  have e1 : l ^ 2 * s ^ 2 / 2 = y := by rw [l2]; field_simp
  have e2 : (-l) ^ 2 * s ^ 2 / 2 = y := by rw [neg_sq, e1]
  have ey : Real.exp y ≤ 1 + y + y ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rwa [abs_of_pos y0])
    linarith [(abs_le.1 this).2]
  have k0 : 0 ≤ 1 / l ^ 2 := by positivity
  have main : mean (gauss s) (fun x => .ofReal ((x : ℝ) ^ 2)) + .ofReal (2 / l ^ 2) ≤ .ofReal (s ^ 2 + 1) + .ofReal (2 / l ^ 2) := by
    rw [← mean_add_const]
    refine (mean_mono _ (g' := fun x => .ofReal (1 / l ^ 2) * .ofReal (Real.exp (l * x)) +
      .ofReal (1 / l ^ 2) * .ofReal (Real.exp (-l * x))) fun x _ => ?_).trans ?_
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul k0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sq_le_exps l0 x)
    rw [mean_add, mean_mul, mean_mul]
    refine (add_le_add (mul_le_mul_right (mgf_le hs.ne' l) _) (mul_le_mul_right (mgf_le hs.ne' (-l)) _)).trans ?_
    rw [e1, e2, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : 1 / l ^ 2 = s ^ 2 / (2 * y) := by rw [l2]; field_simp
    have e4 : 2 / l ^ 2 = s ^ 2 / y := by rw [l2]; field_simp
    have e5 : s ^ 2 / (2 * y) * (1 + y + y ^ 2) + s ^ 2 / (2 * y) * (1 + y + y ^ 2) = s ^ 2 / y + s ^ 2 + s ^ 2 * y := by field_simp; ring
    have := mul_le_mul_of_nonneg_left ey (show 0 ≤ s ^ 2 / (2 * y) by positivity)
    rw [e3, e4]; linarith
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top main

theorem mean_abs_le {s : ℝ} (hs : 0 < s) (δ : ℝ) {R : ℝ} (hR : 0 < R) (h : δ ^ 2 + s ^ 2 + 1 ≤ R ^ 2) :
    mean (gauss s) (fun b => .ofReal |δ - b|) ≤ .ofReal R := by
  have symm : mean (gauss s) (fun b => .ofReal |δ - b|) = mean (gauss s) fun b => .ofReal |δ + b| := by
    have := gauss_map_neg hs.ne' 0
    rw [neg_zero] at this
    conv_lhs => rw [← this, mean_map]
    simp only [Int.cast_neg, sub_neg_eq_add]
  have half (u : ℝ) : |u| ≤ R / 2 + u ^ 2 / (2 * R) := by
    rw [← sq_abs, div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|u| - R)]
  have two : mean (gauss s) (fun b => .ofReal |δ - b|) + mean (gauss s) (fun b => .ofReal |δ - b|) ≤ .ofReal R + .ofReal R := by
    conv_lhs => congr; rfl; rw [symm]
    rw [← mean_add]
    refine (mean_mono _ (g' := fun b => .ofReal (1 / R) * .ofReal ((b : ℝ) ^ 2) + .ofReal (R + δ ^ 2 / R)) fun b _ => ?_).trans ?_
    · rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((add_le_add (half _) (half _)).trans_eq ?_)
      field_simp; ring
    rw [mean_add_const, mean_mul]
    refine (add_le_add_left (mul_le_mul_right (second_moment hs) _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add hR.le hR.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (δ ^ 2 + s ^ 2 + 1) / R ≤ R := by rw [div_le_iff₀ hR]; linarith
    have e : 1 / R * (s ^ 2 + 1) + (R + δ ^ 2 / R) = (δ ^ 2 + s ^ 2 + 1) / R + R := by field_simp; ring
    linarith
  rw [← two_mul, ← two_mul] at two
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 two

/-! ## One edge of an arc -/
/-- A bound on the chance to pass an edge from the `n`-th point of the window on. -/
def side (t : ℝ) (n : ℕ) : ℝ≥0∞ := if n < ⌈t⌉₊ then 1 else .ofReal (2832 / 2833) ^ (n - ⌈t⌉₊)
theorem tsum_side (t : ℝ) : ∑' n, side t n ≤ .ofReal (max t 0 + 2834) := by
  rw [← Summable.sum_add_tsum_nat_add' (k := ⌈t⌉₊) ENNReal.summable]
  have a : ∑ n ∈ range ⌈t⌉₊, side t n = ⌈t⌉₊ := by
    rw [sum_congr rfl fun n hn => show side t n = 1 from if_pos (mem_range.1 hn)]; simp
  have b : ∑' n, side t (n + ⌈t⌉₊) = .ofReal 2833 := by
    have e (n : ℕ) : side t (n + ⌈t⌉₊) = .ofReal (2832 / 2833) ^ n := by rw [side, if_neg (by omega), Nat.add_sub_cancel]
    rw [tsum_congr e, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [a, b, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total t 0 with h | h
  · rw [Nat.ceil_eq_zero.2 h, max_eq_right h]; norm_num
  · linarith [Nat.ceil_lt_add_one h, le_max_left t 0]
/-- The weight and the slope of the tilt for one edge. -/
def edgeWeight (t : ℝ) (n : ℕ) : ℝ≥0∞ := if n < ⌈t⌉₊ then 1 else .ofReal (Real.exp (-((n - t) / 16 + 31250 / 177) / 177))
def edgeSlope (t : ℝ) (n : ℕ) : ℝ := if n < ⌈t⌉₊ then 0 else 1 / 177
theorem edge_at (t : ℝ) (n : ℕ) (y : ℝ) {P : Prop} (h : P → (n - t) / 16 + 31250 / 177 ≤ y) :
    ind P ≤ edgeWeight t n * .ofReal (Real.exp (edgeSlope t n * y)) := by
  unfold edgeWeight edgeSlope
  split_ifs
  · simpa using ind_le_one P
  · by_cases c : P
    · rw [ind_pos c, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith [h c]))
    · rw [ind_neg c]; exact zero_le
theorem edge_mass (t : ℝ) (n : ℕ) : edgeWeight t n * .ofReal (Real.exp (edgeSlope t n ^ 2 * 250 ^ 2 / 2)) ≤ side t n := by
  unfold edgeWeight edgeSlope side
  split_ifs with h
  · simp
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-(1 / 2832)) ≤ 2832 / 2833 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2832)]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le e _)
    rw [← Real.exp_nat_mul, Nat.cast_sub (not_lt.1 h)]
    exact Real.exp_le_exp.2 (by linarith [Nat.le_ceil t])

/-- The tilt at one place. Here `δ` is the error that stands before the narrow noise, and `ψ` is the low part. -/
def placeTilt (l : ℝ≥0∞) (δ : ℝ) (ψ : Fq) : Tilt :=
  let t := 500000 / 177 - 3121 - 16 * δ; let t' := 500000 / 177 - 3121 + 16 * δ
  ⟨![1, l * edgeWeight t (ψ.val - 3136), l * edgeWeight t' (q - 3137 - ψ.val)],
    ![0, edgeSlope t (ψ.val - 3136), -edgeSlope t' (q - 3137 - ψ.val)]⟩
theorem placeTilt_at (l : ℝ≥0∞) (δ y : ℝ) {ψ : Fq} {i} (h : p.Inside i ψ) {P P' : Prop} (hP : P → 16 * δ + ψ.val - 15 ≤ 16 * y)
    (hP' : P' → q - 16 - ψ.val - 16 * δ ≤ -16 * y) : 1 + l * ind P + l * ind P' ≤ (placeTilt l δ ψ).at y := by
  obtain ⟨a, b⟩ := h
  simp only [placeTilt, Tilt.at, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, mul_assoc, neg_mul_comm]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_right (edge_at _ _ _ fun c => ?_) _)) (mul_le_mul_right (edge_at _ _ _ fun c => ?_) _)
  · rw [Nat.cast_sub (by omega)]; have := hP c; push_cast; linarith
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by norm_num)]; have := hP' c; push_cast at this ⊢; linarith
theorem placeTilt_mass (l : ℝ≥0∞) (δ : ℝ) (ψ : Fq) : (placeTilt l δ ψ).mass 250 ≤
    1 + l * side (500000 / 177 - 3121 - 16 * δ) (ψ.val - 3136) + l * side (500000 / 177 - 3121 + 16 * δ) (q - 3137 - ψ.val) := by
  simp only [placeTilt, Tilt.mass, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_assoc, neg_sq]
  refine add_le_add (add_le_add (by simp) (mul_le_mul_right (edge_mass _ _) _)) (mul_le_mul_right (edge_mass _ _) _)

/-! ## The mean over the window -/
theorem sum_le_tsum_of_inj {α : Type} [Fintype α] {P : α → Prop} (h : α → ℕ) (inj : ∀ a b, P a → P b → h a = h b → a = b) (φ : ℕ → ℝ≥0∞) :
    ∑ ψ, ind (P ψ) * φ (h ψ) ≤ ∑' n, φ n := by
  have : ∑ ψ, ind (P ψ) * φ (h ψ) = ∑ n ∈ Finset.image h {ψ | P ψ}, φ n := by
    rw [sum_image fun a ha b hb => inj a b (by simpa using ha) (by simpa using hb), sum_filter]
    exact sum_congr rfl fun ψ _ => by by_cases c : P ψ <;> simp [c]
  exact this ▸ ENNReal.sum_le_tsum _
theorem le_sum_ind {α : Type} [Fintype α] {P : α → Prop} (N : ℕ) (h : ℕ → α) (hP : ∀ n < N, P (h n))
    (inj : ∀ a < N, ∀ b < N, h a = h b → a = b) : (N : ℝ≥0∞) ≤ ∑ ψ, ind (P ψ) :=
  calc (N : ℝ≥0∞) = ∑ n ∈ range N, ind (P (h n)) := by rw [sum_congr rfl fun n hn => ind_pos (hP n (mem_range.1 hn))]; simp
    _ = ∑ ψ ∈ Finset.image h (range N), ind (P ψ) :=
        (sum_image (f := fun ψ => ind (P ψ)) fun a ha b hb => inj a (by simpa using ha) b (by simpa using hb)).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
/-- The share of the window at one place. -/
def placeShare (p : Profile) (i : Place) : ℝ≥0∞ := mean (unif Fq) fun ψ => ind (p.Inside i ψ)
theorem card_Fq : (Fintype.card Fq : ℝ≥0∞) = .ofReal q := by rw [ZMod.card, ENNReal.ofReal_natCast]
theorem placeShare_ge (h : p.Priced) (i : Place) : .ofReal ((q - 6784) / q) ≤ placeShare p i := by
  have k := h.2.2.2 i
  have : ((8373633 : ℕ) : ℝ≥0∞) ≤ ∑ ψ, ind (p.Inside i ψ) := by
    have lt {n : ℕ} (hn : n < 8373633) : p.above i + 3136 + n < q := by unfold q; omega
    refine le_sum_ind _ (fun n => ((p.above i + 3136 + n : ℕ) : Fq)) (fun n hn => ?_) fun a ha b hb e => ?_
    · rw [Profile.Inside, ZMod.val_cast_of_lt (lt hn)]; unfold q; omega
    · have := congrArg ZMod.val e
      rw [ZMod.val_cast_of_lt (lt ha), ZMod.val_cast_of_lt (lt hb)] at this; omega
  rw [placeShare, mean_unif, card_Fq, ENNReal.ofReal_div_of_pos (by norm_num)]
  refine ENNReal.div_le_div_right (le_trans (le_of_eq ?_) this) _
  rw [← ENNReal.ofReal_natCast]; norm_num

theorem place_window (h : p.Priced) (i : Place) {l : ℝ} (hl : 0 ≤ l) (δ : ℝ) :
    mean (unif Fq) (fun ψ => ind (p.Inside i ψ) * (placeTilt (.ofReal l) δ ψ).mass 250) ≤
      placeShare p i * (1 + .ofReal (16 * l / (q - 6784)) * (.ofReal |δ| + .ofReal 356)) := by
  set t := 500000 / 177 - 3121 - 16 * δ
  set t' := 500000 / 177 - 3121 + 16 * δ
  have s1 := (sum_le_tsum_of_inj (P := p.Inside i) (fun ψ => ψ.val - 3136) (fun a b ha hb e => ZMod.val_injective _ (by
    have := ha.1; have := hb.1; omega)) (side t)).trans (tsum_side t)
  have s2 := (sum_le_tsum_of_inj (P := p.Inside i) (fun ψ => q - 3137 - ψ.val) (fun a b ha hb e => ZMod.val_injective _ (by
    have := ha.2; have := hb.2; omega)) (side t')).trans (tsum_side t')
  refine (mean_mono _ fun ψ _ => mul_le_mul_right (placeTilt_mass _ δ ψ) _).trans ?_
  simp only [mul_add, mul_one, mul_left_comm _ (ENNReal.ofReal l)]
  rw [mean_add, mean_add, mean_mul, mean_mul, add_assoc, ← mul_add, ← mul_add]
  refine add_le_add le_rfl ?_
  rw [mean_unif, mean_unif, card_Fq]
  refine (mul_le_mul_right (add_le_add (ENNReal.div_le_div_right s1 _) (ENNReal.div_le_div_right s2 _)) _).trans
    (le_trans ?_ (mul_le_mul_left (placeShare_ge h i) _))
  have q0 : (0 : ℝ) < q := by norm_num
  rw [← ENNReal.ofReal_div_of_pos q0, ← ENNReal.ofReal_div_of_pos q0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hl, ← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by norm_num)), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have m : max t 0 + max t' 0 ≤ 16 * |δ| := by
    have := le_abs_self δ; have := neg_abs_le δ
    rcases le_total t 0 with a | a <;> rcases le_total t' 0 with b | b <;>
      simp only [max_eq_right, max_eq_left, a, b] <;> simp only [t, t'] at a b ⊢ <;> linarith
  have e : ((q : ℝ) - 6784) / q * (16 * l / (q - 6784) * (|δ| + 356)) = l * ((16 * |δ| + 16 * 356) / q) := by
    have : (q : ℝ) - 6784 ≠ 0 := by norm_num
    field_simp
  rw [e, ← add_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) q0.le) hl

theorem hintTilt_pos (p : Profile) : 0 < hintTilt p := by unfold hintTilt; split_ifs <;> norm_num
/-- The mean at one place, over the low part in the window and the wide share of the noise. -/
theorem place_mean (ok : p.Ok) (h : p.Priced) (i : Place) (δ : ℝ) :
    mean (unif Fq) (fun ψ => mean (gauss (wideShare p)) fun b => ind (p.Inside i ψ) *
      (placeTilt (.ofReal (hintTilt p)) (δ - b) ψ).mass 250) ≤ placeShare p i * .ofReal (Real.exp (load p δ)) := by
  have l := hintTilt_pos p
  have w := wideShare_ge ok
  rw [mean_comm]
  refine (mean_mono _ fun (b : ℤ) _ => place_window h i l.le (δ - b)).trans ?_
  rw [mean_mul]
  refine mul_le_mul_right ?_ _
  simp only [add_comm (1 : ℝ≥0∞)]
  rw [mean_add_const, mean_mul, mean_add_const]
  have R : 0 < √(δ ^ 2 + p.T * p.dev.2 ^ 2 + 250 ^ 2) := by positivity
  have a := mean_abs_le (s := wideShare p) (by linarith) δ R (by
    rw [Real.sq_sqrt (by positivity), wideShare_sq ok]; linarith)
  refine (add_le_add_left (mul_le_mul_right (add_le_add_left a _) _) _).trans ?_
  rw [← ENNReal.ofReal_add R.le (by norm_num), ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by norm_num)), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (by positivity) (by norm_num)) (by positivity)) zero_le_one]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
  rw [load]; ring

end MoulinCores.Rate
