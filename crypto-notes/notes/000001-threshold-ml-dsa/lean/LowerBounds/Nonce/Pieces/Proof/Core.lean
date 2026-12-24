import Mathlib
/-! # From the norm 4/3 to the norm 4 under a window, one coefficient at a time -/
noncomputable section
namespace LowerBounds.Nonce.Pieces
open Finset
variable {X Y : Type}

theorem exists_root {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (hn : n ≠ 0) : ∃ r, 0 ≤ r ∧ r ^ n = a :=
  ⟨a ^ (n : ℝ)⁻¹, Real.rpow_nonneg ha _, Real.rpow_inv_natCast_pow ha hn⟩

/-- Jensen's inequality with weights `t`. -/
theorem jensen (s : Finset Y) (t φ : Y → ℝ) (ht : ∀ y ∈ s, 0 ≤ t y) (hφ : ∀ y ∈ s, 0 ≤ φ y) (h0 : ∀ y ∈ s, t y = 0 → φ y = 0)
    (n : ℕ) : (∑ y ∈ s, φ y) ^ (n + 1) ≤ (∑ y ∈ s, t y) ^ n * ∑ y ∈ s, t y * (φ y / t y) ^ (n + 1) := by
  rcases (sum_nonneg ht).eq_or_lt with z | z
  · rw [sum_eq_zero fun y hy => h0 y hy ((sum_eq_zero_iff_of_nonneg ht).1 z.symm y hy), zero_pow n.succ_ne_zero]
    exact mul_nonneg (pow_nonneg z.le _) (sum_nonneg fun y hy => mul_nonneg (ht y hy)
      (pow_nonneg (div_nonneg (hφ y hy) (ht y hy)) _))
  have := Real.pow_arith_mean_le_arith_mean_pow s (fun y => t y / ∑ y ∈ s, t y) (fun y => φ y / t y)
    (fun y hy => div_nonneg (ht y hy) z.le) (by rw [← sum_div, div_self z.ne']) (fun y hy => div_nonneg (hφ y hy) (ht y hy))
    (n + 1)
  rw [sum_congr rfl fun y hy => show t y / (∑ y ∈ s, t y) * (φ y / t y) = φ y / ∑ y ∈ s, t y by
    by_cases e : t y = 0
    · simp [e, h0 y hy e]
    · field_simp, ← sum_div, div_pow, div_le_iff₀ (pow_pos z _)] at this
  refine this.trans_eq ?_
  simp only [div_mul_eq_mul_div, ← sum_div]
  field_simp
  ring

theorem holder4 (s : Finset Y) (α h : Y → ℝ) (hα : ∀ y ∈ s, 0 ≤ α y) (hh : ∀ y ∈ s, 0 ≤ h y) :
    (∑ y ∈ s, α y ^ 3 * h y) ^ 4 ≤ (∑ y ∈ s, α y ^ 4) ^ 3 * ∑ y ∈ s, h y ^ 4 := by
  refine (jensen s (fun y => α y ^ 4) (fun y => α y ^ 3 * h y) (fun y hy => pow_nonneg (hα y hy) _)
    (fun y hy => mul_nonneg (pow_nonneg (hα y hy) _) (hh y hy)) (fun y _ e => by rw [pow_eq_zero_iff (by norm_num)] at e; simp [e])
    3).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (pow_nonneg (sum_nonneg fun y hy => pow_nonneg (hα y hy) _) _))
  by_cases e : α y = 0
  · simp [e]; positivity
  · exact le_of_eq (by rw [show (3 + 1 : ℕ) = 4 from rfl]; field_simp)

/-- Minkowski's inequality for cubes. -/
theorem cube_sum [Fintype X] [Fintype Y] (φ : Y → X → ℝ) (T : Y → ℝ) {c : ℝ} (hφ : ∀ y x, 0 ≤ φ y x) (hT : ∀ y, 0 ≤ T y)
    (h : ∀ y, ∑ x, φ y x ^ 3 ≤ c * T y ^ 3) : ∑ x, (∑ y, φ y x) ^ 3 ≤ c * (∑ y, T y) ^ 3 := by
  have h0 : ∀ y x, T y = 0 → φ y x = 0 := fun y x e => by
    have := h y
    rw [e, zero_pow three_ne_zero, mul_zero] at this
    exact pow_eq_zero_iff three_ne_zero |>.1 (le_antisymm ((single_le_sum (f := fun x => φ y x ^ 3)
      (fun x _ => pow_nonneg (hφ y x) _) (mem_univ x)).trans this) (pow_nonneg (hφ y x) _))
  refine (sum_le_sum fun x _ => jensen univ T (φ · x) (fun y _ => hT y) (fun y _ => hφ y x) (fun y _ => h0 y x) 2).trans ?_
  rw [← mul_sum, sum_comm, pow_succ _ 2, mul_left_comm, mul_sum univ T]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (sq_nonneg _)
  rcases (hT y).eq_or_lt with e | e
  · simp [← e]
  · simp only [div_pow, ← mul_sum, ← sum_div]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos e _)]
    have := mul_le_mul_of_nonneg_left (h y) e.le
    norm_num at this ⊢
    linarith

/-- The kernel maps the norm 4/3 to the norm 4 with the constant `c^(1/4)`. Functions are written as cubes. -/
def Hyper [Fintype X] (K : X → X → ℝ) (c : ℝ) : Prop :=
  ∀ γ : X → ℝ, (∀ y, 0 ≤ γ y) → ∑ x, (∑ y, K x y * γ y ^ 3) ^ 4 ≤ c * (∑ y, γ y ^ 4) ^ 3

theorem Hyper.prod [Fintype X] [Fintype Y] {K : X → X → ℝ} {K' : Y → Y → ℝ} {c c' : ℝ} (h : Hyper K c) (h' : Hyper K' c')
    (hc : 0 ≤ c) (hK' : ∀ x y, 0 ≤ K' x y) : Hyper (fun x y : X × Y => K x.1 y.1 * K' x.2 y.2) (c * c') := fun γ hγ => by
  choose δ δ0 hδ using fun (y : X) (x' : Y) => exists_root (a := ∑ y', K' x' y' * γ (y, y') ^ 3)
    (sum_nonneg fun y' _ => mul_nonneg (hK' _ _) (pow_nonneg (hγ _) _)) 3 three_ne_zero
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← hδ]
  rw [sum_comm]
  refine (sum_le_sum fun x' _ => h (δ · x') (δ0 · x')).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (cube_sum (fun y x' => δ y x' ^ 4) (fun y => ∑ y', γ (y, y') ^ 4)
    (fun _ _ => pow_nonneg (δ0 _ _) _) (fun _ => sum_nonneg fun _ _ => pow_nonneg (hγ _) _) fun y => ?_) hc
  refine le_trans (le_of_eq (sum_congr rfl fun x' _ => ?_)) (h' (fun y' => γ (y, y')) fun _ => hγ _)
  rw [← hδ]; ring

theorem Hyper.pi [Fintype X] {K : X → X → ℝ} {c : ℝ} (h : Hyper K c) (hc : 0 ≤ c) (hK : ∀ x y, 0 ≤ K x y) (n : ℕ) :
    Hyper (fun x y : Fin n → X => ∏ i, K (x i) (y i)) (c ^ n) := by
  induction n with
  | zero => intro γ _; simp only [Fintype.sum_unique, univ_eq_empty, prod_empty]; exact le_of_eq (by ring)
  | succ n ih =>
    intro γ hγ
    let e := Fin.consEquiv fun _ : Fin (n + 1) => X
    have := h.prod ih hc (fun x y => prod_nonneg fun i _ => hK _ _) (fun y => γ (e y)) fun _ => hγ _
    rw [← e.sum_comp, ← e.sum_comp (fun y => γ y ^ 4), pow_succ' c]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    rw [← e.sum_comp]
    simp [e, Fin.prod_univ_succ, Fin.consEquiv]

/-- Two parts of mass at most 1 and height at most `h`. -/
theorem Hyper.pair [Fintype X] {K : X → X → ℝ} {c h : ℝ} (hyp : Hyper K c) (hc : 0 ≤ c) (hK : ∀ x y, 0 ≤ K x y) {f g : X → ℝ}
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : 0 ≤ h) (fh : ∀ x, f x ≤ h) (gh : ∀ x, g x ≤ h) (f1 : ∑ x, f x ≤ 1)
    (g1 : ∑ x, g x ≤ 1) : (∑ x, ∑ y, f x * (K x y * g y)) ^ 4 ≤ c * h ^ 2 := by
  obtain ⟨η, η0, rfl⟩ := exists_root h0 3 three_ne_zero
  have root : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ η ^ 3) → ∑ x, f x ≤ 1 →
      ∃ α : X → ℝ, (∀ x, 0 ≤ α x) ∧ (∀ x, α x ^ 3 = f x) ∧ (∑ x, α x ^ 4) ^ 3 ≤ η ^ 3 := fun f f0 fh f1 => by
    choose α α0 hα using fun x => exists_root (f0 x) 3 three_ne_zero
    refine ⟨α, α0, hα, pow_le_pow_left₀ (sum_nonneg fun x _ => pow_nonneg (α0 x) _) ?_ _⟩
    calc ∑ x, α x ^ 4 ≤ ∑ x, η * f x := sum_le_sum fun x _ => by
          rw [pow_succ', hα]
          exact mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero η0 ((hα x).trans_le (fh x))) (f0 x)
      _ ≤ η := by rw [← mul_sum]; exact mul_le_of_le_one_right η0 f1
  obtain ⟨α, α0, hα, a⟩ := root f f0 fh f1
  obtain ⟨γ, γ0, hγ, b⟩ := root g g0 gh g1
  simp only [← mul_sum, ← hα, ← hγ]
  refine (holder4 univ α _ (fun x _ => α0 x) fun x _ => sum_nonneg fun y _ => mul_nonneg (hK _ _) (pow_nonneg (γ0 _) _)).trans ?_
  refine (mul_le_mul a ((hyp γ γ0).trans (mul_le_mul_of_nonneg_left b hc)) (sum_nonneg fun x _ => by positivity)
    (pow_nonneg η0 _)).trans_eq (by ring)

/-! ## One coefficient -/
theorem two_halves {P P' a a' w : ℝ} (P0 : 0 ≤ P) (P0' : 0 ≤ P') (a0 : 0 ≤ a) (a0' : 0 ≤ a') (w0 : 0 ≤ w)
    (h : P ^ 4 ≤ a ^ 3 * w) (h' : P' ^ 4 ≤ a' ^ 3 * w) :
    (P + P') ^ 4 ≤ w * (13 / 10 * (a + a') ^ 3 + 10 / 3 * ((a + a') * (a * a'))) := by
  obtain ⟨α, α0, rfl⟩ := exists_root a0 4 four_ne_zero
  obtain ⟨β, β0, rfl⟩ := exists_root a0' 4 four_ne_zero
  obtain ⟨ω, ω0, rfl⟩ := exists_root w0 4 four_ne_zero
  have p : P ≤ ω * α ^ 3 := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h.trans_eq (by ring))
  have p' : P' ≤ ω * β ^ 3 := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h'.trans_eq (by ring))
  refine (pow_le_pow_left₀ (by positivity) (add_le_add p p') 4).trans ?_
  rw [← mul_add, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have c : (α ^ 3 + β ^ 3) ^ 2 ≤ (α ^ 4 + β ^ 4) * (α ^ 2 + β ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg β)) (sq_nonneg (α - β))]
  have c2 := pow_le_pow_left₀ (by positivity) c 2
  have d : 0 ≤ (α ^ 4 + β ^ 4) * (α ^ 4 + β ^ 4 - 10 / 3 * (α ^ 2 * β ^ 2)) ^ 2 := by positivity
  nlinarith

theorem chain (m : ℕ → ℝ) (h : ∀ i, 0 ≤ m i) (k : ℕ) : ∑ i ∈ range (k + 1), m i ^ 3 +
    3 * ∑ i ∈ range k, (m i + m (i + 1)) * (m i * m (i + 1)) ≤ (∑ i ∈ range (k + 1), m i) ^ 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have l : m k ≤ ∑ i ∈ range (k + 1), m i := single_le_sum (fun i _ => h i) (self_mem_range_succ k)
    rw [sum_range_succ _ (k + 1), sum_range_succ (fun i => (m i + m (i + 1)) * (m i * m (i + 1))) k,
      sum_range_succ m (k + 1)]
    generalize ∑ i ∈ range (k + 1), m i = S at *
    have := h k; have := h (k + 1)
    nlinarith [mul_nonneg (h (k + 1)) (sub_nonneg.2 (pow_le_pow_left₀ (h k) l 2)),
      mul_nonneg (sq_nonneg (m (k + 1))) (sub_nonneg.2 l)]

variable {N : ℕ} [NeZero N]
/-- The sum over `w` neighbouring residues. -/
def win (f : ZMod N → ℝ) (w : ℕ) (x : ZMod N) : ℝ := ∑ j ∈ range w, f (x + j)
theorem win_add (f : ZMod N → ℝ) (w w' : ℕ) (x) : win f (w + w') x = win f w x + win f w' (x + w) := by
  simp only [win, sum_range_add, Nat.cast_add, add_assoc]
theorem win_mul (f : ZMod N → ℝ) (w k : ℕ) (x) : win f (k * w) x = ∑ i ∈ range k, win f w (x + (i * w : ℕ)) := by
  induction k with
  | zero => simp [win]
  | succ k ih => rw [add_one_mul, win_add, ih, sum_range_succ]
theorem win_eq (f : ZMod N → ℝ) {w : ℕ} (hw : w ≤ N) (x) :
    ∑ y, (if (y - x).val < w then 1 else 0) * f y = win f w x := by
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_nbij' (fun y => (y - x).val) (fun j => x + j) (fun y hy => mem_range.2 (mem_filter.1 hy).2) (fun j hj => ?_)
    (fun y _ => by simp) (fun j hj => ?_) fun y _ => by simp
  · rw [mem_filter, add_sub_cancel_left, ZMod.val_cast_of_lt ((mem_range.1 hj).trans_le hw)]
    exact ⟨mem_univ _, mem_range.1 hj⟩
  · rw [add_sub_cancel_left, ZMod.val_cast_of_lt ((mem_range.1 hj).trans_le hw)]
theorem sum_shift (f : ZMod N → ℝ) (c) : ∑ x, f (x + c) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight c) f

theorem cells_bound (a : ZMod N → ℝ) (a0 : ∀ x, 0 ≤ a x) {T v : ℝ} (w : ℕ) (total : ∑ x, a x = v * T)
    (le : ∀ x, ∑ i ∈ range 15, a (x + (i * w : ℕ)) ≤ T) :
    ∑ x, (13 / 10 * (a x + a (x + w)) ^ 3 + 10 / 3 * ((a x + a (x + w)) * (a x * a (x + w)))) ≤ 13 / 5 * (v * T ^ 3) := by
  have one : ∀ x, ∑ i ∈ range 15, a (x + (i * w : ℕ)) ^ 3 + 3 * ∑ i ∈ range 14, (a (x + (i * w : ℕ)) +
      a (x + (i * w : ℕ) + w)) * (a (x + (i * w : ℕ)) * a (x + (i * w : ℕ) + w)) ≤
      T ^ 2 * ∑ i ∈ range 15, a (x + (i * w : ℕ)) := fun x => by
    have c := chain (fun i => a (x + (i * w : ℕ))) (fun _ => a0 _) 14
    have e : ∀ i : ℕ, x + ((i + 1) * w : ℕ) = x + (i * w : ℕ) + w := fun i => by push_cast; ring
    simp only [e] at c
    have s0 : 0 ≤ ∑ i ∈ range 15, a (x + (i * w : ℕ)) := sum_nonneg fun _ _ => a0 _
    exact c.trans ((pow_succ _ 2).trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 (le x) 2) s0))
  have key : ∀ (f : ZMod N → ℝ) (k : ℕ), ∑ x, ∑ i ∈ range k, f (x + (i * w : ℕ)) = k * ∑ x, f x := fun f k => by
    rw [sum_comm]; simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]
  have := sum_le_sum fun x (_ : x ∈ univ) => one x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, key (fun x => a x ^ 3), key a,
    key (fun x => (a x + a (x + w)) * (a x * a (x + w))), total] at this
  have R0 : 0 ≤ ∑ x, (a x + a (x + w)) * (a x * a (x + w)) :=
    sum_nonneg fun x _ => mul_nonneg (add_nonneg (a0 _) (a0 _)) (mul_nonneg (a0 _) (a0 _))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_congr rfl fun x _ => show (a x + a (x + w)) ^ 3 = a x ^ 3 + a (x + w) ^ 3 +
    3 * ((a x + a (x + w)) * (a x * a (x + w))) by ring, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_shift (fun x => a x ^ 3)]
  push_cast at this
  nlinarith

theorem hyper_window {w : ℕ} (hw : 15 * w ≤ N) :
    Hyper (fun x y : ZMod N => if (y - x).val < 2 * w then 1 else 0) (13 / 5 * w ^ 2) := fun γ hγ => by
  have a0 : ∀ x, 0 ≤ win (fun y => γ y ^ 4) w x := fun x => sum_nonneg fun _ _ => pow_nonneg (hγ _) _
  have p0 : ∀ x, 0 ≤ win (fun y => γ y ^ 3) w x := fun x => sum_nonneg fun _ _ => pow_nonneg (hγ _) _
  have half : ∀ x, win (fun y => γ y ^ 3) w x ^ 4 ≤ win (fun y => γ y ^ 4) w x ^ 3 * w := fun x => by
    simpa [win] using holder4 (range w) (fun j => γ (x + j)) (fun _ => 1) (fun _ _ => hγ _) fun _ _ => zero_le_one
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have := cells_bound (T := ∑ y, γ y ^ 4) (v := w) _ a0 w
    (by simp only [win]; rw [sum_comm]; simp only [sum_shift (fun y => γ y ^ 4), sum_const, card_range, nsmul_eq_mul])
    fun x => by
      rw [← win_mul, ← win_eq _ hw]
      exact sum_le_sum fun y _ => mul_le_of_le_one_left (pow_nonneg (hγ _) _) (by split_ifs <;> norm_num)
  have e : ∀ x, ∑ y, (if (y - x).val < 2 * w then 1 else 0) * γ y ^ 3 =
      win (fun y => γ y ^ 3) w x + win (fun y => γ y ^ 3) w (x + w) := fun x => by
    rw [win_eq (fun y => γ y ^ 3) (show 2 * w ≤ N by omega), two_mul w, win_add]
  refine (sum_le_sum fun x _ => (congrArg (· ^ 4) (e x)).trans_le
    (two_halves (p0 _) (p0 _) (a0 _) (a0 _) w0 (half _) (half _))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left this w0).trans_eq (by ring)

end LowerBounds.Nonce.Pieces
