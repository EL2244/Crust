import Cost.Proof.Leak.Diagonal
/-! # The rounding errors of one part of the state -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Challenge Common.Negacyclic
open Cost.Short (cas rev hat unhat casAt rev_rev floor_near ediv_near ndiv_near cas_mod cas_le)
variable {n : ℕ}

/-- One unit in the last place. -/
def ε : ℝ := 1 / 2 ^ 768
theorem ε_pos : 0 < ε := by unfold ε; positivity
theorem ε_small : 2 ^ 300 * ε ≤ 1 := by unfold ε; norm_num
theorem big_ε : 2 ^ 768 * ε = 1 := by unfold ε; norm_num
theorem times_near {x x' y y' ex ey bx b : ℝ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey) (h1 : |x| ≤ bx) (h2 : |y'| ≤ b) :
    |x' * y' - x * y| ≤ ex * b + bx * ey := by
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  exacts [mul_le_mul hx h2 (abs_nonneg _) ((abs_nonneg _).trans hx), mul_le_mul h1 hy (abs_nonneg _) ((abs_nonneg _).trans h1)]
theorem le_of_near {x x' e b : ℝ} (h : |x' - x| ≤ e) (hb : |x| ≤ b) : |x'| ≤ b + e := by
  have := abs_sub_abs_le_abs_sub x' x; linarith
theorem near_trans {x y z e e' : ℝ} (h : |x - y| ≤ e) (h' : |y - z| ≤ e') : |x - z| ≤ e + e' := (abs_sub_le x y z).trans (add_le_add h h')
theorem near_add {x y x' y' e e' : ℝ} (h : |x' - x| ≤ e) (h' : |y' - y| ≤ e') : |x' + y' - (x + y)| ≤ e + e' := by
  rw [show x' + y' - (x + y) = (x' - x) + (y' - y) by ring]; exact (abs_add_le _ _).trans (add_le_add h h')
theorem near_sub {x y x' y' e e' : ℝ} (h : |x' - x| ≤ e) (h' : |y' - y| ≤ e') : |x' - y' - (x - y)| ≤ e + e' := by
  rw [show x' - y' - (x - y) = (x' - x) - (y' - y) by ring]; exact (abs_sub _ _).trans (add_le_add h h')
/-- A quotient of whole numbers, in units. -/
theorem ediv_unit (N D : ℤ) (hD : 0 < D) : |((N / D : ℤ) : ℝ) * ε - N / D * ε| ≤ ε := by
  rw [← sub_mul, abs_mul, abs_of_pos ε_pos]; exact mul_le_of_le_one_left ε_pos.le (ediv_near N D hD)
theorem ndiv_unit (a b : ℕ) (hb : 0 < b) : |((a / b : ℕ) : ℝ) * ε - a / b * ε| ≤ ε := by
  rw [← sub_mul, abs_mul, abs_of_pos ε_pos]; exact mul_le_of_le_one_left ε_pos.le (ndiv_near a b hb)
theorem cut_near (a b : ℕ) {y e : ℝ} (hy : 0 ≤ y) (h : |(a : ℝ) * ε - b * ε - y| ≤ e) : |((a - b : ℕ) : ℝ) * ε - y| ≤ e := by
  rcases le_total b a with l | l
  · rwa [Nat.cast_sub l, sub_mul]
  · have : (a : ℝ) * ε ≤ b * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast l) ε_pos.le
    rw [Nat.sub_eq_zero_of_le l, abs_le] at *; constructor <;> push_cast <;> linarith [h.1]
theorem table_near (z : Fin 256 → ℤ) (f : Fin 256 → Fin 256 × Fin 256) {B : ℝ} (h : ∀ t, |(z t : ℝ)| ≤ B) :
    |((∑ t, z t * entry (f t).1 (f t).2 : ℤ) : ℝ) * ε - ∑ t, (z t : ℝ) * casAt (f t).1 (f t).2| ≤ 256 * B * ε := by
  have one (k j : Fin 256) : |(entry k j : ℝ) * ε - casAt k j| ≤ ε := by
    have := floor_near (2 ^ 768 * cas ((k : ℕ) * (2 * j + 1) % 512))
    rw [show (entry k j : ℝ) * ε - casAt k j = (entry k j - 2 ^ 768 * casAt k j) * ε by rw [sub_mul, mul_right_comm, big_ε, one_mul], abs_mul, abs_of_pos ε_pos]
    refine mul_le_of_le_one_left ε_pos.le ?_
    simp only [entry, casInt, casAt]
    rwa [cas_mod] at this ⊢
  push_cast
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * ε) fun t _ => ?_).trans (by simp [mul_assoc]))
  rw [mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul (h t) (one _ _) (abs_nonneg _) ((abs_nonneg _).trans (h t))
theorem hat_le {x : Fin 256 → ℝ} {B : ℝ} (h : ∀ k, |x k| ≤ B) (j : Fin 256) : |hat x j| ≤ 32 * B :=
  (Short.hat_abs_le x j).trans (by have := sum_le_card_nsmul univ (fun k => |x k|) B fun k _ => h k; simp at this; linarith)
theorem unhat_le {y : Fin 256 → ℝ} {B : ℝ} (h : ∀ j, |y j| ≤ B) (k : Fin 256) : |unhat y k| ≤ 32 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B / 8) fun j _ => ?_).trans (by simp; linarith))
  rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  have := mul_le_mul (h j) (cas_le ((k : ℕ) * (2 * j + 1))) (abs_nonneg _) ((abs_nonneg _).trans (h j))
  change |y j| * |cas _| / 16 ≤ _; linarith
theorem unhat_near {y y' : Fin 256 → ℝ} {B : ℝ} (h : ∀ j, |y' j - y j| ≤ B) (k : Fin 256) : |unhat y' k - unhat y k| ≤ 32 * B := by
  have : unhat y' k - unhat y k = unhat (fun j => y' j - y j) k := by simp only [unhat, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; exact unhat_le h k
/-- The transform of whole numbers at 512 places, in units. -/
theorem forth_near (z : Fin 256 → ℤ) {B : ℝ} (h : ∀ k, |(z k : ℝ)| ≤ B) (j : Fin 256) :
    |(forth z j : ℝ) / 2 ^ 516 * ε - hat (fun k => (z k : ℝ) / 2 ^ 512) j| ≤ B / 2 ^ 508 * ε := by
  have := table_near z (fun k => (k, j)) h
  have e : hat (fun k => (z k : ℝ) / 2 ^ 512) j = (∑ k, (z k : ℝ) * casAt k j) / 2 ^ 516 := by
    rw [hat, sum_div]; exact sum_congr rfl fun _ _ => by ring
  rw [e, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 516 by positivity), div_le_iff₀ (by positivity)]
  exact this.trans_eq (by ring)

/-! ## The challenge at the roots -/
variable {c : Fin 256 → ℤ} (hc : ∀ k, |c k| ≤ 1) (j : Fin 256)
include hc
theorem norm_evalAt : ‖evalAt c (zeta j)‖ ≤ 256 := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp))
  rw [norm_mul, norm_pow, Short.norm_zeta, one_pow, mul_one, Complex.norm_intCast]; exact_mod_cast hc k
theorem reAt_le : |reAt c j| ≤ 256 := (Complex.abs_re_le_norm _).trans (norm_evalAt hc j)
theorem imAt_le : |imAt c j| ≤ 256 := (Complex.abs_im_le_norm _).trans (norm_evalAt hc j)
theorem specAt_le : specAt c j ≤ 2 ^ 16 := by
  have := norm_evalAt hc j; have e := Complex.sq_norm (evalAt c (zeta j)); rw [Complex.normSq_apply] at e
  unfold specAt reAt imAt; nlinarith [norm_nonneg (evalAt c (zeta j))]
theorem forth_c : |(forth c j : ℝ) * ε - (reAt c j + imAt c j)| ≤ 256 * ε := by
  have := table_near c (fun k => (k, j)) (B := 1) fun k => by exact_mod_cast hc k
  rwa [Short.sum_casAt, Short.ev_cast, mul_one] at this
theorem re_near : |(re c j : ℝ) * ε / 2 - reAt c j| ≤ 256 * ε := by
  have a := forth_c hc j; have b := forth_c hc (rev j)
  rw [reAt_rev, imAt_rev] at b; rw [re]; push_cast; rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem im_near : |(im c j : ℝ) * ε / 2 - imAt c j| ≤ 256 * ε := by
  have a := forth_c hc j; have b := forth_c hc (rev j)
  rw [reAt_rev, imAt_rev] at b; rw [im]; push_cast; rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem load_near : |(load c j : ℝ) * ε - specAt c j| ≤ 2 ^ 19 * ε := by
  have e := ε_pos; have e' := ε_small
  have a := times_near (re_near hc j) (re_near hc j) (reAt_le hc j) (le_of_near (re_near hc j) (reAt_le hc j))
  have b := times_near (im_near hc j) (im_near hc j) (imAt_le hc j) (le_of_near (im_near hc j) (imAt_le hc j))
  have d := ediv_unit (re c j ^ 2 + im c j ^ 2) (2 ^ 770) (by positivity)
  have t : (load c j : ℝ) = (((re c j ^ 2 + im c j ^ 2) / 2 ^ 770 : ℤ) : ℝ) := by
    rw [load]; exact_mod_cast Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))
  have s : ((re c j ^ 2 + im c j ^ 2 : ℤ) : ℝ) / ((2 ^ 770 : ℤ) : ℝ) * ε = re c j * ε / 2 * (re c j * ε / 2) + im c j * ε / 2 * (im c j * ε / 2) := by
    push_cast; unfold ε; ring
  rw [s] at d
  rw [t, specAt, sq (reAt c j), sq (imAt c j)]
  exact (near_trans d (near_add a b)).trans (by unfold ε; norm_num)

/-! ## One call -/
variable {w : ℕ} {s : Part n} {g : Vec n ℤ} {β : Fin 256 → ℝ}
/-- The premises on one part: the variance of the noise, the true precisions before and after the call, the stored values and the cells. -/
structure Fair (c : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ) (β : Fin 256 → ℝ) : Prop where
  (low : 2 ^ 20 ≤ (w : ℝ) / 25) (high : (w : ℝ) / 25 ≤ 2 ^ 38) (most : ∀ j, β j ≤ 1 / 16) (room : ∀ j, 1 / 2 ^ 26 ≤ β j - specAt c j / (w / 25))
  (near : ∀ j, |(s.2 j : ℝ) * ε - β j| ≤ 2 ^ 65 * ε) (short : ∀ i j, |(poly s.1 i j : ℝ) * ε| ≤ 2 ^ 77) (cells : ∀ i, |g i| ≤ 2 ^ 518)
variable (F : Fair c w s g β) (i : Fin n)
include F
omit hc in
theorem Fair.least : 1 / 2 ^ 26 ≤ β j := by
  have := F.room j; have := F.low
  have : 0 ≤ specAt c j / (w / 25) := div_nonneg (by unfold specAt; positivity) (by linarith)
  linarith
omit hc in
theorem Fair.held : held s j = s.2 j ∧ 1 / 2 ^ 27 ≤ (s.2 j : ℝ) * ε := by
  have a := F.least j; have b := (abs_le.1 (F.near j)).1; have e := ε_small; have e' := ε_pos
  have h : 1 / 2 ^ 27 ≤ (s.2 j : ℝ) * ε := by linarith
  refine ⟨max_eq_left ?_, h⟩
  have : (2 : ℝ) ^ 741 * ε ≤ s.2 j * ε := le_trans (le_of_eq (by unfold ε; norm_num)) h
  exact_mod_cast le_of_mul_le_mul_right this e'
omit hc in
/-- A quotient by the stored precision is near the quotient by the true one. -/
theorem Fair.over {x x' ex B : ℝ} (hx : |x' - x| ≤ ex) (hB : |x| ≤ B) : |x' / (s.2 j * ε) - x / β j| ≤ 2 ^ 27 * ex + B * (2 ^ 118 * ε) := by
  have a := F.least j; have b := (F.held j).2
  have p : 0 < (s.2 j : ℝ) * ε := lt_of_lt_of_le (by positivity) b; have p' : 0 < β j := lt_of_lt_of_le (by positivity) a
  refine (Short.quot_near p p' hx (F.near j) hB).trans (add_le_add ?_ ?_)
  · rw [div_le_iff₀ p]; have : 0 ≤ ex := (abs_nonneg _).trans hx; nlinarith
  · have B0 : 0 ≤ B := (abs_nonneg _).trans hB
    have : 1 / 2 ^ 53 ≤ s.2 j * ε * β j := le_trans (by norm_num) (mul_le_mul b a (by positivity) p.le)
    rw [div_le_iff₀ (mul_pos p p')]; nlinarith [mul_nonneg B0 ε_pos.le]
omit hc in
theorem Fair.quot (k : Fin 256) (e : β k = β j) : |(quot s i k : ℝ) * ε - poly s.1 i k * ε / β j| ≤ 2 ^ 196 * ε ∧ |poly s.1 i k * ε / β j| ≤ 2 ^ 103 := by
  have b := (F.held k).2; have a := F.least j
  have p : 0 < (s.2 k : ℝ) := pos_of_mul_pos_of_le (by linarith [show (0 : ℝ) < 1 / 2 ^ 27 by positivity])
  have d := ediv_unit (poly s.1 i k * 2 ^ 768) (s.2 k) (by exact_mod_cast p)
  have o := F.over k (x := poly s.1 i k * ε) (x' := poly s.1 i k * ε) (ex := 0) (by simp) (F.short i k)
  have t : ((poly s.1 i k * 2 ^ 768 : ℤ) : ℝ) / ((s.2 k : ℤ) : ℝ) * ε = poly s.1 i k * ε / (s.2 k * ε) := by
    rw [mul_div_mul_right _ _ ε_pos.ne']; push_cast; unfold ε; ring
  rw [t] at d; rw [e] at o
  refine ⟨by rw [Leak.quot, (F.held k).1]; exact (near_trans d o).trans (by linarith [ε_pos]), ?_⟩
  rw [abs_div, abs_of_pos (show 0 < β j by linarith [show (0 : ℝ) < 1 / 2 ^ 26 by positivity]), div_le_iff₀ (by linarith [show (0 : ℝ) < 1 / 2 ^ 26 by positivity])]
  linarith [F.short i k]
where pos_of_mul_pos_of_le {x : ℝ} (h : 0 < x * ε) : 0 < x := (pos_iff_pos_of_mul_pos h).2 ε_pos
omit hc in
theorem Fair.spread : 1 / 4 ≤ (w : ℝ) / 25 - specAt c j / β j ∧ (w : ℝ) / 25 - specAt c j / β j ≤ w / 25 := by
  have a := F.least j; have r := F.room j; have l := F.low; have m := F.most j
  have p : 0 < β j := lt_of_lt_of_le (by positivity) a
  have v : (0 : ℝ) < w / 25 := by linarith
  refine ⟨?_, sub_le_self _ (div_nonneg (by unfold specAt; positivity) p.le)⟩
  rw [le_sub_comm, div_le_iff₀ v] at r
  rw [le_sub_comm, div_le_iff₀ p]; nlinarith
theorem Fair.root : |(root c w s j : ℝ) * ε - √(w / 25 - specAt c j / β j)| ≤ 2 ^ 137 * ε ∧ |√(w / 25 - specAt c j / β j)| ≤ √(w / 25) := by
  obtain ⟨lo, hi⟩ := F.spread j
  have e := ε_pos; have b := (F.held j).2
  have p : 0 < (s.2 j : ℝ) := Fair.quot.pos_of_mul_pos_of_le (by linarith [show (0 : ℝ) < 1 / 2 ^ 27 by positivity])
  have d₁ := ndiv_unit (w * 2 ^ 768) 25 (by decide); have d₂ := ndiv_unit (load c j * 2 ^ 768) (s.2 j) (by exact_mod_cast p)
  have t₁ : ((w * 2 ^ 768 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) * ε = w / 25 := by push_cast; unfold ε; ring
  have t₂ : ((load c j * 2 ^ 768 : ℕ) : ℝ) / (s.2 j : ℝ) * ε = load c j * ε / (s.2 j * ε) := by
    rw [mul_div_mul_right _ _ e.ne']; push_cast; unfold ε; ring
  rw [t₁] at d₁; rw [t₂] at d₂
  have o := F.over j (load_near hc j) (B := 2 ^ 16) (by rw [abs_of_nonneg (by unfold specAt; positivity)]; exact specAt_le hc j)
  have A := cut_near _ _ (by linarith) (near_sub d₁ (near_trans d₂ o))
  rw [Leak.root, (F.held j).1]
  generalize w * 2 ^ 768 / 25 - load c j * 2 ^ 768 / s.2 j = a at *
  generalize (w : ℝ) / 25 - specAt c j / β j = ρ at *
  refine ⟨?_, by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hi⟩
  have n₁ := Short.nat_sqrt_near (a * 2 ^ 768) (V := (a * 2 ^ 768 : ℕ)) (e := 0) (Nat.cast_nonneg _) (by simp)
  have n₂ : √((a * 2 ^ 768 : ℕ) : ℝ) * ε = √(a * ε) := by
    rw [show (a : ℝ) * ε = (a * 2 ^ 768 : ℕ) * ε ^ 2 by push_cast; unfold ε; ring, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq e.le]
  have n₃ : |(Nat.sqrt (a * 2 ^ 768) : ℝ) * ε - √(a * ε)| ≤ ε := by
    rw [← n₂, ← sub_mul, abs_mul, abs_of_pos e]; exact mul_le_of_le_one_left e.le (by simpa using n₁)
  have h : 1 / 2 ≤ √ρ := Real.le_sqrt_of_sq_le (by linarith)
  have n₄ : |√(a * ε) - √ρ| ≤ 2 * |a * ε - ρ| := by
    have x := Real.sqrt_nonneg (a * ε)
    have : (a : ℝ) * ε - ρ = (√(a * ε) - √ρ) * (√(a * ε) + √ρ) := by
      have := Real.mul_self_sqrt (show 0 ≤ (a : ℝ) * ε by positivity); have := Real.mul_self_sqrt (show 0 ≤ ρ by linarith); linarith
    rw [this, abs_mul, abs_of_nonneg (show 0 ≤ √(a * ε) + √ρ by linarith)]; nlinarith [abs_nonneg (√(a * ε) - √ρ)]
  exact (near_trans n₃ n₄).trans (by linarith)
/-- The cells in the basis. -/
def cellAt (g : Vec n ℤ) (i : Fin n) : Fin 256 → ℝ := hat fun k => (poly g i k : ℝ) / 2 ^ 512
omit hc in
theorem Fair.noise : |(noise g i j : ℝ) * ε - cellAt g i j| ≤ 2 ^ 11 * ε ∧ |cellAt g i j| ≤ 2 ^ 11 := by
  have B (k) : |(poly g i k : ℝ)| ≤ 2 ^ 518 := by exact_mod_cast F.cells _
  have d := ediv_unit (forth (poly g i) j) (2 ^ 516) (by positivity)
  rw [Int.cast_pow, Int.cast_ofNat] at d
  refine ⟨(near_trans d (forth_near _ B j)).trans (by linarith [ε_pos]), (hat_le (B := 2 ^ 6) (fun k => ?_) j).trans (by norm_num)⟩
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 512 by positivity), div_le_iff₀ (by positivity)]; exact (B k).trans_eq (by norm_num)
omit hc in
theorem Fair.wide : 2 ^ 10 ≤ √((w : ℝ) / 25) ∧ √((w : ℝ) / 25) ≤ 2 ^ 19 :=
  ⟨Real.le_sqrt_of_sq_le (by linarith [F.low]), Real.sqrt_le_iff.2 ⟨by positivity, by linarith [F.high]⟩⟩
variable (sym : ∀ j, β (rev j) = β j)
include sym
/-- The point of the hint in the basis. -/
def pointAt (c : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ) (β : Fin 256 → ℝ) (i : Fin n) (j : Fin 256) : ℝ :=
  reAt c j * (poly s.1 i j * ε / β j) + imAt c j * (poly s.1 i (rev j) * ε / β j) + √(w / 25 - specAt c j / β j) * cellAt g i j
theorem Fair.centre (k : Fin 256) : |(centre c w s g (finProdFinEquiv (i, k)) : ℝ) / 2 ^ 512 - unhat (pointAt c w s g β i) k| ≤ 1 / 2 ^ 510 := by
  have e := ε_pos; have e' := ε_small
  let U (j : Fin 256) : ℤ := (re c j * Leak.quot s i j + im c j * Leak.quot s i (rev j)) / 2 ^ 769 + Leak.root c w s j * Leak.noise g i j / 2 ^ 768
  have one (j) : |(U j : ℝ) * ε - pointAt c w s g β i j| ≤ 2 ^ 206 * ε ∧ |pointAt c w s g β i j| ≤ 2 ^ 113 := by
    obtain ⟨q₁, q₂⟩ := F.quot j i j rfl; obtain ⟨q₃, q₄⟩ := F.quot j i (rev j) (sym j)
    obtain ⟨r₁, r₂⟩ := F.root hc j; obtain ⟨n₁, n₂⟩ := F.noise j i
    have r₃ := r₂.trans F.wide.2
    have a := times_near (re_near hc j) q₁ (reAt_le hc j) (le_of_near q₁ q₂); have b := times_near (im_near hc j) q₃ (imAt_le hc j) (le_of_near q₃ q₄)
    have d := times_near r₁ n₁ r₃ (le_of_near n₁ n₂)
    have d₁ := ediv_unit (re c j * Leak.quot s i j + im c j * Leak.quot s i (rev j)) (2 ^ 769) (by positivity)
    have d₂ := ediv_unit (Leak.root c w s j * Leak.noise g i j) (2 ^ 768) (by positivity)
    have t₁ : ((re c j * Leak.quot s i j + im c j * Leak.quot s i (rev j) : ℤ) : ℝ) / ((2 ^ 769 : ℤ) : ℝ) * ε =
      re c j * ε / 2 * (Leak.quot s i j * ε) + im c j * ε / 2 * (Leak.quot s i (rev j) * ε) := by push_cast; unfold ε; ring
    have t₂ : ((Leak.root c w s j * Leak.noise g i j : ℤ) : ℝ) / ((2 ^ 768 : ℤ) : ℝ) * ε = Leak.root c w s j * ε * (Leak.noise g i j * ε) := by
      push_cast; unfold ε; ring
    rw [t₁] at d₁; rw [t₂] at d₂
    refine ⟨?_, ?_⟩
    · have := near_add (near_trans d₁ (near_add a b)) (near_trans d₂ d)
      simp only [U, pointAt]; rw [Int.cast_add, add_mul]
      exact this.trans (by unfold ε; norm_num)
    · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      simp only [abs_mul]
      have := mul_le_mul (reAt_le hc j) q₂ (abs_nonneg _) (by norm_num); have := mul_le_mul (imAt_le hc j) q₄ (abs_nonneg _) (by norm_num)
      have := mul_le_mul r₃ n₂ (abs_nonneg _) (by norm_num); linarith
  have B (j) : |(U j : ℝ)| ≤ 2 ^ 882 := by
    have := le_of_near (one j).1 (one j).2
    rw [abs_mul, abs_of_pos e] at this
    exact le_of_mul_le_mul_right (this.trans (by rw [show (2 : ℝ) ^ 882 = 2 ^ 114 * 2 ^ 768 by norm_num, mul_assoc, big_ε]; linarith)) e
  have t := table_near U (fun j => (k, j)) B
  have d := ediv_near (home U k) (2 ^ 1028) (by positivity)
  have u := unhat_near (fun j => (one j).1) k
  have m : unhat (fun j => (U j : ℝ) * ε) k = (∑ j, (U j : ℝ) * casAt k j) / 2 ^ 772 := by
    rw [unhat, sum_div]; exact sum_congr rfl fun _ _ => by unfold ε; ring
  have c₀ : Leak.centre c w s g (finProdFinEquiv (i, k)) = home U k / 2 ^ 1028 := by simp only [Leak.centre, flat, divNat_pair, modNat_pair, U]
  rw [c₀]; rw [m] at u
  change |(home U k : ℝ) * ε - ∑ j, (U j : ℝ) * casAt k j| ≤ _ at t
  push_cast at d
  unfold ε at t u
  rw [abs_le] at *; constructor <;> linarith [d.1, d.2, t.1, t.2, u.1, u.2]
/-- The next copy in the basis. -/
def nextAt (c : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ) (β : Fin 256 → ℝ) (i : Fin n) (j : Fin 256) : ℝ := poly s.1 i j * ε -
  (specAt c j * (poly s.1 i j * ε / β j) + √(w / 25 - specAt c j / β j) * (reAt c j * cellAt g i j - imAt c j * cellAt g i (rev j))) / (w / 25)
theorem Fair.next : |(poly (next c w s g).1 i j : ℝ) * ε - nextAt c w s g β i j| ≤ 2 ^ 194 * ε ∧
    |(poly (next c w s g).1 i j : ℝ) * ε| ≤ |(poly s.1 i j : ℝ) * ε| + 2 ^ 13 := by
  have e := ε_pos; have e' := ε_small; have lo := F.low
  have w0 : 0 < w := by have : (0 : ℝ) < w := by linarith
                        exact_mod_cast this
  obtain ⟨q₁, q₂⟩ := F.quot j i j rfl; obtain ⟨r₁, r₂⟩ := F.root hc j; obtain ⟨n₁, n₂⟩ := F.noise j i; obtain ⟨n₃, n₄⟩ := F.noise (rev j) i
  have r₃ := r₂.trans F.wide.2
  let H : ℤ := (re c j * Leak.noise g i j - im c j * Leak.noise g i (rev j)) / 2 ^ 769
  have h₂ : |reAt c j * cellAt g i j - imAt c j * cellAt g i (rev j)| ≤ 2 ^ 20 := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    have := mul_le_mul (reAt_le hc j) n₂ (abs_nonneg _) (by norm_num); have := mul_le_mul (imAt_le hc j) n₄ (abs_nonneg _) (by norm_num); linarith
  have h₁ : |(H : ℝ) * ε - (reAt c j * cellAt g i j - imAt c j * cellAt g i (rev j))| ≤ 2 ^ 22 * ε := by
    have a := times_near (re_near hc j) n₁ (reAt_le hc j) (le_of_near n₁ n₂); have b := times_near (im_near hc j) n₃ (imAt_le hc j) (le_of_near n₃ n₄)
    have d := ediv_unit (re c j * Leak.noise g i j - im c j * Leak.noise g i (rev j)) (2 ^ 769) (by positivity)
    have t : ((re c j * Leak.noise g i j - im c j * Leak.noise g i (rev j) : ℤ) : ℝ) / ((2 ^ 769 : ℤ) : ℝ) * ε =
      re c j * ε / 2 * (Leak.noise g i j * ε) - im c j * ε / 2 * (Leak.noise g i (rev j) * ε) := by push_cast; unfold ε; ring
    rw [t] at d
    exact (near_trans d (near_sub a b)).trans (by unfold ε; norm_num)
  have s0 : 0 ≤ specAt c j := by unfold specAt; positivity
  have a := times_near (load_near hc j) q₁ ((abs_of_nonneg s0).trans_le (specAt_le hc j)) (le_of_near q₁ q₂)
  have b := times_near r₁ h₁ r₃ (le_of_near h₁ h₂)
  let Z : ℤ := (load c j * Leak.quot s i j + Leak.root c w s j * H) * 25 / (max w 1 * 2 ^ 768 : ℕ)
  have d := ediv_unit ((load c j * Leak.quot s i j + Leak.root c w s j * H) * 25) (max w 1 * 2 ^ 768 : ℕ) (by positivity)
  have t : (((load c j * Leak.quot s i j + Leak.root c w s j * H) * 25 : ℤ) : ℝ) / (((max w 1 * 2 ^ 768 : ℕ) : ℤ) : ℝ) * ε =
      (load c j * ε * (Leak.quot s i j * ε) + Leak.root c w s j * ε * (H * ε)) / (w / 25) := by
    rw [max_eq_left w0, div_div_eq_mul_div]; push_cast; rw [← div_div]; unfold ε; ring
  rw [t] at d
  have v : (0 : ℝ) < w / 25 := by linarith
  have o : |(load c j * ε * (Leak.quot s i j * ε) + Leak.root c w s j * ε * (H * ε)) / (w / 25) - (specAt c j * (poly s.1 i j * ε / β j) +
      √(w / 25 - specAt c j / β j) * (reAt c j * cellAt g i j - imAt c j * cellAt g i (rev j))) / (w / 25)| ≤ 2 ^ 193 * ε := by
    rw [← sub_div, abs_div, abs_of_pos v, div_le_iff₀ v]
    exact (near_add a b).trans (le_trans (by unfold ε; norm_num) (mul_le_mul_of_nonneg_left lo (by positivity)))
  have z : |((poly s.1 i j - Z : ℤ) : ℝ) * ε - nextAt c w s g β i j| ≤ 2 ^ 194 * ε := by
    rw [Int.cast_sub, sub_mul, nextAt]
    exact (near_sub (e := 0) (by simp) (near_trans d o)).trans (by linarith)
  have x : |nextAt c w s g β i j| ≤ |(poly s.1 i j : ℝ) * ε| + 2 ^ 10 := by
    have p : 0 < β j := lt_of_lt_of_le (by positivity) (F.least j)
    have k : nextAt c w s g β i j = poly s.1 i j * ε * (1 - specAt c j / (w / 25) / β j) -
        √(w / 25 - specAt c j / β j) * (reAt c j * cellAt g i j - imAt c j * cellAt g i (rev j)) / (w / 25) := by unfold nextAt; ring
    have f₀ : 0 ≤ specAt c j / (w / 25) / β j := by positivity
    have f₁ : specAt c j / (w / 25) / β j ≤ 1 := by rw [div_le_one p]; linarith [F.room j, show (0 : ℝ) < 1 / 2 ^ 26 by positivity]
    rw [k]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [abs_div, abs_of_pos v, div_le_iff₀ v, abs_mul]
      have := mul_le_mul r₂ h₂ (abs_nonneg _) (Real.sqrt_nonneg _); have := Real.mul_self_sqrt v.le; have := F.wide.1
      nlinarith
  have y := le_of_near z x
  have idle : clip (poly s.1 i j - Z) = poly s.1 i j - Z := by
    have : |((poly s.1 i j - Z : ℤ) : ℝ)| ≤ 2 ^ 848 := by
      rw [abs_mul, abs_of_pos e] at y
      refine le_of_mul_le_mul_right (y.trans ?_) e
      rw [show (2 : ℝ) ^ 848 = 2 ^ 80 * 2 ^ 768 by norm_num, mul_assoc, big_ε]; linarith [F.short i j]
    have : |poly s.1 i j - Z| ≤ 2 ^ 848 := by exact_mod_cast this
    rw [abs_le] at this
    rw [clip, min_eq_left this.2, max_eq_right this.1]
  have c₀ : poly (Leak.next c w s g).1 i j = clip (poly s.1 i j - Z) := by simp only [Leak.next, poly, flat, divNat_pair, modNat_pair, Z, H]
  rw [c₀, idle]
  exact ⟨z, y.trans (by linarith)⟩
omit sym in
theorem Fair.spent {E : ℝ} (h : |(s.2 j : ℝ) * ε - β j| ≤ E) : |((Leak.next c w s g).2 j : ℝ) * ε - (β j - specAt c j / (w / 25))| ≤ E + 2 * ε := by
  have e := ε_pos; have lo := F.low
  have w0 : 0 < w := by have : (0 : ℝ) < w := by linarith
                        exact_mod_cast this
  have v : (0 : ℝ) < w / 25 := by linarith
  have d := ndiv_unit (load c j * 25) (max w 1) (by omega)
  have t : ((load c j * 25 : ℕ) : ℝ) / ((max w 1 : ℕ) : ℝ) * ε = load c j * ε / (w / 25) := by rw [max_eq_left w0]; push_cast; field_simp
  rw [t] at d
  have o : |load c j * ε / (w / 25) - specAt c j / (w / 25)| ≤ ε := by
    rw [← sub_div, abs_div, abs_of_pos v, div_le_iff₀ v]; exact (load_near hc j).trans (by nlinarith)
  exact cut_near _ _ (le_trans (by positivity) (F.room j)) ((near_sub h (near_trans d o)).trans (by linarith))
end Cost.Leak
