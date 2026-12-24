import MoulinCores.Proof.Rate.Place
import MoulinCores.Proof.Rate.Formed
import MoulinCores.Proof.Table.Moments

/-! # How often the format fails inside the window -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

/-! ## Tilts of one coordinate -/
def only (c : ℝ≥0∞) (θ : ℝ) : Tilt := ⟨![c, 0, 0], ![θ, 0, 0]⟩
theorem only_at (c θ y) : (only c θ).at y = c * .ofReal (Real.exp (θ * y)) := by simp [only, Tilt.at, Fin.sum_univ_three]
theorem only_mass (c θ w) : (only c θ).mass w = c * .ofReal (Real.exp (θ ^ 2 * w ^ 2 / 2)) := by
  simp [only, Tilt.mass, Fin.sum_univ_three]
theorem none_at {n : ℕ} (y : Fin n → ℝ) : ∏ j, (only 1 0).at (y j) = 1 := by simp [only_at]
theorem none_mass {n : ℕ} (w : ℝ) : ∏ _j : Fin n, (only 1 0).mass w = 1 := by simp [only_mass]
theorem one_at {n : ℕ} (i : Fin n) (c θ) (y : Fin n → ℝ) :
    ∏ j, (if j = i then only c θ else only 1 0).at (y j) = c * .ofReal (Real.exp (θ * y i)) := by
  rw [prod_eq_single i (fun j _ h => by simp [h, only_at]) (by simp), if_pos rfl, only_at]
theorem one_mass {n : ℕ} (i : Fin n) (c θ w) :
    ∏ j, (if j = i then only c θ else only 1 0).mass w = c * .ofReal (Real.exp (θ ^ 2 * w ^ 2 / 2)) := by
  rw [prod_eq_single i (fun j _ h => by simp [h, only_mass]) (by simp), if_pos rfl, only_mass]
theorem ind_le_exp {a y u θ : ℝ} : ind (a ≤ θ * y) ≤ .ofReal (Real.exp (θ * u - a)) * .ofReal (Real.exp (θ * (y - u))) := by
  by_cases c : a ≤ θ * y
  · rw [ind_pos c, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith))
  · rw [ind_neg c]; exact zero_le
theorem exp_mul_exp (a b : ℝ) : ENNReal.ofReal (Real.exp a) * .ofReal (Real.exp b) = .ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

section Tails
variable {π : Plan p} {A : Mat} (ok : p.Ok) (hT : #π.honest = p.T) (u : Vec 5 ℝ) (hA : Fine A) (h1 : 55000 ≤ √p.T * p.dev.1)
  (m : Vec 6 Fq)
include ok hT hA h1
theorem tail_first (o : ∀ i, |π.offset u i| ≤ 13) (i) (θ a : ℝ) : mean (given (π.response u) (image A · = m)) (fun Z => ind (a ≤ θ * Z.1 i)) ≤
    .ofReal (1 + bits 90) * .ofReal (Real.exp (θ ^ 2 * (p.T * p.dev.1 ^ 2 + 9 * stepSize p.k ^ 2) / 2 - (a - |θ| * 13))) := by
  have near : θ * π.offset u i ≤ |θ| * 13 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (o i) (abs_nonneg _)))
  refine (tilted p π u A m _ (fun x _ j => if j = i then only (.ofReal (Real.exp (θ * (stepSize p.k * x i + π.offset u i) - a))) θ else only 1 0)
    (fun _ _ _ => only 1 0) ok hT hA h1 fun x b Z => ?_).trans (mul_le_mul_right ?_ _)
  · rw [one_at, none_at, mul_one]; exact ind_le_exp
  simp only [one_mass, none_mass, mul_one, mean_const, exp_mul_exp]
  have e (x : ℤ) : ENNReal.ofReal (Real.exp (θ * (stepSize p.k * x + π.offset u i) - a + θ ^ 2 * (√p.T * p.dev.1) ^ 2 / 2)) =
      .ofReal (Real.exp (θ ^ 2 * (p.T * p.dev.1 ^ 2) / 2 - a + θ * π.offset u i)) * .ofReal (Real.exp (θ * stepSize p.k * x)) := by
    rw [exp_mul_exp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; congr 2; ring
  simp only [e]
  rw [mean_mul, table, mean_each_coord (fun _ => entry) i fun x => .ofReal (Real.exp (θ * stepSize p.k * x))]
  refine (mul_le_mul_right (entry_mgf _) _).trans ?_
  rw [exp_mul_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
theorem tail_second (i) (θ a : ℝ) : mean (given (π.response u) (image A · = m)) (fun Z => ind (a ≤ θ * Z.2 i)) ≤
    .ofReal (1 + bits 90) * .ofReal (Real.exp (θ ^ 2 * (p.T * p.dev.2 ^ 2) / 2 - a)) := by
  refine (tilted p π u A m _ (fun _ _ _ => only 1 0) (fun _ b j => if j = i then only (.ofReal (Real.exp (θ * b i - a))) θ else only 1 0)
    ok hT hA h1 fun x b Z => ?_).trans (mul_le_mul_right ?_ _)
  · rw [one_at, none_at, one_mul]; exact ind_le_exp
  simp only [one_mass, none_mass, one_mul, mean_const, exp_mul_exp]
  have e (x : ℤ) : ENNReal.ofReal (Real.exp (θ * x - a + θ ^ 2 * 250 ^ 2 / 2)) =
      .ofReal (Real.exp (θ ^ 2 * 250 ^ 2 / 2 - a)) * .ofReal (Real.exp (θ * x)) := by
    rw [exp_mul_exp]; congr 2; ring
  simp only [e]
  rw [mean_mul, mean_each_coord (fun _ => gauss (wideShare p)) i fun x => .ofReal (Real.exp (θ * x))]
  refine (mul_le_mul_right (mgf_le (by linarith [wideShare_ge ok]) _) _).trans_eq ?_
  rw [exp_mul_exp, wideShare_sq ok]; congr 2; ring
theorem tail_hints (l : ℝ≥0∞) (δ : Vec 6 ℤ) {ψ : Vec 6 Fq} (hψ : ∀ i, p.Inside i (ψ i)) :
    mean (given (π.response u) (image A · = m))
      (fun Z => ∏ i, (1 + l * ind (Upper (δ i) (Z.2 i) (ψ i)) + l * ind (Lower (δ i) (Z.2 i) (ψ i)))) ≤
    .ofReal (1 + bits 90) * mean (each _ fun _ => gauss (wideShare p)) fun b : Vec 6 ℤ => ∏ i, (placeTilt l (δ i - b i) (ψ i)).mass 250 := by
  refine (tilted p π u A m _ (fun _ _ _ => only 1 0) (fun _ b i => placeTilt l (δ i - b i) (ψ i))
    ok hT hA h1 fun x b Z => ?_).trans (mul_le_mul_right (le_of_eq ?_) _)
  · rw [none_at, one_mul]
    refine prod_le_prod' fun i _ => placeTilt_at l _ _ (hψ i) (fun c => ?_) fun c => ?_
    · have : (16 * δ i + (ψ i).val - 15 : ℝ) ≤ 16 * Z.2 i := by exact_mod_cast c
      linarith
    · have : (q - 16 - (ψ i).val - 16 * δ i : ℝ) ≤ -16 * Z.2 i := by exact_mod_cast c
      linarith
  · simp only [none_mass, one_mul, mean_const]
end Tails

/-! ## The events that cover a failure -/
theorem many_le {n : ℕ} {l : ℝ} (hl : 0 < l) (P P' : Fin n → Prop) :
    ind (55 < #{i | P i ∨ P' i}) ≤ .ofReal (1 / (1 + l) ^ 56) * ∏ i, (1 + .ofReal l * ind (P i) + .ofReal l * ind (P' i)) := by
  by_cases c : 55 < #{i | P i ∨ P' i}
  swap; · rw [ind_neg c]; exact zero_le
  have a : ENNReal.ofReal (1 + l) ^ 56 ≤ ∏ i, (1 + .ofReal l * ind (P i) + .ofReal l * ind (P' i)) :=
    calc _ ≤ ENNReal.ofReal (1 + l) ^ #{i | P i ∨ P' i} := pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 (by linarith)) c
      _ = ∏ i, if P i ∨ P' i then ENNReal.ofReal (1 + l) else 1 := by rw [prod_ite, prod_const, prod_const_one, mul_one]
      _ ≤ _ := prod_le_prod' fun i _ => by
        rw [ENNReal.ofReal_add zero_le_one hl.le, ENNReal.ofReal_one]
        split_ifs with h
        · rcases h with h | h
          · rw [ind_pos h, mul_one]; exact le_self_add
          · rw [ind_pos h, mul_one, add_right_comm]; exact le_self_add
        · rw [add_assoc]; exact le_self_add
  refine le_trans (le_of_eq ?_) (mul_le_mul_right a _)
  rw [ind_pos c, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
    ENNReal.ofReal_one]
theorem large_le {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (a : ℤ) (y : Fin n → ℤ) :
    ind (∃ i, a ≤ |y i|) ≤ ∑ i, (ind (θ * a ≤ θ * y i) + ind (θ * a ≤ -θ * y i)) := by
  by_cases c : ∃ i, a ≤ |y i|
  swap; · rw [ind_neg c]; exact zero_le
  obtain ⟨i, hi⟩ := id c
  refine le_trans ?_ (single_le_sum (f := fun i => ind (θ * a ≤ θ * y i) + ind (θ * a ≤ -θ * y i)) (fun _ _ => zero_le) (mem_univ i))
  rw [ind_pos c]
  rcases le_abs.1 hi with h | h
  · have : (a : ℝ) ≤ y i := by exact_mod_cast h
    rw [ind_pos (mul_le_mul_of_nonneg_left this hθ.le)]; exact le_self_add
  · have : (a : ℝ) ≤ -y i := by exact_mod_cast h
    rw [ind_pos (p := θ * a ≤ -θ * y i) (by nlinarith)]; exact le_add_self

/-! ## The numbers of the two rows -/
theorem exp_le_inv (n : ℕ) {f x c : ℝ} (hf : 0 ≤ f) (hx : x ≤ -(n + f)) (hc : 0 < c)
    (h : c ≤ 2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720)) : Real.exp x ≤ 1 / c := by
  have a := Real.sum_le_exp_of_nonneg hf 7
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at a
  norm_num at a
  have b : (2.7182818283 : ℝ) ^ n ≤ Real.exp n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  refine (Real.exp_le_exp.2 hx).trans ?_
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le hc (h.trans ?_)
  rw [Real.exp_add]
  exact mul_le_mul b (by linarith) (by positivity) (Real.exp_pos _).le
theorem bits_90 : bits 90 ≤ 1 / 10 ^ 9 := by
  have e : bits 90 = 1 / 2 ^ 90 := by exact_mod_cast bits_nat 90
  rw [e]; norm_num
/-- Slopes and a bound on `y'` at which the long responses stay under `longTerm`. -/
theorem row_numbers (ok : p.Ok) (h : Rows p) : 55000 ≤ √p.T * p.dev.1 ∧ ∃ (θ θ' : ℝ) (B : ℤ), 0 < θ ∧ 0 < θ' ∧ p.cellError + 2 * 200704 + 2 * B ≤ 2 * 261888 ∧
    (1 + bits 90) * (2560 * Real.exp (θ ^ 2 * (p.T * p.dev.1 ^ 2 + 9 * stepSize p.k ^ 2) / 2 - (θ * (524092 : ℤ) - θ * 13)) +
      3072 * Real.exp (θ' ^ 2 * (p.T * p.dev.2 ^ 2) / 2 - θ' * B)) ≤ longTerm p := by
  obtain ⟨lo, hi, hi'⟩ := priced_sq ok h.1
  obtain ⟨⟨r, r₂, -, -⟩, row⟩ := h
  have b := bits_90
  have b0 := (Sums.bits_pos 90).le
  have first (h : 55000 ^ 2 ≤ p.T * p.dev.1 ^ 2) : 55000 ≤ √p.T * p.dev.1 :=
    pow_le_pow_left₀_sq (mul_nonneg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ok.widths.1))
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact h)
  have sq (x : ℝ) (hx : 0 ≤ x) : √x ^ 2 = x := Real.sq_sqrt hx
  rcases row with ⟨T, f, k⟩ | ⟨T, f, k⟩
  · have s : p.sure = 9 := by simp [Profile.sure, T, f]
    simp only [deviation, s, k] at lo hi hi'
    rw [sq _ (by unfold smoothing; positivity)] at lo hi
    rw [sq _ (by positivity)] at hi'
    norm_num [smoothing, stepSize, q] at lo hi hi'
    refine ⟨first (by rw [T]; push_cast; linarith), 45235 / 10 ^ 9, 8 / 1000, 22000, by norm_num, by norm_num,
      by simp only [Profile.cellError, r, r₂, T, q]; norm_num, ?_⟩
    have e1 := exp_le_inv 11 (f := 0.852) (c := 140300) (x := (45235 / 10 ^ 9) ^ 2 * (p.T * p.dev.1 ^ 2 + 9 * stepSize p.k ^ 2) / 2 -
      (45235 / 10 ^ 9 * (524092 : ℤ) - 45235 / 10 ^ 9 * 13)) (by norm_num) (by rw [T, k]; norm_num [stepSize, q]; linarith) (by norm_num) (by norm_num)
    have e2 := exp_le_inv 24 (f := 0) (c := 10 ^ 10) (x := (8 / 1000) ^ 2 * (p.T * p.dev.2 ^ 2) / 2 - 8 / 1000 * (22000 : ℤ))
      le_rfl (by rw [T]; norm_num; linarith) (by norm_num) (by norm_num)
    refine (mul_le_mul (add_le_add_right b 1) (add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num))
      (mul_le_mul_of_nonneg_left e2 (by norm_num))) (by positivity) (by norm_num)).trans ?_
    rw [longTerm, if_pos T]; norm_num
  · have s : p.sure = 1 := by simp [Profile.sure, T, f]
    simp only [deviation, s, k] at lo hi hi'
    rw [sq _ (by unfold smoothing; positivity)] at lo hi
    rw [sq _ (by positivity)] at hi'
    norm_num [smoothing, stepSize, q] at lo hi hi'
    refine ⟨first (by rw [T]; push_cast; linarith), 38533 / 10 ^ 9, 1624 / 10 ^ 6, 30400, by norm_num, by norm_num,
      by simp only [Profile.cellError, r, r₂, T, q]; norm_num, ?_⟩
    have e1 := exp_le_inv 10 (f := 0.0955) (c := 24220) (x := (38533 / 10 ^ 9) ^ 2 * (p.T * p.dev.1 ^ 2 + 9 * stepSize p.k ^ 2) / 2 -
      (38533 / 10 ^ 9 * (524092 : ℤ) - 38533 / 10 ^ 9 * 13)) (by norm_num) (by rw [T, k]; norm_num [stepSize, q]; linarith) (by norm_num) (by norm_num)
    have e2 := exp_le_inv 24 (f := 0) (c := 10 ^ 10) (x := (1624 / 10 ^ 6) ^ 2 * (p.T * p.dev.2 ^ 2) / 2 - 1624 / 10 ^ 6 * (30400 : ℤ))
      le_rfl (by rw [T]; norm_num; linarith) (by norm_num) (by norm_num)
    refine (mul_le_mul (add_le_add_right b 1) (add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num))
      (mul_le_mul_of_nonneg_left e2 (by norm_num))) (by positivity) (by norm_num)).trans ?_
    rw [longTerm, if_neg (by omega)]; norm_num

/-! ## The bound -/
theorem ind_every {n : ℕ} (P : Fin n → Prop) : ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases c : ∀ i, P i
  · simp [c]
  · obtain ⟨i, hi⟩ := not_forall.1 c
    rw [ind_neg c, prod_eq_zero (mem_univ i) (ind_neg hi)]
theorem mean_places {n : ℕ} {α β : Type} [Fintype α] [Nonempty α] (ν : PMF β) (P : Fin n → α → Prop) (h : Fin n → α → β → ℝ≥0∞) :
    mean (unif (Fin n → α)) (fun ψ => ind (∀ i, P i (ψ i)) * mean (each n fun _ => ν) fun b => ∏ i, h i (ψ i) (b i)) =
      ∏ i, mean (unif α) fun a => mean ν fun b => ind (P i a) * h i a b := by
  rw [unif_pi, ← mean_each_prod]
  refine congrArg _ (funext fun ψ => ?_)
  rw [mean_each_prod (fun _ => ν) fun i b => h i (ψ i) b, ind_every, ← prod_mul_distrib]
  simp only [mean_mul]
theorem mean_all {n : ℕ} {α : Type} [Fintype α] [Nonempty α] (P : Fin n → α → Prop) :
    mean (unif (Fin n → α)) (fun ψ => ind (∀ i, P i (ψ i))) = ∏ i, mean (unif α) fun a => ind (P i a) := by
  rw [unif_pi, ← mean_each_prod]
  simp only [ind_every]
theorem prod_exp {n : ℕ} (a : Fin n → ℝ≥0∞) (x : Fin n → ℝ) :
    ∏ i, a i * .ofReal (Real.exp (x i)) = (∏ i, a i) * .ofReal (Real.exp (∑ i, x i)) := by
  rw [prod_mul_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
theorem sum_twice {n : ℕ} {f g : Fin n → ℝ≥0∞} {K x : ℝ} (hK : 0 ≤ K) (hf : ∀ i, f i ≤ .ofReal K * .ofReal (Real.exp x))
    (hg : ∀ i, g i ≤ .ofReal K * .ofReal (Real.exp x)) : ∑ i, (f i + g i) ≤ .ofReal (K * (2 * n * Real.exp x)) := by
  refine (sum_le_sum fun i _ => add_le_add (hf i) (hg i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

theorem fails_at {π : Plan p} {u : Vec 5 ℝ} {k : Public} {c : Chal} {w : High} {e ψ : Vec 6 Fq} (ok : p.Ok) (rows : Rows p) (hT : #π.honest = p.T)
    (o : ∀ i, |π.offset u i| ≤ 13) (hA : Fine k.1.2) (hc : Fit c) (he : 2 * size (centred (e + 261888)) ≤ p.cellError) (hψ : ∀ i, p.Inside i (ψ i)) :
    mean (given (π.response u) (image k.1.2 · = e + (fun i => (ψ i - (ditherOf w 0 ψ).modq i) * 16⁻¹) + scale c k.2))
      (fun Z => ind ¬ Formed k c w (modq Z.1)) ≤ .ofReal (longTerm p) + .ofReal (1 / (1 + hintTilt p) ^ 56) * (.ofReal (1 + bits 90) *
      mean (each _ fun _ => gauss (wideShare p)) fun b : Vec 6 ℤ =>
        ∏ i, (placeTilt (.ofReal (hintTilt p)) (before k.2 c e i - b i) (ψ i)).mass 250) := by
  obtain ⟨h1, θ, θ', B, p1, p2, room, numbers⟩ := row_numbers ok rows
  have K : 0 ≤ 1 + bits 90 := by linarith [Sums.bits_pos 90]
  generalize hm : e + (fun i => (ψ i - (ditherOf w 0 ψ).modq i) * 16⁻¹) + scale c k.2 = m
  have cover (Z) (hZ : Z ∈ (given (π.response u) (image k.1.2 · = m)).support) : ind (¬ Formed k c w (modq Z.1)) ≤
      (ind (∃ i, 524092 ≤ |Z.1 i|) + ind (∃ i, B ≤ |Z.2 i|)) +
        ind (55 < #{i | Upper (before k.2 c e i) (Z.2 i) (ψ i) ∨ Lower (before k.2 c e i) (Z.2 i) (ψ i)}) := by
    refine (ind_mono fun n => ?_).trans ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _))
    by_contra a
    simp only [not_or, not_exists, not_le, not_lt] at a
    refine n (formed ((given_passes (coset_pos ok hT u hA h1 m) hZ).trans hm.symm) a.1.1 (fun i => ?_) a.2)
    have := error_le hc k.2 e he i
    have := a.1.2 i
    have := abs_sub (before k.2 c e i) (Z.2 i)
    omega
  refine (mean_mono _ cover).trans ?_
  rw [mean_add, mean_add]
  refine add_le_add ?_ ?_
  · refine (add_le_add (mean_mono _ fun Z _ => large_le p1 524092 Z.1) (mean_mono _ fun Z _ => large_le p2 B Z.2)).trans ?_
    rw [mean_sum, mean_sum]
    simp only [mean_add]
    refine (add_le_add (sum_twice K (fun i => tail_first ok hT u hA h1 m o i θ _) fun i => (tail_first ok hT u hA h1 m o i (-θ) _).trans_eq
      (by rw [neg_sq, abs_neg])) (sum_twice K (fun i => tail_second ok hT u hA h1 m i θ' _) fun i =>
        (tail_second ok hT u hA h1 m i (-θ') _).trans_eq (by rw [neg_sq]))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) numbers)
    rw [abs_of_pos p1]
    norm_num
  · refine (mean_mono _ fun Z _ => many_le (hintTilt_pos p) _ _).trans ?_
    rw [mean_mul]
    exact mul_le_mul_right (tail_hints ok hT u hA h1 m _ _ hψ) _

theorem formatFails : FormatFails := by
  intro p π u k c w e ok rows hT o hA hc he
  have l := hintTilt_pos p
  have long : 0 ≤ longTerm p := by unfold longTerm; split_ifs <;> norm_num
  have b0 := Sums.bits_pos 90
  have b1 : bits 90 ≤ bits 80 := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [failing, mul_min, le_min_iff]
  refine ⟨?_, ?_⟩
  · rw [windowShare, ← mean_mul_const]
    exact mean_mono _ fun ψ _ => mul_le_mul_right (mean_ind_le_one _ _) _
  refine (mean_mono _ (g' := fun ψ => ind (∀ i, p.Inside i (ψ i)) * .ofReal (longTerm p) +
    .ofReal (1 / (1 + hintTilt p) ^ 56) * .ofReal (1 + bits 90) * (ind (∀ i, p.Inside i (ψ i)) *
      mean (each _ fun _ => gauss (wideShare p)) fun b : Vec 6 ℤ =>
        ∏ i, (placeTilt (.ofReal (hintTilt p)) (before k.2 c e i - b i) (ψ i)).mass 250)) fun ψ _ => ?_).trans ?_
  · by_cases hψ : ∀ i, p.Inside i (ψ i)
    · simp only [ind_pos hψ, one_mul, mul_assoc]
      exact fails_at ok rows hT o hA hc he hψ
    · simp only [ind_neg hψ, zero_mul, zero_le]
  rw [mean_add, mean_mul_const, mean_mul, mean_places (gauss (wideShare p)) p.Inside fun i a (b : ℤ) =>
    (placeTilt (.ofReal (hintTilt p)) (before k.2 c e i - b) a).mass 250]
  have hints := (prod_le_prod' fun i (_ : i ∈ univ) => place_mean ok rows.1 i (before k.2 c e i)).trans_eq (prod_exp _ _)
  have share : windowShare p = ∏ i, placeShare p i := mean_all p.Inside
  refine (add_le_add le_rfl (mul_le_mul_right hints _)).trans ?_
  rw [← share, mul_left_comm, ← windowShare, ← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add long (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  rw [show centred (e + 261888) + scale c (low k.2) = before k.2 c e from rfl]
  generalize Real.exp_pos (∑ i, load p (before k.2 c e i)) = hx
  generalize Real.exp (∑ i, load p (before k.2 c e i)) = x at hx
  rw [one_div_mul_eq_div, div_mul_eq_mul_div]
  gcongr

end MoulinCores.Rate
