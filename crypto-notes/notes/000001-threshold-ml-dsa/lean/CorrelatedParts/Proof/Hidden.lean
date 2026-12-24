import CorrelatedParts.Proof.Split
import Common.Ladder.Proof.Convolve
import Common.Tools.GaussMass
/-! # Lemma 1, for one coefficient and for vectors -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical Common Common.Gauss Finset Real
open scoped ENNReal
variable {N : ℕ} {H : Finset (Fin N)} {κ v : ℝ}

/-- The ratio that one step of Poisson summation costs. -/
def step (α : ℝ) : ℝ≥0∞ := .ofReal ((1 + delta α) / (1 - delta α))
/-- Both orders at the factor `k`. -/
def Both {β : Type} (k : ℝ≥0∞) (p p' : PMF β) : Prop := RatioLe k p p' ∧ RatioLe k p' p
theorem Both.mono {β : Type} {k k' : ℝ≥0∞} {p p' : PMF β} (h : Both k p p') (l : k ≤ k') : Both k' p p' := ⟨h.1.mono l, h.2.mono l⟩
theorem conv_band {a b c α : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℤ) (h2 : c ^ 2 = a ^ 2 + k ^ 2 * b ^ 2) (hα : 0 < α)
    (hδ : delta α < 1) (hw : α * c ≤ a * b) (u w : ℝ) :
    Both (step α) (conv (gauss a u) ((gauss b w).map (k * ·))) (gauss c (u + k * w)) := by
  have hw' : α ≤ a * b / c := (le_div_iff₀ hc).2 hw
  have hw0 : 0 < a * b / c := by positivity
  have hq : 0 < 1 - delta α := by linarith
  have := ratioLe_of_band (K := theta c (u + k * w) / (theta a u * theta b w))
    (div_pos (theta_pos hc _) (mul_pos (theta_pos ha _) (theta_pos hb _))) (by positivity)
    (fun z : ℤ => theta_mem hα hw' (w + k * b ^ 2 * (z - u - k * w) / c ^ 2)) (conv_gauss_apply ha hb hc k h2 (by field_simp) u w)
  rwa [mul_div_mul_left _ _ (by positivity)] at this
theorem total_band {α : ℝ} (hv : 0 < v) (hα : 0 < α) (hδ : delta α < 1) (hw : α ^ 2 ≤ v / 2) :
    ∀ n : ℕ, Both (step α ^ n) (total (gauss √v) (n + 1)) (gauss √((n + 1 : ℕ) * v))
  | 0 => by
    have : total (gauss √v) 1 = gauss √v := ext_mean fun g => by simp [total, conv]
    simp only [zero_add, this, Nat.cast_one, one_mul, pow_zero]
    exact ⟨.refl _, .refl _⟩
  | n + 1 => by
    have ih := total_band hv hα hδ hw n
    have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have one := conv_band (a := √v) (b := √((n + 1 : ℕ) * v)) (c := √((n + 1 + 1 : ℕ) * v)) (by positivity) (by positivity) (by positivity) 1
      (by rw [sq_sqrt, sq_sqrt, sq_sqrt] <;> first | positivity | (push_cast; ring)) hα hδ (by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, mul_pow, sq_sqrt, sq_sqrt, sq_sqrt] <;> first | positivity | skip
        push_cast at n0 ⊢
        have : α ^ 2 * (n + 1 + 1) ≤ v * (n + 1) := by nlinarith [sq_nonneg α]
        nlinarith) 0 0
    simp only [one_mul, Int.cast_one, show (fun x : ℤ => x) = id from rfl, PMF.map_id, add_zero] at one
    rw [total, pow_succ]
    exact ⟨by simpa using ((RatioLe.refl _).conv ih.1).trans one.1, by simpa [mul_comm] using one.2.trans ((RatioLe.refl _).conv ih.2)⟩
theorem narrowed_pos (f : ℕ) (hκ : 0 < κ) (hv : 0 < v) : 0 < narrowed f κ v := by unfold narrowed; positivity
theorem spread_pos {h : ℕ} (f : ℕ) (h0 : 0 < h) (hκ : 0 < κ) (hv : 0 < v) : 0 < spread h f κ v := by
  have := narrowed_pos f hκ hv; unfold spread; positivity
theorem least_pos (N : ℕ) (hκ : 0 < κ) (hv : 0 < v) : 0 < least N κ v := lt_min (by positivity) (by positivity)
/-- The common value given the known parts. -/
def post (H : Finset (Fin N)) (κ v : ℝ) (y : Fin N → ℤ) : PMF ℤ := gauss √(narrowed #Hᶜ κ v) (narrowed #Hᶜ κ v / v * ∑ j ∈ Hᶜ, (y j : ℝ))
theorem posterior (hκ : 0 < κ) (hv : 0 < v) (y : Fin N → ℤ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ g : ℤ, gauss √κ 0 g * ∏ j ∈ Hᶜ, gauss √v 0 (y j - g) = c * post H κ v y g := by
  have n0 := narrowed_pos #Hᶜ hκ hv
  have s {x : ℝ} (h : 0 < x) : √x ≠ 0 := (sqrt_pos.2 h).ne'
  set μ := narrowed #Hᶜ κ v / v * ∑ j ∈ Hᶜ, (y j : ℝ)
  have t1 := theta_pos' (s hκ) 0; have t2 := theta_pos' (s hv) 0; have t3 := theta_pos' (s n0) μ
  refine ⟨.ofReal (exp (μ ^ 2 / (2 * narrowed #Hᶜ κ v) - ∑ j ∈ Hᶜ, (y j : ℝ) ^ 2 / (2 * v)) * theta √(narrowed #Hᶜ κ v) μ /
    (theta √κ 0 * theta √v 0 ^ #Hᶜ)), (ENNReal.ofReal_pos.2 (by positivity)).ne', fun g => ?_⟩
  rw [show post H κ v y = gauss _ μ from rfl]
  simp only [gauss_apply (s hκ), gauss_apply (s hv), gauss_apply (s n0)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (div_pos (rho_pos _ _) t2).le, ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) t1).le,
    ← ENNReal.ofReal_mul (by positivity), prod_div_distrib, prod_const, div_mul_div_comm]
  congr 1
  have e : rho √κ (g - 0) * ∏ j ∈ Hᶜ, rho √v ((y j - g : ℤ) - 0) =
      exp (μ ^ 2 / (2 * narrowed #Hᶜ κ v) - ∑ j ∈ Hᶜ, (y j : ℝ) ^ 2 / (2 * v)) * rho √(narrowed #Hᶜ κ v) (g - μ) := by
    simp only [rho, ← exp_sum, ← exp_add, sq_sqrt hκ.le, sq_sqrt hv.le, sq_sqrt n0.le]
    congr 1
    have a : ∑ j ∈ Hᶜ, -(((y j - g : ℤ) : ℝ) - 0) ^ 2 / (2 * v) =
        -∑ j ∈ Hᶜ, (y j : ℝ) ^ 2 / (2 * v) + g * (∑ j ∈ Hᶜ, (y j : ℝ)) / v - #Hᶜ * g ^ 2 / (2 * v) := by
      rw [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib, mul_div_assoc, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by push_cast; field_simp; ring
    have b : (1 / κ + #Hᶜ / v) * narrowed #Hᶜ κ v = 1 := mul_inv_cancel₀ (by positivity)
    rw [a]
    simp only [μ]
    generalize narrowed #Hᶜ κ v = k at *
    generalize ∑ j ∈ Hᶜ, (y j : ℝ) = S
    generalize ∑ j ∈ Hᶜ, (y j : ℝ) ^ 2 / (2 * v) = T
    have c : (1 / κ + #Hᶜ / v) = 1 / k := by rw [eq_div_iff n0.ne']; exact b
    have d : -((g : ℝ) - 0) ^ 2 / (2 * κ) - #Hᶜ * g ^ 2 / (2 * v) = -(g ^ 2 / 2) * (1 / κ + #Hᶜ / v) := by field_simp; ring
    rw [c] at d
    have e : (k / v * S) ^ 2 / (2 * k) - T + -(g - k / v * S) ^ 2 / (2 * k) = -T + g * S / v - g ^ 2 / 2 * (1 / k) := by field_simp; ring
    linarith
  rw [e]; field_simp
theorem hidden_gauss (hκ : 0 < κ) (hv : 0 < v) (y : Fin N → ℤ) :
    hidden (gauss √κ) (gauss √v) H y = conv (total (gauss √v) #H) ((post H κ v y).map (#H • ·)) :=
  let ⟨_, c0, hc⟩ := posterior (H := H) hκ hv y; hidden_eq c0 hc
/-- Lemma 1 at the factor of `h` steps, at each width `α` with `α² ≤ w`. -/
theorem hidden_band {α : ℝ} (ne : H.Nonempty) (hκ : 0 < κ) (hv : 0 < v) (hα : 0 < α) (hδ : delta α < 1) (hw : α ^ 2 ≤ least N κ v) (y : Fin N → ℤ) :
    Both (step α ^ #H) (hidden (gauss √κ) (gauss √v) H y) (gauss √(spread #H #Hᶜ κ v) (centre H κ v y)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 ne).ne'
  have cn : ((#H : ℕ) : ℝ) + (#Hᶜ : ℕ) = N := by exact_mod_cast (card_add_card_compl H).trans (Fintype.card_fin N)
  have n0 := narrowed_pos #Hᶜ hκ hv
  have h0 : (0 : ℝ) < #H := by rw [hn]; positivity
  have s0 := spread_pos #Hᶜ (card_pos.2 ne) hκ hv
  have a := total_band hv hα hδ (hw.trans (min_le_left ..)) n
  have b := conv_band (a := √(#H * v)) (b := √(narrowed #Hᶜ κ v)) (c := √(spread #H #Hᶜ κ v)) (by positivity) (by positivity) (by positivity) #H
    (by rw [sq_sqrt s0.le, sq_sqrt (by positivity), sq_sqrt n0.le, spread]; push_cast; ring) hα hδ (by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, mul_pow, sq_sqrt s0.le, sq_sqrt (by positivity), sq_sqrt n0.le]
      refine (mul_le_mul_of_nonneg_right (hw.trans (min_le_right ..)) s0.le).trans_eq ?_
      rw [spread, narrowed, ← cn]; field_simp; ring) 0 (narrowed #Hᶜ κ v / v * ∑ j ∈ Hᶜ, (y j : ℝ))
  rw [← Nat.succ_eq_add_one, ← hn] at a
  rw [hidden_gauss hκ hv, show step α ^ #H = step α ^ n * step α by rw [hn, pow_succ]]
  simp only [nsmul_eq_mul, post, centre]
  rw [zero_add, Int.cast_natCast] at b
  exact ⟨by simpa using (a.1.conv (.refl _)).trans b.1, by simpa [mul_comm] using b.2.trans (a.2.conv (.refl _))⟩
theorem step_le {α : ℝ} (h : delta α ≤ 1 / 10) : step α ≤ .ofReal (exp (3 * delta α)) :=
  ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).2 (Pingo.Game.Ramp.band_le (delta_nonneg α) h))
theorem step_pow_le {α : ℝ} (h : delta α ≤ 1 / 10) (n : ℕ) : step α ^ n ≤ .ofReal (exp (3 * n * delta α)) := by
  refine (pow_le_pow_left' (step_le h) n).trans_eq ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; congr 2; ring
theorem hiddenSum : HiddenSum := fun N H κ v y ne hκ hv small =>
  (hidden_band ne hκ hv (sqrt_pos.2 (least_pos N hκ hv)) (small.trans_lt (by norm_num)) (sq_sqrt (least_pos N hκ hv).le).le y).mono
    (step_pow_le small _)

/-! ## Vectors -/
theorem total_indep₂ (a : Fin (5 * 256) → PMF ℤ) (b : Fin (6 * 256) → PMF ℤ) :
    ∀ n, total (indep₂ a b) n = indep₂ (fun c => total (a c) n) fun c => total (b c) n
  | 0 => PMF.ext fun x => by
    rw [indep₂_apply]
    by_cases h : x = 0
    · subst h; simp [total, pure]
    · have : (∃ c, x.1 c ≠ 0) ∨ ∃ c, x.2 c ≠ 0 := by
        by_contra n; push Not at n; exact h (Prod.ext (funext n.1) (funext n.2))
      rw [total, show (pure 0 : PMF Pair) x = 0 from PMF.pure_apply_of_ne _ _ h]
      rcases this with ⟨c, e⟩ | ⟨c, e⟩
      · rw [prod_eq_zero (s := univ) (f := fun i => total (a i) 0 (x.1 i)) (mem_univ c) (PMF.pure_apply_of_ne _ _ e), zero_mul]
      · rw [prod_eq_zero (s := univ) (f := fun i => total (b i) 0 (x.2 i)) (mem_univ c) (PMF.pure_apply_of_ne _ _ e), mul_zero]
  | n + 1 => by simp only [total, total_indep₂ a b n, Ladder.indep₂_conv]
theorem map_indep₂ (a : Fin (5 * 256) → PMF ℤ) (b : Fin (6 * 256) → PMF ℤ) (k : ℕ) :
    (indep₂ a b).map (k • ·) = indep₂ (fun c => (a c).map (k • ·)) fun c => (b c).map (k • ·) := by
  simp only [Ladder.indep₂_eq, Ladder.each_map, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl
variable {κ v : ℝ × ℝ}
theorem hidden_pair (pos : Positive κ v) (y : Fin N → Pair) : hidden (gauss₂ √κ.1 √κ.2) (gauss₂ √v.1 √v.2) H y =
    indep₂ (fun c => hidden (gauss √κ.1) (gauss √v.1) H fun j => (y j).1 c) fun c => hidden (gauss √κ.2) (gauss √v.2) H fun j => (y j).2 c := by
  obtain ⟨k1, k2, v1, v2⟩ := pos
  choose c₁ n₁ e₁ using fun c => posterior (H := H) k1 v1 fun j => (y j).1 c
  choose c₂ n₂ e₂ using fun c => posterior (H := H) k2 v2 fun j => (y j).2 c
  rw [hidden_eq (post := indep₂ (fun c => post H κ.1 v.1 fun j => (y j).1 c) fun c => post H κ.2 v.2 fun j => (y j).2 c)
    (c := (∏ c, c₁ c) * ∏ c, c₂ c) (mul_ne_zero (prod_ne_zero_iff.2 fun c _ => n₁ c) (prod_ne_zero_iff.2 fun c _ => n₂ c)) fun g => ?_]
  · simp only [hidden_gauss k1 v1, hidden_gauss k2 v2, Ladder.indep₂_conv, gauss₂_eq, total_indep₂, map_indep₂]
  · simp only [gauss₂_eq, indep₂_apply, prod_mul_distrib]
    rw [prod_comm (s := Hᶜ), prod_comm (s := Hᶜ), mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib, mul_mul_mul_comm,
      ← prod_mul_distrib, ← prod_mul_distrib]
    exact congrArg₂ _ (prod_congr rfl fun c _ => e₁ c _) (prod_congr rfl fun c _ => e₂ c _)
theorem least₂_pos (N : ℕ) (pos : Positive κ v) : 0 < least₂ N κ v := lt_min (least_pos N pos.1 pos.2.2.1) (least_pos N pos.2.1 pos.2.2.2)
theorem part_band (ne : H.Nonempty) (pos : Positive κ v) (small : ϑ (least₂ N κ v) < 1) :
    (∀ y, Both (step √(least₂ N κ v) ^ #H) (hidden (gauss √κ.1) (gauss √v.1) H y) (gauss √(spread #H #Hᶜ κ.1 v.1) (centre H κ.1 v.1 y))) ∧
    ∀ y, Both (step √(least₂ N κ v) ^ #H) (hidden (gauss √κ.2) (gauss √v.2) H y) (gauss √(spread #H #Hᶜ κ.2 v.2) (centre H κ.2 v.2 y)) :=
  have w := least₂_pos N pos
  ⟨hidden_band ne pos.1 pos.2.2.1 (sqrt_pos.2 w) small ((sq_sqrt w.le).trans_le (min_le_left ..)),
    hidden_band ne pos.2.1 pos.2.2.2 (sqrt_pos.2 w) small ((sq_sqrt w.le).trans_le (min_le_right ..))⟩
theorem pair_band (ne : H.Nonempty) (pos : Positive κ v) (small : ϑ (least₂ N κ v) < 1) (y : Fin N → Pair) :
    Both ((step √(least₂ N κ v) ^ #H) ^ 2816) (hidden (gauss₂ √κ.1 √κ.2) (gauss₂ √v.1 √v.2) H y)
      (Ladder.gaussAt √(spread #H #Hᶜ κ.1 v.1) √(spread #H #Hᶜ κ.2 v.2) (centres H κ v y)) := by
  obtain ⟨a, b⟩ := part_band ne pos small
  rw [hidden_pair pos, show 2816 = 1280 + 1536 from rfl, pow_add]
  exact ⟨ratioLe_indep₂ (fun _ => (a _).1) fun _ => (b _).1, ratioLe_indep₂ (fun _ => (a _).2) fun _ => (b _).2⟩
theorem hiddenVector : HiddenVector := fun N H κ v y ne pos => ⟨hidden_pair pos y, fun small =>
  (pair_band ne pos (small.trans_lt (by norm_num)) y).mono ((pow_le_pow_left' (step_pow_le small _) _).trans_eq (by
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; rfl))⟩

/-! ## The redraw -/
theorem redraw : Redraw := by
  intro β p ok n x
  dsimp only
  induction n with
  | zero => rw [first, show (pure none : PMF (Option β)) (some x) = 0 from PMF.pure_apply_of_ne _ _ (by simp), mul_zero]; exact ⟨zero_le, zero_le⟩
  | succ n ih =>
    have e : first p ok (n + 1) (some x) = (if ok x then p x else 0) + p.toOuterMeasure {z | ¬ ok z} * first p ok n (some x) := by
      rw [← mean_ind_eq, first, mean_bind', ← mean_ind, ← mean_mul_const]
      have : (if ok x then p x else 0) = mean p fun z => ind (ok x) * ind (z = x) := by
        rw [mean_mul, mean_ind_eq]; unfold ind; split_ifs <;> simp
      rw [this, ← mean_add]
      refine congrArg _ (funext fun z => ?_)
      by_cases h : ok z
      · rw [if_pos h, mean_pure', ind_neg (not_not.2 h), zero_mul, add_zero, ← ind_and]
        exact ind_congr ⟨fun e => by cases e; exact ⟨h, rfl⟩, fun e => by rw [e.2]⟩
      · rw [if_neg h, ind_pos h, one_mul, mean_ind_eq, ← ind_and, ind_neg fun e : ok x ∧ z = x => h (e.2 ▸ e.1), zero_add]
    refine ⟨?_, by rw [e, Nat.cast_succ, add_mul, one_mul, add_comm]; exact add_le_add ((mul_le_of_le_one_left' (event_le_one ..)).trans ih.2) le_rfl⟩
    rw [e, mul_add, mul_left_comm]
    refine (add_le_add le_rfl (mul_le_mul_right ih.1 _)).trans_eq ?_
    rw [← add_mul, show p.toOuterMeasure {z | ok z} + p.toOuterMeasure {z | ¬ ok z} = 1 from event_compl p _, one_mul]
end CorrelatedParts.Proof
