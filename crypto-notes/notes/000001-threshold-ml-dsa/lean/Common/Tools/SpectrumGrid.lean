import Common.Tools.SpectrumShape
/-! # Mixtures above an exponent on a grid of squares, and linear forms in the target

The cells end at the squares of multiples of a step, where the target is rational. A `Line` gives, for a cell, a test and two
values whose chord lies above the exponent. A `Cut` bounds the chance that a coefficient of the target is long. -/
namespace Common.Spectrum
open Finset Real
open scoped ENNReal

/-- A test and two values for the cell from `r₀²` to `r₁²`. -/
abbrev Line := ℚ → ℚ → Bool × ℚ × ℚ
/-- The chord lies above `G` on each cell that passes the test. -/
def Line.Above (f : Line) (G : ℝ → ℝ) : Prop := ∀ r₀ r₁ : ℚ, 0 ≤ r₀ → r₀ ≤ r₁ → (f r₀ r₁).1 = true → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
  G ((1 - u) * r₀ ^ 2 + u * r₁ ^ 2) ≤ (1 - u) * (f r₀ r₁).2.1 + u * (f r₀ r₁).2.2
def Line.sup (f f' : Line) : Line := fun r₀ r₁ => match f r₀ r₁, f' r₀ r₁ with
  | (k, y₀, y₁), (k', y₀', y₁') => (k && k', max y₀ y₀', max y₁ y₁')
def Line.add (f f' : Line) : Line := fun r₀ r₁ => match f r₀ r₁, f' r₀ r₁ with
  | (k, y₀, y₁), (k', y₀', y₁') => (k && k', y₀ + y₀', y₁ + y₁')
theorem Line.Above.sup {f f' : Line} {G G' : ℝ → ℝ} (h : f.Above G) (h' : f'.Above G') : (f.sup f').Above fun g => max (G g) (G' g) := by
  intro r₀ r₁ h0 h1 k u u0 u1
  simp only [Line.sup, Bool.and_eq_true, Rat.cast_max] at k ⊢
  have u2 : 0 ≤ 1 - u := by linarith
  exact max_le ((h _ _ h0 h1 k.1 u u0 u1).trans (by gcongr <;> exact le_max_left _ _))
    ((h' _ _ h0 h1 k.2 u u0 u1).trans (by gcongr <;> exact le_max_right _ _))
theorem Line.Above.add {f f' : Line} {G G' : ℝ → ℝ} (h : f.Above G) (h' : f'.Above G') : (f.add f').Above fun g => G g + G' g := by
  intro r₀ r₁ h0 h1 k u u0 u1
  simp only [Line.add, Bool.and_eq_true, Rat.cast_add] at k ⊢
  linarith [h _ _ h0 h1 k.1 u u0 u1, h' _ _ h0 h1 k.2 u u0 u1]

/-- A rational rounded up to 40 bits after the point. -/
def up (y : ℚ) : ℚ := (⌈y * 2 ^ 40⌉ : ℤ) / 2 ^ 40
theorem le_up (y : ℚ) : y ≤ up y := by rw [up, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
/-- The tests on the first `n` cells. -/
def grid (h : Mix) (f : Line) (δ : ℚ) (n : ℕ) : Bool := (List.range n).all fun i => forceQ (i * δ) fun r₀ => forceQ ((i + 1) * δ) fun r₁ =>
  match f r₀ r₁ with
  | (k, y₀, y₁) => k && forceQ (up y₀) fun y₀ => forceQ (up y₁) fun y₁ => cell h (r₀ ^ 2) y₀ (r₁ ^ 2) y₁

theorem grid_sound {h : Mix} {f : Line} {G : ℝ → ℝ} {δ : ℚ} {n : ℕ} (hf : f.Above G) (hδ : 0 < δ) (hn : 0 < n)
    (hc : grid h f δ n = true) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ (n * δ : ℚ) ^ 2) : exp (G g) ≤ h.at g := by
  have d0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨i, hi, l, r⟩ : ∃ i < n, ((i * δ : ℚ) : ℝ) ^ 2 ≤ g ∧ g ≤ (((i + 1) * δ : ℚ) : ℝ) ^ 2 := by
    clear hc
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : ((n * δ : ℚ) : ℝ) ^ 2 ≤ g
      · exact ⟨n, by omega, e, by exact_mod_cast g1⟩
      · rcases Nat.eq_zero_or_pos n with rfl | p
        · exact absurd (by simpa using g0) e
        · obtain ⟨i, hi, h⟩ := ih p (not_le.1 e).le
          exact ⟨i, by omega, h⟩
  have hc := List.all_eq_true.1 hc i (List.mem_range.2 hi)
  have force (q : ℚ) (f : ℚ → Bool) : forceQ q f = f q := forceQ_eq q f
  simp only [force, Bool.and_eq_true] at hc
  have lt : ((i * δ : ℚ) : ℝ) ^ 2 < (((i + 1) * δ : ℚ) : ℝ) ^ 2 := by
    push_cast; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_pos d0 d0, mul_nonneg this (mul_pos d0 d0).le]
  set x₀ := ((i * δ : ℚ) : ℝ) ^ 2
  set x₁ := (((i + 1) * δ : ℚ) : ℝ) ^ 2
  have p := sub_pos.2 lt
  have u0 : 0 ≤ (g - x₀) / (x₁ - x₀) := div_nonneg (by linarith) p.le
  have u1 : (g - x₀) / (x₁ - x₀) ≤ 1 := (div_le_one p).2 (by linarith)
  have e : (1 - (g - x₀) / (x₁ - x₀)) * x₀ + (g - x₀) / (x₁ - x₀) * x₁ = g := by field_simp; ring
  have h1 := hf _ _ (by positivity) (by nlinarith) hc.1 _ u0 u1
  have h2 := cell_sound hc.2 u0 u1
  rw [Rat.cast_pow, Rat.cast_pow, e] at h2
  rw [e] at h1
  refine le_trans (exp_le_exp.2 (h1.trans ?_)) h2
  have u2 : 0 ≤ 1 - (g - x₀) / (x₁ - x₀) := by linarith
  gcongr <;> exact_mod_cast le_up _

/-- The line for `η` times the gap between the tangent at `σ²` and the target. -/
def gapLine (s σ η : ℚ) : Line := fun r₀ r₁ => (decide (0 < s ∧ 0 ≤ η),
  η * (tangent σ (r₀ ^ 2) - tangent (max s r₀) (r₀ ^ 2)), η * (tangent σ (r₁ ^ 2) - tangent (max s r₁) (r₁ ^ 2)))
theorem tangent_cast (s x : ℚ) : ((tangent s x : ℚ) : ℝ) = tangent (s : ℝ) x := by simp [tangent]
theorem gapLine_above (s σ η : ℚ) : (gapLine s σ η).Above fun g => η * (tangent (σ : ℝ) g - target s g) := by
  intro r₀ r₁ h0 h1 k u u0 u1
  simp only [gapLine, decide_eq_true_eq] at k ⊢
  have s0 : (0 : ℝ) < s := by exact_mod_cast k.1
  have e0 : (0 : ℝ) ≤ η := by exact_mod_cast k.2
  have a0 : (0 : ℝ) ≤ r₀ := by exact_mod_cast h0
  have a1 : (0 : ℝ) ≤ r₁ := by exact_mod_cast h0.trans h1
  have := mul_le_mul_of_nonneg_left (mean_le_target s0 (sq_nonneg (r₀ : ℝ)) (sq_nonneg (r₁ : ℝ)) u0 u1) e0
  rw [target_sq a0, target_sq a1] at this
  push_cast [tangent_cast]
  rw [tangent_mean]
  linarith

variable {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {C : ℝ≥0∞}

theorem Mix.at_nonneg {h : Mix} {a b μ : ℚ} (fit : h.fits a b μ = true) (g : ℝ) : 0 ≤ h.at g := by
  rw [Mix.at, ← Fin.sum_univ_fun_getElem]
  exact sum_nonneg fun k _ => mul_nonneg (Mix.fits_at fit k).1 (exp_pos _).le
/-- Products of means of two mixtures. -/
theorem Mgf.pairs {a b μ : ℚ} (h : Mgf P s a b μ C) (m m' : Fin 128 → Mix) (fit : ∀ j, (m j).fits a b μ = true)
    (fit' : ∀ j, (m' j).fits a b μ = true) (u v : Fin 128 → ℝ) (u0 : ∀ j, 0 ≤ u j) (v0 : ∀ j, 0 ≤ v j) :
    mean P (fun x => .ofReal (∏ j, (u j * (m j).at (s x j) + v j * (m' j).at (s x j)))) ≤
      C * .ofReal (∏ j, (u j * (m j).mass a b + v j * (m' j).mass a b)) := by
  have := h.mixed (ι := fun j => Fin (m j).length ⊕ Fin (m' j).length)
    (fun j => Sum.elim (fun k => u j * (m j)[k.1].1) fun k => v j * (m' j)[k.1].1)
    (fun j => Sum.elim (fun k => (m j)[k.1].2) fun k => (m' j)[k.1].2)
    (fun j k => by
      cases k with
      | inl k => exact mul_nonneg (u0 j) (Mix.fits_at (fit j) k).1
      | inr k => exact mul_nonneg (v0 j) (Mix.fits_at (fit' j) k).1)
    (fun j k => by
      cases k with
      | inl k => exact (Mix.fits_at (fit j) k).2
      | inr k => exact (Mix.fits_at (fit' j) k).2)
  simpa only [Mix.mass_eq, Mix.at, ← Fin.sum_univ_fun_getElem, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sum,
    mul_assoc] using this

/-- Weights times `k`, and exponents moved by `e`. -/
def Mix.shift (h : Mix) (k e : ℚ) : Mix := h.map fun p => (k * p.1, p.2 + e)
theorem Mix.at_shift (h : Mix) (k e : ℚ) (g : ℝ) : (h.shift k e).at g = k * exp (e * g) * h.at g := by
  simp only [Mix.at, Mix.shift, List.map_map, ← List.sum_map_mul_left]
  congr 2; funext p; simp only [Function.comp]; push_cast; rw [add_mul, exp_add]; ring
theorem Mix.at_append (h h' : Mix) (g : ℝ) : Mix.at (h ++ h') g = h.at g + h'.at g := by simp [Mix.at]

/-- A certificate for one long coefficient: the tangent point `σ`, the tilt `η` in `N` steps each way, mixtures without and with the
gap, a quartic bound on the logarithm of the mean, and the result. -/
structure Cut where (σ η : ℚ) (N : ℕ) (h₀ h₁ : Mix) (p₀ p₁ p₂ p₃ p₄ ε : ℚ)
namespace Cut
variable (K : Cut)
def place (i : ℕ) : ℚ := (i - K.N) * K.η / K.N
def mix (i : ℕ) : Mix := forceQ (K.place i) fun a => forceQ (a / (2 * K.σ)) fun e =>
  if K.N ≤ i then K.h₀.shift 1 e else K.h₀.shift (1 + a / K.η) e ++ K.h₁.shift (-a / K.η) e
def poly {R : Type} [Field R] (a : R) : R := K.p₀ + K.p₁ * a + K.p₂ * a ^ 2 + K.p₃ * a ^ 3 + K.p₄ * a ^ 4
def bend : ℚ := K.p₂ + 3 * |K.p₃| * K.η + 6 * K.p₄ * K.η ^ 2
def level (i : ℕ) : ℚ := K.poly (K.place i) - K.bend * (K.η / K.N) ^ 2 / 4
def check (a b μ c : ℚ) : Bool := decide (0 < K.η ∧ 0 < K.N ∧ (0 ≤ K.p₄ ∧ 0 ≤ K.bend) ∧ 0 < K.ε ∧
    unit ≤ K.ε * expLo (K.η * c - 128 * K.p₀ - 64 * K.p₂ * K.η ^ 2 - 48 * K.p₄ * K.η ^ 4)) &&
  (List.range (2 * K.N + 1)).all fun i => (K.mix i).fits a b μ && decide ((K.mix i).mass a b * unit ≤ expLo (K.level i))

variable {K}
theorem mix_above {τ G : ℝ → ℝ} {g : ℝ} (hτ : τ g ≤ tangent (K.σ : ℝ) g) (e0 : 0 < K.η) (n0 : 0 < K.N)
    (h0 : exp (G g) ≤ K.h₀.at g) (h1 : exp (G g + K.η * (tangent (K.σ : ℝ) g - τ g)) ≤ K.h₁.at g) (i : ℕ) :
    exp (G g + K.place i * (τ g - K.σ / 2)) ≤ (K.mix i).at g := by
  have gap := sub_nonneg.2 hτ
  set ψ := tangent (K.σ : ℝ) g - τ g
  have e : τ g - K.σ / 2 = g / (2 * K.σ) - ψ := by simp only [ψ, tangent]; ring
  have e0' : (0 : ℝ) < K.η := by exact_mod_cast e0
  have n0' : (0 : ℝ) < K.N := by exact_mod_cast n0
  have pl : (K.place i : ℝ) = (i - K.N) * K.η / K.N := by simp [place]
  simp only [mix, forceQ_eq]
  rw [e, show G g + K.place i * (g / (2 * K.σ) - ψ) = K.place i / (2 * K.σ) * g + (G g + -K.place i * ψ) by ring, exp_add]
  split_ifs with hi
  · have : (0 : ℝ) ≤ K.place i := by
      have : (K.N : ℝ) ≤ i := by exact_mod_cast hi
      rw [pl]; exact div_nonneg (mul_nonneg (by linarith) e0'.le) n0'.le
    rw [Mix.at_shift]; push_cast; rw [one_mul]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by nlinarith)).trans h0) (exp_pos _).le
  · set θ : ℝ := -K.place i / K.η with hθ
    have t : θ = (K.N - i) / K.N := by rw [hθ, pl]; field_simp; ring
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have iN : (i : ℝ) ≤ K.N := by exact_mod_cast (not_le.1 hi).le
    have t0 : 0 ≤ θ := by rw [t]; exact div_nonneg (by linarith) n0'.le
    have t1 : 0 ≤ 1 - θ := by rw [t, sub_nonneg, div_le_one n0']; linarith
    have cv := convexOn_exp.2 (Set.mem_univ (G g)) (Set.mem_univ (G g + K.η * ψ)) t1 t0 (by ring)
    simp only [smul_eq_mul] at cv
    rw [show (1 - θ) * G g + θ * (G g + K.η * ψ) = G g + -K.place i * ψ by rw [hθ]; field_simp; ring] at cv
    rw [Mix.at_append, Mix.at_shift, Mix.at_shift]
    push_cast
    rw [show (1 + K.place i / K.η : ℝ) = 1 - θ by rw [hθ]; ring, ← hθ]
    have := mul_le_mul_of_nonneg_left (cv.trans (add_le_add (mul_le_mul_of_nonneg_left h0 t1) (mul_le_mul_of_nonneg_left h1 t0)))
      (exp_pos (K.place i / (2 * K.σ) * g)).le
    linarith

theorem poly_cast (a : ℚ) : ((K.poly a : ℚ) : ℝ) = K.poly (a : ℝ) := by simp [poly]
theorem poly_chord {a b θ : ℝ} (p4 : (0 : ℝ) ≤ K.p₄) (b0 : (0 : ℝ) ≤ K.bend) (ha : |a| ≤ K.η) (hb : |b| ≤ K.η) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 - θ) * K.poly a + θ * K.poly b ≤ K.poly ((1 - θ) * a + θ * b) + K.bend * (b - a) ^ 2 / 4 := by
  set x := (1 - θ) * a + θ * b with hx
  have h1 : |x| ≤ K.η := by
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have m : ∀ {u v : ℝ}, |u| ≤ K.η → |v| ≤ K.η → u * v ≤ K.η ^ 2 := fun hu hv =>
    (le_abs_self _).trans (by rw [abs_mul, sq]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))
  have c3 : K.p₃ * (a + x + b) ≤ |(K.p₃ : ℝ)| * (3 * K.η) := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans (by linarith)) (abs_nonneg _))
  have c4 := mul_le_mul_of_nonneg_left (show a * a + x * x + b * b + a * x + x * b + a * b ≤ 6 * K.η ^ 2 by
    linarith [m ha ha, m h1 h1, m hb hb, m ha h1, m h1 hb, m ha hb]) p4
  have e : (1 - θ) * K.poly a + θ * K.poly b - K.poly x = θ * (1 - θ) * (b - a) ^ 2 *
      (K.p₂ + K.p₃ * (a + x + b) + K.p₄ * (a * a + x * x + b * b + a * x + x * b + a * b)) := by rw [hx]; unfold poly; ring
  have eb : (K.bend : ℝ) = K.p₂ + 3 * |(K.p₃ : ℝ)| * K.η + 6 * K.p₄ * K.η ^ 2 := by simp [bend]
  have k1 := mul_le_mul_of_nonneg_left (show K.p₂ + K.p₃ * (a + x + b) + K.p₄ * (a * a + x * x + b * b + a * x + x * b + a * b) ≤ K.bend by
    linarith) (show 0 ≤ θ * (1 - θ) * (b - a) ^ 2 from mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sq_nonneg _))
  have k2 := mul_nonneg b0 (mul_nonneg (sq_nonneg (θ - 1 / 2)) (sq_nonneg (b - a)))
  linarith

/-- A linear form in the target with weights `η w`, where the powers of `w` sum as those of cosines, and `w` lies within 1. -/
theorem sound {a b μ c : ℚ} (h : Mgf P s a b μ C) (hc : K.check a b μ c = true) {hi : ℝ} {τ G : ℝ → ℝ}
    (hτ : ∀ g, 0 ≤ g → τ g ≤ tangent (K.σ : ℝ) g)
    (pos : ∀ x ∈ P.support, ∀ j, 0 ≤ s x j) (h0 : ∀ g, 0 ≤ g → g ≤ hi → exp (G g) ≤ K.h₀.at g)
    (h1 : ∀ g, 0 ≤ g → g ≤ hi → exp (G g + K.η * (tangent (K.σ : ℝ) g - τ g)) ≤ K.h₁.at g)
    (w : Fin 128 → ℝ) (w0 : ∑ j, w j = 0) (w2 : ∑ j, w j ^ 2 = 64) (w3 : ∑ j, w j ^ 3 = 0) (w4 : ∑ j, w j ^ 4 ≤ 48) (w1 : ∀ j, |w j| ≤ 1) :
    mean P (fun x => ind ((∀ j, s x j ≤ hi) ∧ 0 ≤ ∑ j, G (s x j) ∧ c ≤ ∑ j, w j * τ (s x j))) ≤ C * .ofReal K.ε := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨e0, n0, p0, ε0, hε⟩, all⟩ := hc
  have e0' : (0 : ℝ) < K.η := by exact_mod_cast e0
  have n0' : (0 : ℝ) < K.N := by exact_mod_cast n0
  have p4 : (0 : ℝ) ≤ K.p₄ := by exact_mod_cast p0.1
  have b0 : (0 : ℝ) ≤ K.bend := by exact_mod_cast p0.2
  have pick : ∀ j, ∃ i < 2 * K.N, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (w j + 1) * K.N = i + θ := fun j => by
    obtain ⟨l, r⟩ := abs_le.1 (w1 j)
    have a0 : 0 ≤ (w j + 1) * K.N := mul_nonneg (by linarith) n0'.le
    by_cases e : (w j + 1) * K.N < (2 * K.N : ℕ)
    · exact ⟨⌊(w j + 1) * K.N⌋₊, (Nat.floor_lt a0).2 e, _, sub_nonneg.2 (Nat.floor_le a0),
        by linarith [Nat.lt_floor_add_one ((w j + 1) * K.N)], by ring⟩
    · refine ⟨2 * K.N - 1, by omega, 1, zero_le_one, le_rfl, ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast at e ⊢; nlinarith
  choose i hi2 θ t0 t1 e using pick
  have pl : ∀ n : ℕ, (K.place n : ℝ) = (n - K.N) * K.η / K.N := fun n => by simp [place]
  have mid : ∀ j, K.η * w j = (1 - θ j) * K.place (i j) + θ j * K.place (i j + 1) := fun j => by
    rw [pl, pl]; push_cast; field_simp; linear_combination e j
  have lv : ∀ j, (1 - θ j) * K.level (i j) + θ j * K.level (i j + 1) ≤ K.poly (K.η * w j : ℝ) := fun j => by
    have d : (K.η / K.N : ℝ) = K.place (i j + 1) - K.place (i j) := by rw [pl, pl]; push_cast; field_simp; ring
    have r : ∀ n ≤ 2 * K.N, |(K.place n : ℝ)| ≤ K.η := fun n hn => by
      have h1 : (n : ℝ) ≤ 2 * K.N := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [pl, abs_div, abs_of_pos n0', div_le_iff₀ n0', abs_mul, abs_of_pos e0', mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) e0'.le
    have := poly_chord (K := K) p4 b0 (r (i j) (by have := hi2 j; omega)) (r (i j + 1) (by have := hi2 j; omega)) (t0 j) (t1 j)
    rw [mid]; simp only [level, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, poly_cast, d]
    linarith
  have ms : ∀ n < 2 * K.N + 1, exp (-(K.level n : ℝ)) * (K.mix n).mass a b ≤ 1 := fun n hn => by
    have h2 : ((K.mix n).mass a b : ℝ) * unit ≤ expLo (K.level n) := by exact_mod_cast (all n hn).2
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact le_of_mul_le_mul_right (h2.trans (expLo_le _)) unit_pos
  have f1 : ∀ j, (K.mix (i j)).fits a b μ = true := fun j => (all _ (by have := hi2 j; omega)).1
  have f2 : ∀ j, (K.mix (i j + 1)).fits a b μ = true := fun j => (all _ (by have := hi2 j; omega)).1
  have u0 : ∀ j, 0 ≤ (1 - θ j) * exp (-(K.level (i j) : ℝ)) := fun j => mul_nonneg (sub_nonneg.2 (t1 j)) (exp_pos _).le
  have v0 : ∀ j, 0 ≤ θ j * exp (-(K.level (i j + 1) : ℝ)) := fun j => mul_nonneg (t0 j) (exp_pos _).le
  have k := h.pairs (fun j => K.mix (i j)) (fun j => K.mix (i j + 1)) f1 f2 _ _ u0 v0
  have k1 : ∏ j, ((1 - θ j) * exp (-(K.level (i j) : ℝ)) * (K.mix (i j)).mass a b +
      θ j * exp (-(K.level (i j + 1) : ℝ)) * (K.mix (i j + 1)).mass a b) ≤ 1 := prod_le_one₀
    (fun j _ => add_nonneg (mul_nonneg (u0 j) (Mix.mass_nonneg (f1 j))) (mul_nonneg (v0 j) (Mix.mass_nonneg (f2 j)))) fun j _ => by
      have a1 := mul_le_mul_of_nonneg_left (ms (i j) (by have := hi2 j; omega)) (sub_nonneg.2 (t1 j))
      have a2 := mul_le_mul_of_nonneg_left (ms (i j + 1) (by have := hi2 j; omega)) (t0 j)
      linarith
  have ε0' : (0 : ℝ) < K.ε := by exact_mod_cast ε0
  have hε' : exp (-(K.η * c - 128 * K.p₀ - 64 * K.p₂ * K.η ^ 2 - 48 * K.p₄ * K.η ^ 4 : ℝ)) ≤ K.ε := by
    have h2 : (unit : ℝ) ≤ K.ε * expLo (K.η * c - 128 * K.p₀ - 64 * K.p₂ * K.η ^ 2 - 48 * K.p₄ * K.η ^ 4) := by exact_mod_cast hε
    have h3 := mul_le_mul_of_nonneg_left (expLo_le (K.η * c - 128 * K.p₀ - 64 * K.p₂ * K.η ^ 2 - 48 * K.p₄ * K.η ^ 4)) ε0'.le
    push_cast at h3
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact le_of_mul_le_mul_right (by linarith) unit_pos
  refine le_trans (mean_mono _ fun x hx => ?_) ((mean_mul P (.ofReal K.ε) _).trans_le ((mul_le_mul' le_rfl (k.trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_one.2 k1)))).trans_eq (by rw [mul_one, mul_comm])))
  unfold ind
  split_ifs with ev
  swap; · exact zero_le
  obtain ⟨below, hG, hw⟩ := ev
  rw [← ENNReal.ofReal_mul ε0'.le, ENNReal.one_le_ofReal]
  have each : ∀ j, exp (G (s x j) + K.η * w j * (τ (s x j) - K.σ / 2) -
      K.poly (K.η * w j : ℝ)) ≤ (1 - θ j) * exp (-(K.level (i j) : ℝ)) * (K.mix (i j)).at (s x j) +
      θ j * exp (-(K.level (i j + 1) : ℝ)) * (K.mix (i j + 1)).at (s x j) := fun j => by
    have b := fun n => mix_above (hτ _ (pos x hx j)) e0 n0 (h0 _ (pos x hx j) (below j)) (h1 _ (pos x hx j) (below j)) n
    have cv := convexOn_exp.2 (Set.mem_univ (-(K.level (i j) : ℝ) + (G (s x j) + K.place (i j) * (τ (s x j) - K.σ / 2))))
      (Set.mem_univ (-(K.level (i j + 1) : ℝ) + (G (s x j) + K.place (i j + 1) * (τ (s x j) - K.σ / 2))))
      (sub_nonneg.2 (t1 j)) (t0 j) (by ring)
    simp only [smul_eq_mul] at cv
    refine (exp_le_exp.2 ?_).trans (cv.trans ?_)
    · have := lv j
      rw [mid j] at this ⊢
      linarith
    · rw [exp_add, exp_add (-(K.level (i j + 1) : ℝ)), ← mul_assoc, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (b _) (u0 j)) (mul_le_mul_of_nonneg_left (b _) (v0 j))
  refine le_trans ?_ (mul_le_mul hε' (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => each j) (by positivity) ε0'.le)
  rw [← exp_sum, ← exp_add, one_le_exp_iff]
  have e2 : ∀ j, G (s x j) + K.η * w j * (τ (s x j) - K.σ / 2) - K.poly (K.η * w j : ℝ) =
      G (s x j) + K.η * (w j * τ (s x j)) - (K.η * K.σ / 2 + K.p₁ * K.η) * w j - K.p₂ * K.η ^ 2 * w j ^ 2 -
        K.p₃ * K.η ^ 3 * w j ^ 3 - K.p₄ * K.η ^ 4 * w j ^ 4 - K.p₀ := fun j => by unfold poly; ring
  simp only [e2, sum_sub_distrib, sum_add_distrib, ← mul_sum, w0, w2, w3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hw e0'.le
  have := mul_le_mul_of_nonneg_left w4 (show (0 : ℝ) ≤ K.p₄ * K.η ^ 4 by positivity)
  push_cast
  linarith
end Cut
end Common.Spectrum
