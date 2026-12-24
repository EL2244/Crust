import Common.Tools.SpectrumChain
/-! # The root of the energies, rounded to the nearest integers and lifted by the largest error

The errors of such a rounding are bounded at their worst: each value moves by at most 85.35, and the mean square is at most 255/4. -/
namespace Common.Spectrum
open Finset Real Function
open scoped ENNReal

theorem sum_abs_cs (j : Fin 128) : ∑ t, twice t * |cs t j| ≤ 170.7 := by
  have dbl : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 = (1 + (z ^ 2).re) / 2 := fun z hz => by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    rw [sq z, Complex.mul_re]; linarith
  have n1 : ∀ k, ‖Spectral.zz j ^ k‖ = 1 := fun k => by rw [norm_pow, Spectral.zz_norm, one_pow]
  have geo : ∀ m : ℕ, 0 < m → m ≤ 2 → ∑ k : Fin 256, ((Spectral.zz j ^ (k : ℕ)) ^ (2 * m)).re = 0 := fun m m0 m2 => by
    have h4 := geom_sum_mul (Spectral.zz j ^ (2 * m)) 256
    rw [show (Spectral.zz j ^ (2 * m)) ^ 256 = 1 by rw [← pow_mul, mul_comm, pow_mul, Spectral.zz_pow, pow_mul, neg_one_sq, one_pow],
      sub_self, Finset.sum_range] at h4
    have ne : Spectral.zz j ^ (2 * m) - 1 ≠ 0 := sub_ne_zero.2 fun h => by
      rw [Spectral.zz, ← pow_mul, Spectral.om_prim.pow_eq_one_iff_dvd] at h
      have := j.2
      interval_cases m <;> omega
    simp only [← pow_mul, mul_comm _ (2 * m)]
    simp only [pow_mul _ (2 * m)]
    rw [← Complex.re_sum, (mul_eq_zero.1 h4).resolve_right ne, Complex.zero_re]
  have f := sum_fold (fun k => |(Spectral.zz j ^ k).re|) (fun k hk => by rw [re_mirror _ _ hk, abs_neg]) (by
    have := re_mirror j 128 (by norm_num); rw [show (Spectral.zz j ^ 128).re = 0 by linarith, abs_zero])
  refine f.symm.trans_le ((sum_le_sum (g := fun k : Fin 256 => 2 / 3 + 7 / 18 * ((Spectral.zz j ^ (k : ℕ)) ^ (2 * 1)).re -
    1 / 18 * ((Spectral.zz j ^ (k : ℕ)) ^ (2 * 2)).re) fun k _ => ?_).trans ?_)
  · have h1 := dbl _ (n1 k)
    have h2 := dbl ((Spectral.zz j ^ (k : ℕ)) ^ 2) (by rw [norm_pow, n1, one_pow])
    have h3 : |(Spectral.zz j ^ (k : ℕ)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (n1 k)
    rw [← sq_abs] at h1
    have h0 := abs_nonneg (Spectral.zz j ^ (k : ℕ)).re
    rw [mul_one, pow_mul (Spectral.zz j ^ (k : ℕ)) 2 2]
    generalize |(Spectral.zz j ^ (k : ℕ)).re| = x at h0 h1 h3 ⊢
    generalize (((Spectral.zz j ^ (k : ℕ)) ^ 2) ^ 2).re = v at h2 ⊢
    generalize ((Spectral.zz j ^ (k : ℕ)) ^ 2).re = u at h1 h2 ⊢
    obtain rfl : u = 2 * x ^ 2 - 1 := by linarith
    obtain rfl : v = 2 * (2 * x ^ 2 - 1) ^ 2 - 1 := by linarith
    nlinarith [mul_nonneg (sq_nonneg (x - 1 / 2)) (mul_nonneg (sub_nonneg.2 h3) (show 0 ≤ x + 2 by linarith))]
  · simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, geo 1 one_pos one_le_two, geo 2 two_pos le_rfl, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- A lift does not lower the statistic of the squares. -/
theorem stat_shift {w A m : ℝ} (hw : 0 ≤ w) (hA : 0 ≤ A) (hm : 0 ≤ m) {a : Fin 128 → ℝ} (ha : ∀ j, 0 ≤ a j) :
    stat w A (fun j => a j ^ 2) ≤ stat w A fun j => (a j + m) ^ 2 := by
  set c := (∑ j, a j) / 128 with hc
  set q := (∑ j, a j ^ 2) / 128 with hq
  have c0 : 0 ≤ c := div_nonneg (sum_nonneg fun j _ => ha j) (by norm_num)
  have sa : ∑ j, a j = 128 * c := by rw [hc]; ring
  have e : (∑ j, (a j + m) ^ 2) / 128 = q + 2 * m * c + m ^ 2 := by
    simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sa, hq]
    push_cast; ring
  unfold stat
  rw [e, ← hq]
  refine add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hm c0]) hw) (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hA)
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have e2 : ∀ j, ((a j + m) ^ 2 - (q + 2 * m * c + m ^ 2)) ^ 2 = (a j ^ 2 - q) ^ 2 + (4 * m * ((a j - c) ^ 2 * (a j + c)) +
      4 * m ^ 2 * (a j - c) ^ 2) + 4 * m * (c ^ 2 - q) * (a j - c) := fun j => by ring
  have e3 : ∑ j, 4 * m * (c ^ 2 - q) * (a j - c) = 0 := by
    rw [← mul_sum, sum_sub_distrib, sa, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [sum_congr rfl fun j _ => e2 j, sum_add_distrib, sum_add_distrib, e3]
  have : 0 ≤ ∑ j, (4 * m * ((a j - c) ^ 2 * (a j + c)) + 4 * m ^ 2 * (a j - c) ^ 2) :=
    sum_nonneg fun j _ => by have := ha j; positivity
  linarith

/-- Errors of mean square at most `Z ≤ 255`, on the unit `U`. -/
theorem stat_errors {w A c d β U Y M Z : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (hβ : 0 < β) (hU : 0 < U) {y e : Fin 128 → ℝ} (y0 : ∀ j, 0 ≤ y j)
    (top : ∀ j, y j ≤ Y) (M0 : 0 ≤ M) (hM : w + A / (2 * d) * (6 * (Y + 255 / U) ^ 2 - 2 * c) ≤ M) (e1 : ∀ j, |e j| ≤ 255)
    (e2 : (∑ j, e j ^ 2) / 128 ≤ Z) : stat w A (fun j => (y j + e j / U) ^ 2) ≤
      (∑ j, (quart w A c d (y j) + β * slope w A c d (y j) ^ 2)) / 128 + Z / (4 * β * U ^ 2) + Z * M / U ^ 2 := by
  refine (stat_le (c := c) hA hd _).trans ?_
  have step : ∀ j, w * (y j + e j / U) ^ 2 + A / (2 * d) * (((y j + e j / U) ^ 2 - c) ^ 2 + d ^ 2) ≤
      quart w A c d (y j) + β * slope w A c d (y j) ^ 2 + (1 / (4 * β * U ^ 2) + M / U ^ 2) * e j ^ 2 := fun j => by
    have e1 : |e j / U| ≤ 255 / U := by rw [abs_div, abs_of_pos hU]; exact div_le_div_of_nonneg_right (e1 j) hU.le
    rw [show (1 / (4 * β * U ^ 2) + M / U ^ 2) * e j ^ 2 = (e j / U) ^ 2 / (4 * β) + M * (e j / U) ^ 2 by field_simp]
    have yt := top j
    have y0 := y0 j
    generalize e j / U = e at e1
    generalize y j = x at y0 yt
    obtain ⟨e2, e3⟩ := abs_le.1 e1
    have k0 : 0 ≤ A / (2 * d) := by positivity
    have h4 : 6 * x ^ 2 + 4 * x * e + e ^ 2 ≤ 6 * (Y + 255 / U) ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right h4 (2 * c)) k0)).trans hM) (sq_nonneg e)
    have h6 : slope w A c d x * e ≤ β * slope w A c d x ^ 2 + e ^ 2 / (4 * β) := by
      have : β * slope w A c d x ^ 2 + e ^ 2 / (4 * β) - slope w A c d x * e = (2 * β * slope w A c d x - e) ^ 2 / (4 * β) := by
        field_simp; ring
      have : 0 ≤ (2 * β * slope w A c d x - e) ^ 2 / (4 * β) := by positivity
      linarith
    have h7 : w * (x + e) ^ 2 + A / (2 * d) * (((x + e) ^ 2 - c) ^ 2 + d ^ 2) = quart w A c d x + slope w A c d x * e +
      e ^ 2 * (w + A / (2 * d) * (6 * x ^ 2 + 4 * x * e + e ^ 2 - 2 * c)) := by unfold quart slope; ring
    linarith
  refine (div_le_div_of_nonneg_right (sum_le_sum fun j _ => step j) (by norm_num)).trans ?_
  rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 / (4 * β * U ^ 2) + M / U ^ 2 by positivity)
  have e : (1 / (4 * β * U ^ 2) + M / U ^ 2) * Z = Z / (4 * β * U ^ 2) + Z * M / U ^ 2 := by ring
  linarith

namespace Shape
variable (S : Shape) (J : Job)
/-- The exponent for the root with the floor `f ≤ s`, lifted by 87.4. -/
noncomputable def plain (f g : ℝ) : ℝ := S.t * (quart (J.w : ℝ) J.A S.c S.d (max √g f + 87.4 / J.U) +
  S.β * slope (J.w : ℝ) J.A S.c S.d (max √g f + 87.4 / J.U) ^ 2 - S.level)
def plainLine : Line := fun r₀ r₁ =>
  forceQ (J.A / (2 * S.d)) fun k => forceQ (r₀ + 87.4 / J.U) fun l => forceQ (r₁ + 87.4 / J.U) fun r =>
  forceQ ((r₁ - r₀) ^ 2 / (4 * (r₀ + r₁)) + max 0 (S.s - r₀)) fun γ => forceQ (r + γ) fun h =>
  forceQ ((r - l) ^ 2 / 4 * max 0 (k * (2 * S.c - 6 * l ^ 2) - J.w) + γ * (2 * h * max 0 (J.w + 2 * k * (h ^ 2 - S.c))) +
    S.β * (h ^ 2 * max ((2 * J.w + 4 * k * (l ^ 2 - S.c)) ^ 2) ((2 * J.w + 4 * k * (h ^ 2 - S.c)) ^ 2)) - S.level) fun e =>
  (decide (0 < r₁), S.t * (quart J.w J.A S.c S.d l + e), S.t * (quart J.w J.A S.c S.d r + e))
def plainBend (R : ℚ) : ℚ := J.w + J.A / (2 * S.d) * (6 * (R + 87.4 / J.U + 255 / J.U) ^ 2 - 2 * S.c)
def plainOk (R : ℚ) : Bool := decide (0 < S.t ∧ 0 < S.d ∧ 0 < S.β ∧ S.s ≤ R ∧ 0 ≤ S.plainBend J R ∧
  J.U ^ 2 * (S.level + 63.76 / (4 * S.β * J.U ^ 2) + 63.76 * S.plainBend J R / J.U ^ 2) ≤ J.b₀ ^ 2)

variable {S J}
theorem near_chord {w k c l r y u γ : ℝ} (k0 : 0 ≤ k) (l0 : 0 ≤ l) (lr : l ≤ r) (u0 : 0 ≤ u) (u1 : u ≤ 1) (xy : (1 - u) * l + u * r ≤ y)
    (yx : y ≤ (1 - u) * l + u * r + γ) :
    w * y ^ 2 + k * (y ^ 2 - c) ^ 2 ≤ (1 - u) * (w * l ^ 2 + k * (l ^ 2 - c) ^ 2) + u * (w * r ^ 2 + k * (r ^ 2 - c) ^ 2) +
      ((r - l) ^ 2 / 4 * max 0 (k * (2 * c - 6 * l ^ 2) - w) + γ * (2 * (r + γ) * max 0 (w + 2 * k * ((r + γ) ^ 2 - c)))) ∧
    (y * (2 * w + 4 * k * (y ^ 2 - c))) ^ 2 ≤
      (r + γ) ^ 2 * max ((2 * w + 4 * k * (l ^ 2 - c)) ^ 2) ((2 * w + 4 * k * ((r + γ) ^ 2 - c)) ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = (1 - u) * l + u * r := ⟨_, rfl⟩
  rw [← hx] at xy yx
  have lx : l ≤ x := by nlinarith
  have xr : x ≤ r := by nlinarith
  have x0 := l0.trans lx
  have yh : y ≤ r + γ := by linarith
  have k1 := (chord (w := w) (c := c) k0 l0 lr u0 u1 hx x0 le_rfl le_rfl (.inl rfl)).1
  constructor
  · have b1 : y ^ 2 ≤ (r + γ) ^ 2 := pow_le_pow_left₀ (x0.trans xy) yh 2
    have b2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ x0 xy 2
    have b3 : w + k * (x ^ 2 + y ^ 2 - 2 * c) ≤ max 0 (w + 2 * k * ((r + γ) ^ 2 - c)) :=
      le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_left (add_le_add (b2.trans b1) b1) k0])
    have b4 : y ^ 2 - x ^ 2 ≤ γ * (2 * (r + γ)) :=
      (show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring).trans_le (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    have b5 := mul_le_mul_of_nonneg_left b3 (sub_nonneg.2 b2)
    have b6 := mul_le_mul_of_nonneg_right b4 (le_max_left 0 (w + 2 * k * ((r + γ) ^ 2 - c)))
    linarith
  · rcases (show l ≤ r + γ by linarith).eq_or_lt with e | e
    · exact (chord k0 l0 e.le le_rfl zero_le_one (by linarith) l0 (by linarith) le_rfl (.inl rfl)).2
    · have p := sub_pos.2 e
      exact (chord (u := (y - l) / (r + γ - l)) k0 l0 e.le (div_nonneg (by linarith) p.le) ((div_le_one p).2 (by linarith))
        (by field_simp; ring) l0 (by linarith) le_rfl (.inl rfl)).2

theorem plainLine_above {R : ℚ} {f : ℝ} (hA : 0 ≤ J.A) (hU : 0 < J.U) (hf : f ≤ S.s) (h : S.plainOk J R = true) :
    (S.plainLine J).Above (S.plain J f) := by
  obtain ⟨t0, d0, β0, -⟩ := of_decide_eq_true h
  intro r₀ r₁ h0 h1 k u u0 u1
  simp only [plainLine, forceQ_eq, decide_eq_true_eq] at k ⊢
  have a0 : (0 : ℝ) ≤ r₀ := by exact_mod_cast h0
  have a1 : (r₀ : ℝ) ≤ r₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < r₁ := by exact_mod_cast k
  have L0 : (0 : ℝ) ≤ 87.4 / J.U := div_nonneg (by norm_num) (by exact_mod_cast hU.le)
  have k0 : (0 : ℝ) ≤ J.A / (2 * S.d) := div_nonneg (by exact_mod_cast hA) (by exact_mod_cast (by positivity : (0 : ℚ) ≤ 2 * S.d))
  have c874 : ((87.4 : ℚ) : ℝ) = 87.4 := by norm_num
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_max, Rat.cast_ofNat, Rat.cast_zero,
    quart_cast, c874]
  set g : ℝ := (1 - u) * r₀ ^ 2 + u * r₁ ^ 2 with hg
  have gp : 0 ≤ g := by have : 0 ≤ 1 - u := by linarith
                        positivity
  have lo : (1 - u) * r₀ + u * r₁ ≤ √g := le_sqrt_of_sq_le (by nlinarith [mul_nonneg (mul_nonneg u0 (sub_nonneg.2 u1)) (sq_nonneg ((r₁ : ℝ) - r₀))])
  have hi : √g ≤ (1 - u) * r₀ + u * r₁ + (r₁ - r₀) ^ 2 / (4 * (r₀ + r₁)) :=
    (sqrt_le_tangent (s := (r₀ + r₁) / 2) (by linarith) gp).trans_eq (by
      have : (r₀ : ℝ) + r₁ ≠ 0 := by linarith
      rw [hg, tangent]; field_simp; ring)
  have g0 : (0 : ℝ) ≤ (r₁ - r₀) ^ 2 / (4 * (r₀ + r₁)) := div_nonneg (sq_nonneg _) (by linarith)
  have ur : (r₀ : ℝ) ≤ (1 - u) * r₀ + u * r₁ := by nlinarith
  have m1 := le_max_left 0 (S.s - r₀ : ℝ)
  have m2 := le_max_right 0 (S.s - r₀ : ℝ)
  have m3 : max √g f ≤ (1 - u) * r₀ + u * r₁ + ((r₁ - r₀) ^ 2 / (4 * (r₀ + r₁)) + max 0 (S.s - r₀ : ℝ)) :=
    max_le (by linarith) (by linarith)
  have m4 := le_max_left √g f
  obtain ⟨k1, k2⟩ := near_chord (w := J.w) (c := S.c) (y := max √g f + 87.4 / J.U) (γ := (r₁ - r₀) ^ 2 / (4 * (r₀ + r₁)) + max 0 (S.s - r₀ : ℝ))
    k0 (add_nonneg a0 L0) (add_le_add a1 le_rfl) u0 u1 (by linarith) (by linarith)
  have b := mul_le_mul_of_nonneg_left k2 (show (0 : ℝ) ≤ S.β by exact_mod_cast β0.le)
  rw [mul_left_comm, mul_left_comm u, ← mul_add, plain]
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast t0.le)
  unfold quart slope
  linarith
end Shape

/-- The line for `η` times the gap between the tangent at `σ²` and the root. -/
def rootLine (σ η : ℚ) : Line := fun r₀ r₁ => (decide (0 ≤ η), η * (tangent σ (r₀ ^ 2) - r₀), η * (tangent σ (r₁ ^ 2) - r₁))
theorem rootLine_above (σ η : ℚ) (f : ℝ) : (rootLine σ η).Above fun g => η * (tangent (σ : ℝ) g - max √g f) := by
  intro r₀ r₁ h0 h1 k u u0 u1
  simp only [rootLine, decide_eq_true_eq] at k ⊢
  have lo : (1 - u) * r₀ + u * r₁ ≤ max √((1 - u) * r₀ ^ 2 + u * r₁ ^ 2 : ℝ) f := le_max_of_le_left
    (le_sqrt_of_sq_le (by nlinarith [mul_nonneg (mul_nonneg u0 (sub_nonneg.2 u1)) (sq_nonneg ((r₁ : ℝ) - r₀))]))
  have := mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ η by exact_mod_cast k)
  push_cast [tangent_cast]
  rw [tangent_mean]
  linarith

namespace Job
variable (J : Job)
def plainFirst (H : Chain) : Bool := H.S.plainOk J (H.n * H.δ) && J.base H (H.S.plainLine J)
def plainClose (H : Chain) : Bool := decide (0 < H.last.σ ∧ 2 * H.S.s ≤ H.last.σ ∧ H.last.h₀ = [(1, 0)] ∧ H.links.length = 0) &&
  H.last.check J.a J.b J.μ (128 * 364 / J.U) && grid H.last.h₁ (rootLine H.last.σ H.last.η) H.δ' H.n'

variable {J} {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {C : ℝ≥0∞}
/-- **The bound.** `E` holds if no coefficient of the root is long and the lifted root has room for the errors. -/
theorem plain_sound (h : Mgf P s J.a J.b J.μ C) (pos : ∀ x ∈ P.support, ∀ j, 0 ≤ s x j) {H : Chain} (h1 : J.plainFirst H = true)
    (h2 : J.plainClose H = true) {f : ℝ} (hf : f ≤ H.S.s) {E : X → Prop}
    (hE : ∀ x, (∀ j, max √(s x j) f ≤ (H.n * H.δ : ℚ)) → (∀ t, t ≠ 0 → |J.U * coef (fun j => max √(s x j) f) t| ≤ 364) →
      (∀ e : Fin 128 → ℝ, (∀ j, |e j| ≤ 255) → (∑ j, e j ^ 2) / 128 ≤ 63.76 →
        J.U ^ 2 * stat J.w J.A (fun j => (max √(s x j) f + 87.4 / J.U + e j / J.U) ^ 2) ≤ J.b₀ ^ 2) → E x) :
    mean P (fun x => ind ¬ (stat J.w J.A (s x) ≤ J.q ∧ E x)) ≤ C * .ofReal (J.total H) := by
  obtain ⟨ok, h1⟩ := Bool.and_eq_true_iff.1 h1
  have h1' := h1
  simp only [base, plainClose, Bool.and_eq_true, decide_eq_true_eq] at h1' h2
  obtain ⟨hA, hU, -, δ0, -, δ0', n0', same, -⟩ := h1'.1.1.1.1
  obtain ⟨⟨⟨σ0, hσ, e, nil⟩, k⟩, g⟩ := h2
  obtain ⟨t0, d0, β0, sR, M0, fin⟩ := of_decide_eq_true ok
  have ε0 : 0 < H.last.ε := (of_decide_eq_true (Bool.and_eq_true_iff.1 k).1).2.2.2.1
  have σ0' : (0 : ℝ) < H.last.σ := by exact_mod_cast σ0
  have hσ' : 2 * (H.S.s : ℝ) ≤ H.last.σ := by exact_mod_cast hσ
  have U0 : (0 : ℝ) < J.U := by exact_mod_cast hU
  have k3 := long_le h pos hU k (hi := (H.n * H.δ : ℚ) ^ 2) (τ := fun g => max √g f) (G := fun _ => 0)
    (fun g g0 => max_le (sqrt_le_tangent σ0' g0) (by have := div_nonneg g0 σ0'.le; unfold tangent; linarith))
    (fun g _ _ => by simp [e, Mix.at]) fun y a b => by
      simpa using grid_sound (rootLine_above H.last.σ H.last.η f) δ0' n0' g a (by rwa [same])
  refine base_sound h pos (Shape.plainLine_above hA hU hf ok) h1 (L := fun x => ∃ t, t ≠ 0 ∧ 364 < |J.U * coef (fun j => max √(s x j) f) t|)
    (le_trans (mean_ind_mono P fun x _ e => ⟨e.1, by simp, e.2.1⟩) (k3.trans_eq (by simp [List.length_eq_zero_iff.1 nil])))
    (by simpa [List.length_eq_zero_iff.1 nil] using ε0.le) fun x hx below low short => ?_
  have R0 : (0 : ℝ) ≤ (H.n * H.δ : ℚ) := by exact_mod_cast (by positivity : (0 : ℚ) ≤ H.n * H.δ)
  have top : ∀ j, max √(s x j) f ≤ (H.n * H.δ : ℚ) := fun j =>
    max_le (sqrt_le_iff.2 ⟨R0, below j⟩) (hf.trans (by exact_mod_cast sR))
  refine hE x top (fun t ht => not_lt.1 fun e => short ⟨t, ht, e⟩) fun e e1 e2 => ?_
  have c1 : ((87.4 : ℚ) : ℝ) = 87.4 := by norm_num
  have c2 : ((63.76 : ℚ) : ℝ) = 63.76 := by norm_num
  have fin' : (J.U : ℝ) ^ 2 * (H.S.level + 63.76 / (4 * H.S.β * J.U ^ 2) + 63.76 * H.S.plainBend J (H.n * H.δ) / J.U ^ 2) ≤ J.b₀ ^ 2 := by
    rw [← c2]; exact_mod_cast fin
  refine le_trans (mul_le_mul_of_nonneg_left ((stat_errors (c := H.S.c) (d := H.S.d) (β := H.S.β) (Y := (H.n * H.δ : ℚ) + 87.4 / J.U)
    (M := H.S.plainBend J (H.n * H.δ)) (by exact_mod_cast hA) (by exact_mod_cast d0) (by exact_mod_cast β0) U0
    (fun j => add_nonneg (le_max_of_le_left (sqrt_nonneg _)) (by positivity)) (fun j => add_le_add (top j) le_rfl) (by exact_mod_cast M0)
    (le_of_eq (by simp [Shape.plainBend, c1])) e1 e2).trans ?_) (sq_nonneg _)) fin'
  simp only [Shape.plain, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low
  have := nonpos_of_mul_nonpos_right low (show (0 : ℝ) < H.S.t by exact_mod_cast t0)
  push_cast at this
  linarith
end Job
end Common.Spectrum
