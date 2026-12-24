import Graupel.Masked.Judge.Proof.Fraction
import Graupel.Masked.Judge.Proof.Tests
/-! # Rows 1 to 3 of `ClaimTable` -/
namespace Graupel.Masked.Judge
open Set Real

/-- The square of the shift. -/
def shiftSq (c d : ℚ) (f nh : ℕ) : ℚ := (524092 / f) * (524092 / f) * (nh * c + d)

/-- The test that `f` cheaters escape. -/
def escapes (lo c d : ℚ) (f nh : ℕ) : Bool :=
  let s := root (shiftSq c d f nh) 2
  0 ≤ s && shiftSq c d f nh ≤ s * s && under f (lo - s) (1 / 2)

/-- The test that they do not. -/
def caught (hi c : ℚ) (f nh : ℕ) : Bool :=
  let s := root (shiftSq c 0 f nh) (-1)
  s * s ≤ shiftSq c 0 f nh && (hi - s < 0 || above f (max (hi - s) 1) (1 / 2))

/-- Both tests for one entry. -/
def entry (lo hi c d : ℚ) (col : ℕ → ℕ) (F : ℕ) : Bool :=
  escapes lo c d F (col F) && (List.range F).all fun f => f == 0 || caught hi c f (col f)

theorem edge_eq : edge = 524092 := by norm_num [edge]

theorem shift_eq (c d : ℚ) (f nh : ℕ) : edge / f * √(nh * c + d) = √(shiftSq c d f nh : ℚ) := by
  rw [shiftSq]; push_cast
  rw [sqrt_mul (mul_self_nonneg _), sqrt_mul_self (by positivity), edge_eq]

theorem of_entry {lo hi c d : ℚ} {col : ℕ → ℕ} {F : ℕ} (h : entry lo hi c d col F = true) {t : ℝ} (l : lo ≤ t) (u : t ≤ hi) :
    F * tail (t - edge / F * √(col F * c + d)) ≤ 1 / 2 ∧
      ∀ f : ℕ, 1 ≤ f → f < F → 1 / 2 < f * tail (t - edge / f * √(col f * c)) := by
  simp only [entry, escapes, caught, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨s0, s1⟩, e⟩, n⟩ := h
  refine ⟨?_, fun f f1 fF => ?_⟩
  · have := of_under e (by positivity) (y := t - edge / F * √(col F * c + d)) (by
      have : √(shiftSq c d F (col F) : ℚ) ≤ (root (shiftSq c d F (col F)) 2 : ℚ) :=
        sqrt_le_iff.2 ⟨by exact_mod_cast s0, by rw [sq]; exact_mod_cast s1⟩
      rw [shift_eq]; push_cast; linarith)
    simpa using this
  · obtain ⟨s1, k⟩ := (n f fF).resolve_left (by omega)
    have s : ((root (shiftSq c 0 f (col f)) (-1) : ℚ) : ℝ) ≤ edge / f * √(col f * c) := by
      have := shift_eq c 0 f (col f)
      rw [Rat.cast_zero, add_zero] at this
      rw [this]; exact le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast s1)
    have f1 : (1 : ℝ) ≤ f := by exact_mod_cast f1
    rcases k with k | k
    · have k : (hi : ℝ) - (root (shiftSq c 0 f (col f)) (-1) : ℚ) < 0 := by exact_mod_cast k
      have := tail_strictAnti (a := t - edge / f * √(col f * c)) (b := 0) (by linarith)
      rw [tail_zero] at this
      nlinarith
    · have := of_above k (by positivity) (by norm_num) (y := t - edge / f * √(col f * c)) (by
        push_cast; exact le_max_of_le_left (by linarith))
      simpa using this

theorem inv_between {lo hi ε : ℚ} (h0 : 0 < ε) (h1 : ε < 1) (l : above 1 lo ε = true) (u : under 1 hi ε = true) :
    (lo : ℝ) ≤ tailInv ε ∧ tailInv ε ≤ hi := by
  have e := tail_tailInv (ε := ε) (by exact_mod_cast h0) (by exact_mod_cast h1)
  have a := of_above l zero_le_one h0.le le_rfl
  have b := of_under u zero_le_one le_rfl
  rw [Rat.cast_one, one_mul, ← e] at a b
  exact ⟨(tail_strictAnti.lt_iff_gt.1 a).le, tail_strictAnti.le_iff_ge.1 b⟩

theorem inv128 : ((13.0559468 : ℚ) : ℝ) ≤ tailInv (2⁻¹ ^ 128) ∧ tailInv (2⁻¹ ^ 128) ≤ ((13.0559469 : ℚ) : ℝ) := by
  have := inv_between (lo := 13.0559468) (hi := 13.0559469) (ε := 2⁻¹ ^ 128) (by positivity) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  rwa [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at this

theorem inv20 : ((4.763 : ℚ) : ℝ) ≤ tailInv (2⁻¹ ^ 20) ∧ tailInv (2⁻¹ ^ 20) ≤ ((4.76301 : ℚ) : ℝ) := by
  have := inv_between (lo := 4.763) (hi := 4.76301) (ε := 2⁻¹ ^ 20) (by positivity) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  rwa [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at this

/-- `1 / 4σ²`, `1 / σ²` and `1 / σ_x²`. -/
def cLooks : ℚ := 1 / (4 * 7887.62 ^ 2)
def cDraw : ℚ := 1 / 7887.62 ^ 2
def cNonce : ℚ := 1 / 86354.6 ^ 2

/-- The three entries of a row. -/
def row (lo hi c d : ℚ) (F₁ F₂ F₃ : ℕ) : Bool :=
  entry lo hi c d (fun _ => 1) F₁ && entry lo hi c d (fun f => f + 1) F₂ && entry lo hi c d (fun f => 2 * f + 1) F₃

theorem row1 : row 13.0559468 13.0559469 cLooks cNonce 3 10 19 = true := by decide +kernel
theorem row2 : row 4.763 4.76301 cLooks cNonce 11 349 1031 = true := by decide +kernel
theorem row3 : row 13.0559468 13.0559469 cDraw 0 6 39 80 = true := by decide +kernel

theorem least_of {P : ℕ → Prop} {F : ℕ} (h1 : 1 ≤ F) (h : P F) (n : ∀ f, 1 ≤ f → f < F → ¬P f) : Least P F :=
  ⟨⟨h1, h⟩, fun f hf => not_lt.1 fun c => n f hf.1 c hf.2⟩

theorem looks_eq (nh : ℕ) : (nh : ℝ) * cLooks + cNonce = nh / (4 * sigma ^ 2) + 1 / sigmaX ^ 2 := by
  simp only [cLooks, cNonce, sigma, sigmaX]; push_cast; ring

theorem half_eq (f nh : ℕ) : edge / f * √(nh * cLooks) = edge / f / (2 * (sigma / √nh)) := by
  have : (cLooks : ℝ) = (1 / (2 * sigma)) ^ 2 := by simp only [cLooks, sigma]; push_cast; ring
  have s : 0 < sigma := by norm_num [sigma]
  rw [this, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  field_simp

theorem draw_eq (f nh : ℕ) : edge / f * √(nh * cDraw) = edge / f * √nh / sigma := by
  have : (cDraw : ℝ) = (1 / sigma) ^ 2 := by simp only [cDraw, sigma]; push_cast; ring
  have s : 0 < sigma := by norm_num [sigma]
  rw [this, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  field_simp

theorem looks_entry {lo hi : ℚ} {col : ℕ → ℕ} {F : ℕ} {ε : ℝ} (h : entry lo hi cLooks cNonce col F = true) (h1 : 1 ≤ F)
    (hc : ∀ f, 1 ≤ col f) (e0 : 0 < ε) (e1 : ε < 1) (b : (lo : ℝ) ≤ tailInv ε ∧ tailInv ε ≤ hi) :
    Least (fun f => LooksBound ε f (col f)) F ∧ Least (fun f => EscapesLooks ε f (col f)) F := by
  obtain ⟨a, n⟩ := of_entry h b.1 b.2
  have s : 0 < sigma := by norm_num [sigma]
  have p : ∀ f : ℕ, 0 ≤ edge / f := fun f => by rw [edge_eq]; positivity
  rw [looks_eq] at a
  refine ⟨least_of h1 a fun f f1 fF c => (n f f1 fF).not_ge (le_trans ?_ c), least_of h1 (fun V _ J σi σ0 hides hv hon => ?_)
    fun f f1 fF c => (n f f1 fF).not_ge ?_⟩
  · refine mul_le_mul_of_nonneg_left (tail_anti (sub_le_sub_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (p f)) _)) f.cast_nonneg
    rw [← looks_eq]
    exact le_add_of_nonneg_right (by simp only [cNonce]; push_cast; positivity)
  · have := looks_holds V J sigma σi σ0 sigmaX (edge / F) ε (col F) s (by norm_num [sigmaX]) (hc F) e0 e1 hides hv hon
    rw [abs_of_nonneg (p F)] at this
    exact (mul_le_mul_of_nonneg_left this F.cast_nonneg).trans a
  · have r : (0 : ℝ) < col f := by exact_mod_cast hc f
    obtain ⟨J, hides, st⟩ := half (σ0 := sigma / √(col f)) (by positivity) sigmaX (tailInv ε)
    have := c ℝ J _ _ hides (by rw [div_pow, sq_sqrt r.le]) (by rw [st, zero_div, sub_zero, tail_tailInv e0 e1])
    rwa [st, ← half_eq] at this

theorem draw_entry {lo hi : ℚ} {col : ℕ → ℕ} {F : ℕ} {ε : ℝ} (h : entry lo hi cDraw 0 col F = true) (h1 : 1 ≤ F)
    (hc : ∀ f, 1 ≤ col f) (e0 : 0 < ε) (e1 : ε < 1) (b : (lo : ℝ) ≤ tailInv ε ∧ tailInv ε ≤ hi) :
    Least (fun f => DrawBound ε f (col f)) F ∧ Least (fun f => EscapesDraw ε f (col f)) F := by
  obtain ⟨a, n⟩ := of_entry h b.1 b.2
  have s : 0 < sigma := by norm_num [sigma]
  have p : ∀ f : ℕ, 0 ≤ edge / f := fun f => by rw [edge_eq]; positivity
  rw [Rat.cast_zero, add_zero, draw_eq] at a
  simp only [draw_eq] at n
  refine ⟨least_of h1 a fun f f1 fF c => (n f f1 fF).not_ge c, least_of h1 (fun V _ J σi hv hon => ?_)
    fun f f1 fF c => (n f f1 fF).not_ge ?_⟩
  · have := draw_holds V J sigma σi sigmaX (edge / F) ε (col F) s (hc F) e0 e1 hv hon
    rw [abs_of_nonneg (p F)] at this
    exact (mul_le_mul_of_nonneg_left this F.cast_nonneg).trans a
  · have r : (0 : ℝ) < col f := by exact_mod_cast hc f
    obtain ⟨J, st⟩ := whole (σi := sigma / √(col f)) (by positivity) sigmaX (tailInv ε)
    have := c ℝ J (sigma / √(col f)) (by rw [div_pow, sq_sqrt r.le]) (by rw [st, zero_div, sub_zero, tail_tailInv e0 e1])
    rwa [st, div_div_eq_mul_div] at this

theorem looks_row {lo hi : ℚ} {F₁ F₂ F₃ : ℕ} {ε : ℝ} (h : row lo hi cLooks cNonce F₁ F₂ F₃ = true) (h1 : 1 ≤ F₁ ∧ 1 ≤ F₂ ∧ 1 ≤ F₃)
    (e0 : 0 < ε) (e1 : ε < 1) (b : (lo : ℝ) ≤ tailInv ε ∧ tailInv ε ≤ hi) :
    Row (LooksBound ε) F₁ F₂ F₃ ∧ Row (EscapesLooks ε) F₁ F₂ F₃ := by
  simp only [row, Bool.and_eq_true] at h
  have a := looks_entry h.1.1 h1.1 (fun _ => le_rfl) e0 e1 b
  have c := looks_entry h.1.2 h1.2.1 (fun _ => by omega) e0 e1 b
  have d := looks_entry h.2 h1.2.2 (fun _ => by omega) e0 e1 b
  exact ⟨⟨a.1, c.1, d.1⟩, a.2, c.2, d.2⟩

theorem rows : (Row (LooksBound (2⁻¹ ^ 128)) 3 10 19 ∧ Row (LooksBound (2⁻¹ ^ 20)) 11 349 1031 ∧ Row (DrawBound (2⁻¹ ^ 128)) 6 39 80) ∧
    ClaimLeast := by
  have r1 := looks_row row1 (by omega) (by positivity) (by norm_num) inv128
  have r2 := looks_row row2 (by omega) (by positivity) (by norm_num) inv20
  have h := row3
  simp only [row, Bool.and_eq_true] at h
  have a := draw_entry h.1.1 (by omega) (fun _ => le_rfl) (by positivity) (by norm_num) inv128
  have c := draw_entry h.1.2 (by omega) (fun _ => by omega) (by positivity) (by norm_num) inv128
  have d := draw_entry h.2 (by omega) (fun _ => by omega) (by positivity) (by norm_num) inv128
  exact ⟨⟨r1.1, r2.1, a.1, c.1, d.1⟩, r1.2, r2.2, a.2, c.2, d.2⟩

end Graupel.Masked.Judge
