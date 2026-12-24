import QuantumRewinding.PlaceInequality
import QuantumRewinding.SineWindow
/-! Dephase. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- At most C turns: measure Y, then ιι†; on success apply ι†.  Only returning histories are listed. -/
def ret (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) : ℕ → Prog F E Unit
  | 0 => Prog.meas (fun _ : Empty => ()) fun _ => 0
  | C + 1 => (Prog.meas (fun _ : Bool => ()) fun b => if b then Y else 1 - Y).bind fun _ =>
      (Prog.one () ι†).add ((Prog.one () (1 - ι ∘ₗ ι†)).bind fun _ => ret ι Y C)
/-- Kraus operator of the Fourier outcome g: n^(-1/2) Σ_j μ_j exp(−2πi jg/n) R^j. -/
def winK (R : F →ₗ[ℂ] F) (n g : ℕ) : F →ₗ[ℂ] F :=
  (((√n)⁻¹ : ℝ) : ℂ) • ∑ j ∈ range n, ((win n j : ℂ) * (root n ^ g) ^ j) • R ^ j
/-- Dephase: apply ι, the window, output e = sin²(πg/n), return. -/
def dephase (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (n C : ℕ) : Prog E E ℝ :=
  (Prog.meas (fun g : Fin n => Real.sin (Real.pi * (g : ℕ) / n) ^ 2) fun g => winK (Rot ι Y) n g ∘ₗ ι).bind fun e =>
    (ret ι Y C).bind fun _ => Prog.one e 1

/-- Squared norm of x.1 (1−Y)ιv + x.2 Yιv for a unit eigenvector v. -/
def pln (σ : ℝ) (x : ℂ × ℂ) : ℝ := ‖x.1‖ ^ 2 * (1 - σ) + ‖x.2‖ ^ 2 * σ

section
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F}
theorem ret_spec (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) (C : ℕ) :
    ∃ r : (ret ι Y C).H → ℝ → ℂ × ℂ → ℂ,
      (∀ h (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → ∀ x : ℂ × ℂ,
        (ret ι Y C).K h (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = r h σ x • v) ∧
      ∀ σ, 1 / 4 ≤ σ → σ ≤ 3 / 4 → ∀ x,
        (1 - (3 / 4) ^ C) * pln σ x ≤ ∑ h, ‖r h σ x‖ ^ 2 ∧ ∑ h, ‖r h σ x‖ ^ 2 ≤ pln σ x := by
  induction C with
  | zero =>
    refine ⟨fun h => Empty.elim h, fun h => Empty.elim h, fun σ h0 h1 x => ?_⟩
    have z : ∀ f : (ret ι Y 0).H → ℝ, ∑ h, f h = 0 := fun f => Finset.sum_eq_zero fun h _ => Empty.elim h
    have : 0 ≤ 1 - σ := by linarith
    have : 0 ≤ σ := by linarith
    rw [z]; unfold pln
    exact ⟨by simp, by positivity⟩
  | succ C ih =>
    obtain ⟨r, hr, hb⟩ := ih
    let r' : (Σ _ : Bool, Unit ⊕ Σ _ : Unit, (ret ι Y C).H) → ℝ → ℂ × ℂ → ℂ := fun h σ x =>
      match h with
      | ⟨true, .inl _⟩ => x.2 * σ
      | ⟨false, .inl _⟩ => x.1 * (1 - σ : ℝ)
      | ⟨true, .inr k⟩ => r k.2 σ (-(x.2 * σ), x.2 * (1 - σ : ℝ))
      | ⟨false, .inr k⟩ => r k.2 σ (x.1 * σ, -(x.1 * (1 - σ : ℝ)))
    refine ⟨r', fun h σ v hv x => ?_, fun σ h0 h1 x => ?_⟩
    · have e1 : ι† (ι v) = v := LinearMap.congr_fun hι v
      have e2 : ι† (Y (ι v)) = (σ : ℂ) • v := hv
      rcases h with ⟨_ | _, _ | k⟩
      · show ι† ((1 - Y) _) = (x.1 * (1 - σ : ℝ)) • v
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_add, map_sub, map_smul, hY.ap, e1, e2]
        push_cast; module
      · show (ret ι Y C).K k.2 ((1 - ι ∘ₗ ι†) ((1 - Y) _)) = r k.2 σ _ • v
        rw [← hr k.2 σ v hv]; congr 1
        simp only [LinearMap.sub_apply, Module.End.one_apply, comp_apply, map_add, map_sub, map_smul, hY.ap, e1, e2]
        push_cast; module
      · show ι† (Y _) = (x.2 * σ) • v
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_add, map_sub, map_smul, hY.ap, e1, e2]
        module
      · show (ret ι Y C).K k.2 ((1 - ι ∘ₗ ι†) (Y _)) = r k.2 σ _ • v
        rw [← hr k.2 σ v hv]; congr 1
        simp only [LinearMap.sub_apply, Module.End.one_apply, comp_apply, map_add, map_sub, map_smul, hY.ap, e1, e2]
        push_cast; module
    · have e : ∑ h : (ret ι Y (C + 1)).H, ‖r' h σ x‖ ^ 2
          = (‖x.2 * σ‖ ^ 2 + ∑ k, ‖r k σ (-(x.2 * σ), x.2 * (1 - σ : ℝ))‖ ^ 2)
            + (‖x.1 * (1 - σ : ℝ)‖ ^ 2 + ∑ k, ‖r k σ (x.1 * σ, -(x.1 * (1 - σ : ℝ)))‖ ^ 2) := by
        show ∑ h : (Σ _ : Bool, Unit ⊕ Σ _ : Unit, (ret ι Y C).H), ‖r' h σ x‖ ^ 2 = _
        simp only [Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_unique, r']
      have b1 := hb σ h0 h1 (-(x.2 * σ), x.2 * (1 - σ : ℝ))
      have b2 := hb σ h0 h1 (x.1 * σ, -(x.1 * (1 - σ : ℝ)))
      rw [e]
      simp only [pln, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at b1 b2 ⊢
      have q : (0 : ℝ) ≤ (3 / 4) ^ C := by positivity
      have u1 : 0 ≤ (3 / 4) ^ C * ‖x.1‖ ^ 2 * ((1 - σ) * (3 / 4 - σ)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      have u2 : 0 ≤ (3 / 4) ^ C * ‖x.2‖ ^ 2 * (σ * (σ - 1 / 4)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      rw [pow_succ]
      constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

/-- Plane coordinates after the outcome g. -/
def winC (n g : ℕ) (σ : ℝ) : ℂ × ℂ :=
  ((((√n)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, (win n j : ℂ) * (root n ^ g) ^ j * (rotc σ (1, 1) j).1,
   (((√n)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, (win n j : ℂ) * (root n ^ g) ^ j * (rotc σ (1, 1) j).2)
theorem pln_win (n g : ℕ) (θ : ℝ) : pln (Real.sin θ ^ 2) (winC n g (Real.sin θ ^ 2))
    = (‖amp1 n θ g‖ ^ 2 + ‖amp1 n (-θ) g‖ ^ 2) / (2 * n) := by
  set a := ∑ j ∈ range n, (win n j : ℂ) * (root n ^ g) ^ j * (rotc (Real.sin θ ^ 2) (1, 1) j).1 with ha
  set b := ∑ j ∈ range n, (win n j : ℂ) * (root n ^ g) ^ j * (rotc (Real.sin θ ^ 2) (1, 1) j).2 with hb
  have e1 : amp1 n θ g = a * Real.cos θ + Complex.I * (b * Real.sin θ) := by
    rw [amp1, ha, hb, sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cis_eq, ← (rotc_trig1 θ j).1, ← (rotc_trig1 θ j).2, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have e2 : amp1 n (-θ) g = a * Real.cos θ - Complex.I * (b * Real.sin θ) := by
    rw [amp1, ha, hb, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cis_eq, mul_neg, Real.cos_neg, Real.sin_neg, ← (rotc_trig1 θ j).1, ← (rotc_trig1 θ j).2,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [e1, e2, nadd, nsub, pln, ← Real.cos_sq']
  simp only [winC, ← ha, ← hb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_I,
    inv_sqrt_sq]
  ring

/-- The specification of Dephase. -/
theorem dephase_spec (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    Deph (ι† ∘ₗ Y ∘ₗ ι) ((3 / 4) ^ C) (Real.pi / (2 * n)) (dephase ι Y n C) := by
  obtain ⟨r, hr, hb⟩ := ret_spec hι hY C
  have pi : PIso ι := piso_of hι rfl
  have n0 : (0 : ℝ) < n := by positivity
  refine ⟨fun h σ => r h.2.1 σ (winC n (show Fin n from h.1) σ), fun h σ v hv => ?_, fun σ h0 h1 => ?_⟩
  · show (ret ι Y C).K h.2.1 (winK (Rot ι Y) n (show Fin n from h.1) (ι v)) = r h.2.1 σ _ • v
    rw [← hr h.2.1 σ v hv]; congr 1
    have t : ∀ j, (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v)
        + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := fun j => by rw [← rot_pow pi hY hv (1, 1) j]; simp
    simp only [winK, winC, LinearMap.smul_apply, LinearMap.sum_apply, t, smul_add, smul_smul,
      Finset.sum_add_distrib, ← Finset.sum_smul]
  · obtain ⟨θ, -, -, rfl⟩ := exists_angle (σ := σ) (by linarith) (by linarith)
    have e : ∀ c : ℝ → ℝ, ∑ h : (dephase ι Y n C).H,
        ‖r h.2.1 (Real.sin θ ^ 2) (winC n (show Fin n from h.1) (Real.sin θ ^ 2))‖ ^ 2 * c ((dephase ι Y n C).out h)
        = ∑ g ∈ range n, (∑ k, ‖r k (Real.sin θ ^ 2) (winC n g (Real.sin θ ^ 2))‖ ^ 2)
          * c (Real.sin (Real.pi * g / n) ^ 2) := fun c => by
      rw [← Fin.sum_univ_eq_sum_range (fun g => (∑ k, ‖r k (Real.sin θ ^ 2) (winC n g (Real.sin θ ^ 2))‖ ^ 2)
          * c (Real.sin (Real.pi * g / n) ^ 2)) n]
      show ∑ h : (Σ _ : Fin n, Σ _ : (ret ι Y C).H, Unit),
        ‖r h.2.1 (Real.sin θ ^ 2) (winC n h.1 (Real.sin θ ^ 2))‖ ^ 2 * c (Real.sin (Real.pi * (h.1 : ℕ) / n) ^ 2) = _
      simp only [Fintype.sum_sigma, Fintype.sum_unique, Finset.sum_mul]
    have e1 := e fun _ => 1
    simp only [mul_one] at e1
    have tot : ∑ g ∈ range n, pln (Real.sin θ ^ 2) (winC n g (Real.sin θ ^ 2)) = 1 := by
      simp only [pln_win, ← sum_div, sum_add_distrib, amp1_sum hn]; field_simp; ring
    rw [e1, e fun o => (o - Real.sin θ ^ 2) ^ 2]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_one (1 - (3 / 4 : ℝ) ^ C), ← tot, mul_sum]
      exact sum_le_sum fun g _ => by rw [tot]; exact (hb _ h0 h1 _).1
    · rw [← tot]; exact sum_le_sum fun g _ => (hb _ h0 h1 _).2
    · refine (sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hb _ h0 h1 _).2 (sq_nonneg _)).trans ?_
      have v1 := amp1_var hn θ
      have v2 := amp1_var hn (-θ)
      rw [Real.sin_neg, neg_sq] at v2
      simp only [pln_win, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
      rw [div_le_iff₀ (by positivity)]; linarith
end

end QuantumRewinding
