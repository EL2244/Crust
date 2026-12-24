import QuantumEngine.EntryStep
/-! Dephase at precision √ν̄/n, with a stop above energy 1. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section scalar
open Real
theorem rotc_perp (σ : ℝ) (j : ℕ) : rotc σ (σ, σ - 1) j = (σ * (rotc σ (1, 0) j).1 + σ * (rotc σ (1, 0) j).2,
    (σ - 1) * (rotc σ (1, 0) j).1 + σ * (rotc σ (1, 0) j).2) := by
  induction j with
  | zero => simp [rotc]
  | succ j ih => rw [rotc, ih, rotc]; ext <;> simp only <;> ring
theorem rotc_len (σ : ℝ) (x : ℝ × ℝ) (j : ℕ) :
    (rotc σ x j).1 ^ 2 * (1 - σ) + (rotc σ x j).2 ^ 2 * σ = x.1 ^ 2 * (1 - σ) + x.2 ^ 2 * σ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rotc, ← ih]; ring
theorem miss_le {n : ℕ} {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 3 / 4) (h : 1 ≤ (n : ℝ) ^ 2 * σ) : miss n σ ≤ 3 / 4 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h)
  have n0 : (0 : ℝ) < n := by positivity
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 (by linarith)
  have s0 : 0 ≤ sin (2 * θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have k : 1 ≤ n * sin (2 * θ) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [sin_two_mul, mul_pow, mul_pow, mul_pow, cos_sq']
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ (n : ℝ) ^ 2 * sin θ ^ 2 by positivity)]
  have s1 : 0 < sin (2 * θ) := s0.lt_of_ne fun e => by rw [← e] at k; norm_num at k
  have e := ssum_closed n θ
  have := sin_le_one ((4 * n + 2) * θ)
  have : n / 4 ≤ ssum n θ := by by_contra hc; push Not at hc; nlinarith
  rw [miss_eq hn, sub_le_comm, le_div_iff₀ n0]; linarith
theorem abs_sin_gap (a θ : ℝ) : (|sin a| - |sin θ|) ^ 2 ≤ sin (θ - a) ^ 2 := by
  have k : ∀ x y : ℝ, |sin x| - |sin y| ≤ |sin (x - y)| := fun x y => by
    have : |sin (x - y + y)| ≤ |sin (x - y)| + |sin y| := by
      rw [sin_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      exacts [mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _), mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)]
    rw [sub_add_cancel] at this; linarith
  have k2 := k a θ
  rw [← neg_sub θ a, sin_neg, abs_neg] at k2
  rw [← sq_abs (sin _)]
  exact sq_le_sq' (by linarith [k θ a]) (by linarith)
theorem amp1_var' {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    ∑ g ∈ range n, ‖amp1 n θ g‖ ^ 2 * (|sin (π * g / n)| - |sin θ|) ^ 2 ≤ n * (π / (2 * n)) ^ 2 := by
  have n0 : (0 : ℝ) < n := by positivity
  have P := parseval (root_prim hn) (cis_norm _) fun j => ((win n (j + 1) - win n j : ℝ) : ℂ) * cis ((2 * j + 3) * θ)
  simp only [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, win_diff hn] at P
  have key : ∀ g : ℕ, ‖amp1 n θ g‖ ^ 2 * (|sin (π * g / n)| - |sin θ|) ^ 2 ≤
      ‖∑ j ∈ range n, ((win n (j + 1) - win n j : ℝ) : ℂ) * cis ((2 * j + 3) * θ) * (root n ^ g) ^ j‖ ^ 2 / 4 := by
    intro g
    have s := shift_sum (n := n) (fun j : ℕ => (win n j * cis ((2 * j + 1) * θ)) * (root n ^ g) ^ j)
      (by simp [win_zero]) (by simp [win_top hn])
    have e : amp1 n θ g * (1 - cis (2 * θ) * root n ^ g) = root n ^ g *
        ∑ j ∈ range n, ((win n (j + 1) - win n j : ℝ) : ℂ) * cis ((2 * j + 3) * θ) * (root n ^ g) ^ j := by
      rw [mul_sub, mul_one]
      nth_rw 1 [amp1]
      rw [← s, amp1, sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have a1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
      have a2 : (2 * (j : ℝ) + 3) * θ = (2 * j + 1) * θ + 2 * θ := by ring
      rw [a1, a2, cis_add]; push_cast; ring
    have r : root n ^ g = cis (-(2 * (π * g / n))) := by rw [root, cis_pow]; congr 1; ring
    have e2 := congrArg (fun z => ‖z‖ ^ 2) e
    simp only [norm_mul, mul_pow] at e2
    rw [show ‖root n ^ g‖ = 1 by rw [r, cis_norm], one_pow, one_mul] at e2
    rw [← e2, r, ← cis_add, one_sub_cis, mul_div_assoc (‖amp1 n θ g‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ((abs_sin_gap _ _).trans_eq ?_) (sq_nonneg _)
    rw [← sub_eq_add_neg, ← mul_sub 2 θ, sin_sq_eq_half_sub]; ring
  refine (sum_le_sum fun g _ => key g).trans ?_
  rw [← sum_div, P]
  have : sin (π / (2 * n)) ^ 2 ≤ (π / (2 * n)) ^ 2 := sin_sq_le_sq
  nlinarith
theorem deph_arith {n : ℕ} (P t T : ℕ → ℝ) {s N η δ : ℝ} (s0 : 0 ≤ s) (η0 : 0 < η) (η1 : η ≤ 1) (δ0 : 0 ≤ δ)
    (t0 : ∀ g, 0 ≤ t g) (T0 : ∀ g, 0 ≤ T g) (T1 : ∀ g, T g ≤ P g) (T2 : ∀ g, s ≤ 1 → (1 - δ) * P g ≤ T g)
    (tot : ∑ g ∈ range n, P g = N) (var : ∑ g ∈ range n, P g * (t g - s) ^ 2 ≤ η ^ 2 / 4 * N) :
    (N - (∑ g ∈ range n, if t g ^ 2 ≤ 1 then T g else 0) + s ^ 2 * ∑ g ∈ range n, if t g ^ 2 ≤ 1 then T g else 0)
      ≤ (min (s ^ 2) 1 + (2 * η + δ)) * N ∧
    (∑ g ∈ range n, if t g ^ 2 ≤ 1 then T g * (t g ^ 2 - s ^ 2) ^ 2 else 0) ≤ η ^ 2 * (1 + s ^ 2) / 2 * N := by
  have P0 : ∀ g, 0 ≤ P g := fun g => (T0 g).trans (T1 g)
  have N0 : 0 ≤ N := tot ▸ sum_nonneg fun g _ => P0 g
  have am : ∀ d : ℝ, 2 * d ≤ η / 2 + 2 / η * d ^ 2 := fun d => by
    have : 0 ≤ 2 / η * (d - η / 2) ^ 2 := by positivity
    have e : 2 / η * (d - η / 2) ^ 2 = η / 2 + 2 / η * d ^ 2 - 2 * d := by field_simp; ring
    linarith
  have i0 : 0 ≤ 2 / η := by positivity
  constructor
  · have one : ∀ g, P g - (if t g ^ 2 ≤ 1 then T g else 0) + s ^ 2 * (if t g ^ 2 ≤ 1 then T g else 0)
        ≤ (min (s ^ 2) 1 + δ + η / 2) * P g + (2 / η + 1) * (P g * (t g - s) ^ 2) := fun g => by
      have v0 : 0 ≤ P g * (t g - s) ^ 2 := mul_nonneg (P0 g) (sq_nonneg _)
      have v1 := mul_nonneg i0 v0
      have v2 := mul_nonneg δ0 (P0 g)
      have v3 := mul_nonneg η0.le (P0 g)
      rcases le_total s 1 with h | h
      · have h2 : s ^ 2 ≤ 1 := by nlinarith
        rw [min_eq_left h2]
        split_ifs with c
        · nlinarith [T2 g h, mul_nonneg (sq_nonneg s) (sub_nonneg.2 (T1 g))]
        · have c1 : 1 ≤ t g := by by_contra k; push Not at k; exact c (by nlinarith [t0 g])
          have d : (1 - s) ^ 2 ≤ (t g - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          have := mul_le_mul_of_nonneg_right (show 1 - s ^ 2 ≤ η / 2 + 2 / η * (t g - s) ^ 2 by
            nlinarith [am (1 - s), mul_le_mul_of_nonneg_left d i0, sq_nonneg (1 - s)]) (P0 g)
          nlinarith
      · have h2 : 1 ≤ s ^ 2 := by nlinarith
        rw [min_eq_right h2]
        split_ifs with c
        · have c1 : t g ≤ 1 := by by_contra k; push Not at k; nlinarith
          have d : (s - 1) ^ 2 ≤ (t g - s) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right (show s ^ 2 - 1 ≤ η / 2 + (2 / η + 1) * (t g - s) ^ 2 by
            nlinarith [am (s - 1), mul_le_mul_of_nonneg_left d i0]) (P0 g)
          nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (T1 g))]
        · nlinarith
    have a := sum_le_sum fun g (_ : g ∈ range n) => one g
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, tot] at a
    have b := mul_le_mul_of_nonneg_left var (show 0 ≤ 2 / η + 1 by positivity)
    have e : (2 / η + 1) * (η ^ 2 / 4 * N) = (η / 2 + η ^ 2 / 4) * N := by field_simp; ring
    nlinarith [mul_nonneg η0.le N0, mul_nonneg (mul_nonneg η0.le N0) (sub_nonneg.2 η1)]
  · refine (sum_le_sum (g := fun g => 2 * (1 + s ^ 2) * (P g * (t g - s) ^ 2)) fun g _ => ?_).trans ?_
    · have v0 : 0 ≤ P g * (t g - s) ^ 2 := mul_nonneg (P0 g) (sq_nonneg _)
      split_ifs with c
      · have k : (t g + s) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_nonneg (t g - s)]
        calc _ ≤ P g * (t g ^ 2 - s ^ 2) ^ 2 := mul_le_mul_of_nonneg_right (T1 g) (sq_nonneg _)
          _ = (t g + s) ^ 2 * (P g * (t g - s) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right k v0
      · positivity
    · rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left var (by positivity)).trans_eq (by ring)
end scalar

/-- Up to R times: measure ιι†; on 0 apply Rot^j for a uniform j in 1..n.  Only returning histories are listed. -/
def retRot (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (n : ℕ) : ℕ → Prog F E Unit
  | 0 => Prog.stop
  | R + 1 => (Prog.one () ι†).add ((Prog.meas (fun _ : Fin n => ()) fun j =>
      (((√n)⁻¹ : ℝ) : ℂ) • (Rot ι Y ^ ((j : ℕ) + 1) * (1 - ι ∘ₗ ι†))).bind fun _ => retRot ι Y n R)
/-- e' = ν̄ sin²(πg/n). -/
def eo (ν : ℝ) (n g : ℕ) : ℝ := ν * Real.sin (Real.pi * g / n) ^ 2
/-- Dephase: the sine window, stop if e' > 1, return to the image of ι. -/
def dph (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (ν : ℝ) (n n' R : ℕ) : Prog F E ℝ :=
  (Prog.meas (fun g : Fin n => eo ν n g) fun g => if eo ν n g ≤ 1 then winK (Rot ι Y) n g else 0).bind fun e =>
    (retRot ι Y n' (R + 1)).bind fun _ => Prog.one e 1
def rotC (σ : ℝ) (x : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => x
  | j + 1 => ((1 - 2 * σ) * (rotC σ x j).1 - 2 * σ * (rotC σ x j).2, 2 * (1 - σ) * (rotC σ x j).1 + (1 - 2 * σ) * (rotC σ x j).2)
def al (θ : ℝ) (x : ℂ × ℂ) : ℂ := x.1 * Real.cos θ + Complex.I * (x.2 * Real.sin θ)
theorem al_rot (θ : ℝ) (x : ℂ × ℂ) (j : ℕ) : al θ (rotC (Real.sin θ ^ 2) x j) = cis (2 * θ) ^ j * al θ x := by
  induction j with
  | zero => simp [rotC]
  | succ j ih =>
    have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq θ
    rw [pow_succ' (cis _), mul_assoc, ← ih, rotC, cis_eq, Real.cos_two_mul, Real.sin_two_mul]
    simp only [al, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_one]
    generalize (rotC (Real.sin θ ^ 2) x j).1 = a
    generalize (rotC (Real.sin θ ^ 2) x j).2 = b
    generalize (Real.sin θ : ℂ) = s at *
    generalize (Real.cos θ : ℂ) = c at *
    linear_combination (-(2 * a * c + 2 * Complex.I * s * a + 2 * Complex.I * s * b)) * h - 2 * s ^ 2 * c * b * Complex.I_mul_I
theorem pln_al (θ : ℝ) (x : ℂ × ℂ) : pln (Real.sin θ ^ 2) x = (‖al θ x‖ ^ 2 + ‖al (-θ) x‖ ^ 2) / 2 := by
  rw [al, al, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, mul_neg, ← sub_eq_add_neg, nadd, nsub, pln,
    ← Real.cos_sq']
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_I]
  ring
def winX (n g : ℕ) (σ : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  ((((√n)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, (win n j : ℂ) * (root n ^ g) ^ j * (rotC σ x j).1,
   (((√n)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, (win n j : ℂ) * (root n ^ g) ^ j * (rotC σ x j).2)
theorem al_win (n g : ℕ) (θ : ℝ) (x : ℂ × ℂ) :
    ‖al θ (winX n g (Real.sin θ ^ 2) x)‖ ^ 2 = ‖amp1 n θ g‖ ^ 2 * ‖al θ x‖ ^ 2 / n := by
  have e : al θ (winX n g (Real.sin θ ^ 2) x) * cis θ = (((√n)⁻¹ : ℝ) : ℂ) * (amp1 n θ g * al θ x) := by
    have : ∀ j : ℕ, cis ((2 * j + 1) * θ) * al θ x = al θ (rotC (Real.sin θ ^ 2) x j) * cis θ := fun j => by
      rw [al_rot, cis_pow, mul_right_comm, ← cis_add]; congr 2; ring
    rw [amp1, sum_mul, sum_congr rfl (g := fun j => (win n j : ℂ) * (root n ^ g) ^ j *
      (al θ (rotC (Real.sin θ ^ 2) x j) * cis θ)) fun j _ => by rw [← this]; ring]
    simp only [al, winX, mul_sum, sum_mul, add_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have := congrArg (fun z => ‖z‖ ^ 2) e
  simp only [norm_mul, mul_pow, cis_norm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq] at this
  rw [this]; ring
theorem pln_winX (n g : ℕ) (θ : ℝ) (x : ℂ × ℂ) : pln (Real.sin θ ^ 2) (winX n g (Real.sin θ ^ 2) x)
    = (‖amp1 n θ g‖ ^ 2 * ‖al θ x‖ ^ 2 + ‖amp1 n (-θ) g‖ ^ 2 * ‖al (-θ) x‖ ^ 2) / (2 * n) := by
  have := al_win n g (-θ) x
  rw [Real.sin_neg, neg_sq] at this
  rw [pln_al, al_win, this]; ring

section
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y)
include hι hY
theorem rot_powC {σ : ℝ} {v : E} (hv : (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v) (x : ℂ × ℂ) (j : ℕ) :
    (Rot ι Y ^ j) (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = (rotC σ x j).1 • (1 - Y) (ι v) + (rotC σ x j).2 • Y (ι v) := by
  have h1 : ι (ι† (Y (ι v))) = (σ : ℂ) • ι v := by rw [← map_smul, ← hv]; rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [Rot, rotC, two_mul, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.one_apply, comp_apply, map_add, map_sub, map_smul, hY.ap, h1, (piso_of hι rfl).ap]
    module
theorem retRot_spec {n : ℕ} (hn : 0 < n) (R : ℕ) : ∃ r : (retRot ι Y n R).H → ℝ → ℂ × ℂ → ℂ,
    (∀ h (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → ∀ x : ℂ × ℂ,
      (retRot ι Y n R).K h (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = r h σ x • v) ∧
    ∀ σ x, ∑ h, ‖r h σ x‖ ^ 2 = pln σ x
      - if R = 0 then pln σ x else ‖x.1 - x.2‖ ^ 2 * (σ * (1 - σ)) * miss n σ ^ (R - 1) := by
  induction R with
  | zero => exact ⟨fun h => h.elim, fun h => h.elim, fun σ x => (sum_eq_zero fun h _ => h.elim).trans (by simp)⟩
  | succ R ih =>
    obtain ⟨r, hr, hb⟩ := ih
    let y : ℝ → ℂ × ℂ → ℕ → ℂ × ℂ := fun σ x j => ((((√n)⁻¹ : ℝ) : ℂ) * (x.1 - x.2) * (rotc σ (σ, σ - 1) (j + 1)).1,
      (((√n)⁻¹ : ℝ) : ℂ) * (x.1 - x.2) * (rotc σ (σ, σ - 1) (j + 1)).2)
    let r' : (Unit ⊕ Σ _ : Fin n, (retRot ι Y n R).H) → ℝ → ℂ × ℂ → ℂ := fun h σ x =>
      match h with
      | .inl _ => x.1 * (1 - σ : ℝ) + x.2 * σ
      | .inr k => r k.2 σ (y σ x k.1)
    refine ⟨r', fun h σ v hv x => ?_, fun σ x => ?_⟩
    · have e1 : ι† (ι v) = v := LinearMap.congr_fun hι v
      have e2 : ι† (Y (ι v)) = (σ : ℂ) • v := hv
      rcases h with _ | ⟨j, k⟩
      · show ι† _ = (x.1 * (1 - σ : ℝ) + x.2 * σ) • v
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_add, map_sub, map_smul, e1, e2]
        push_cast; module
      · change Fin n at j
        show (retRot ι Y n R).K k ((((√n)⁻¹ : ℝ) : ℂ) • (Rot ι Y ^ ((j : ℕ) + 1)) ((1 - ι ∘ₗ ι†) _)) = r k σ (y σ x j) • v
        rw [← hr k σ v hv]; congr 1
        have e3 : (1 - ι ∘ₗ ι†) (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v))
            = (x.1 - x.2) • (((σ : ℝ) : ℂ) • (1 - Y) (ι v) + ((σ - 1 : ℝ) : ℂ) • Y (ι v)) := by
          simp only [LinearMap.sub_apply, Module.End.one_apply, comp_apply, map_add, map_sub, map_smul, e1, e2]
          push_cast; module
        rw [e3, map_smul, rot_pow (piso_of hι rfl) hY hv (σ, σ - 1)]
        simp only [y, smul_add, smul_smul, mul_assoc]
    · have n0 : (n : ℝ) ≠ 0 := by positivity
      have a : ‖x.1 * (1 - σ : ℝ) + x.2 * σ‖ ^ 2 = pln σ x - ‖x.1 - x.2‖ ^ 2 * (σ * (1 - σ)) := by
        simp only [pln, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
        ring
      have b : ∀ j, pln σ (y σ x j) = (n : ℝ)⁻¹ * (‖x.1 - x.2‖ ^ 2 * (σ * (1 - σ))) := fun j => by
        have := rotc_len σ (σ, σ - 1) (j + 1)
        simp only [pln, y, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq]
        linear_combination (n : ℝ)⁻¹ * ‖x.1 - x.2‖ ^ 2 * this
      have c : ∀ j, ‖(y σ x j).1 - (y σ x j).2‖ ^ 2 = (n : ℝ)⁻¹ * ‖x.1 - x.2‖ ^ 2 * (rotc σ (1, 0) (j + 1)).1 ^ 2 := fun j => by
        simp only [y, ← mul_sub, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_sqrt_sq, rotc_perp]
        ring
      show ∑ h : (Unit ⊕ Σ _ : Fin n, (retRot ι Y n R).H), ‖r' h σ x‖ ^ 2 = _
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma, r', hb, a, b, c]
      cases R with
      | zero => simp
      | succ R =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← sum_mul, ← mul_sum, Fin.sum_univ_eq_sum_range fun j => (rotc σ (1, 0) (j + 1)).1 ^ 2, pow_succ (miss n σ)]
        nth_rw 3 [miss]
        field_simp; ring
/-- The Dephase bound on the plane of an eigenvector, from any vector x of the plane; λ = νσ. -/
theorem dph_spec {ν e0 η : ℝ} {n n' : ℕ} (R : ℕ) (hν : 2 ≤ ν) (hn : 2 ≤ n) (hη : Real.pi * √ν / n ≤ η) (η1 : η ≤ 1)
    (hn' : ν ≤ (n' : ℝ) ^ 2 * e0) : ∃ r : (dph ι Y ν n n' R).H → ℝ → ℂ × ℂ → ℂ,
    (∀ h (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → ∀ x : ℂ × ℂ,
      (dph ι Y ν n n' R).K h (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = r h σ x • v) ∧
    ∀ σ, 0 ≤ σ → σ ≤ 1 → e0 ≤ ν * σ → ∀ x, ∑ h, ‖r h σ x‖ ^ 2 ≤ pln σ x ∧
      pln σ x - ∑ h, ‖r h σ x‖ ^ 2 + ν * σ * ∑ h, ‖r h σ x‖ ^ 2 ≤ (min (ν * σ) 1 + (2 * η + (3 / 4) ^ R)) * pln σ x ∧
      ∑ h, ‖r h σ x‖ ^ 2 * ((dph ι Y ν n n' R).out h - ν * σ) ^ 2 ≤ η ^ 2 * (1 + ν * σ) / 2 * pln σ x := by
  have np : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn'; linarith)
  obtain ⟨r, hr, hb⟩ := retRot_spec hι hY np (R + 1)
  have n0 : (0 : ℝ) < n := by positivity
  have ν0 : 0 < ν := by linarith
  have η0 : 0 < η := lt_of_lt_of_le (by have := Real.pi_pos; positivity) hη
  refine ⟨fun h σ x => if eo ν n (show Fin n from h.1) ≤ 1 then r h.2.1 σ (winX n (show Fin n from h.1) σ x) else 0,
    fun h σ v hv x => ?_, fun σ h0 h1 he x => ?_⟩
  · show (retRot ι Y n' (R + 1)).K h.2.1 ((if eo ν n (show Fin n from h.1) ≤ 1 then winK (Rot ι Y) n (show Fin n from h.1) else 0) _)
      = (if eo ν n (show Fin n from h.1) ≤ 1 then r h.2.1 σ (winX n (show Fin n from h.1) σ x) else 0) • v
    split_ifs
    · rw [← hr h.2.1 σ v hv]; congr 1
      simp only [winK, winX, LinearMap.smul_apply, LinearMap.sum_apply, rot_powC hι hY hv, smul_add, smul_smul,
        Finset.sum_add_distrib, ← Finset.sum_smul]
    · simp
  · obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 h1
    set T : ℕ → ℝ := fun g => ∑ k, ‖r k (Real.sin θ ^ 2) (winX n g (Real.sin θ ^ 2) x)‖ ^ 2 with hT
    have e : ∀ c : ℝ → ℝ, ∑ h : (dph ι Y ν n n' R).H, ‖if eo ν n (show Fin n from h.1) ≤ 1 then
        r h.2.1 (Real.sin θ ^ 2) (winX n (show Fin n from h.1) (Real.sin θ ^ 2) x) else 0‖ ^ 2 * c ((dph ι Y ν n n' R).out h)
        = ∑ g ∈ range n, if eo ν n g ≤ 1 then T g * c (eo ν n g) else 0 := fun c => by
      rw [← Fin.sum_univ_eq_sum_range (fun g => if eo ν n g ≤ 1 then T g * c (eo ν n g) else 0) n]
      show ∑ h : (Σ _ : Fin n, Σ _ : (retRot ι Y n' (R + 1)).H, Unit), ‖if eo ν n h.1 ≤ 1 then
        r h.2.1 (Real.sin θ ^ 2) (winX n h.1 (Real.sin θ ^ 2) x) else 0‖ ^ 2 * c (eo ν n h.1) = _
      simp only [Fintype.sum_sigma, Fintype.sum_unique]
      exact sum_congr rfl fun g _ => by split_ifs <;> simp [hT, sum_mul]
    have e1 := e fun _ => 1
    simp only [mul_one] at e1
    rw [e1, e fun o => (o - ν * Real.sin θ ^ 2) ^ 2]
    have sq : ∀ a : ℝ, (√ν * |Real.sin a|) ^ 2 = ν * Real.sin a ^ 2 := fun a => by rw [mul_pow, Real.sq_sqrt ν0.le, sq_abs]
    have w0 : 0 ≤ Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := mul_nonneg h0 (by linarith)
    have T1 : ∀ g, T g ≤ pln (Real.sin θ ^ 2) (winX n g (Real.sin θ ^ 2) x) := fun g => by
      have := miss_nonneg n' (Real.sin θ ^ 2)
      simp only [hT, hb, Nat.succ_ne_zero, if_false]
      exact sub_le_self _ (by positivity)
    have tot : ∑ g ∈ range n, pln (Real.sin θ ^ 2) (winX n g (Real.sin θ ^ 2) x) = pln (Real.sin θ ^ 2) x := by
      simp only [pln_winX, ← sum_div, sum_add_distrib, ← sum_mul, amp1_sum hn]
      rw [pln_al]; field_simp
    have k := deph_arith (n := n) _ (fun g => √ν * |Real.sin (Real.pi * g / n)|) T (s := √ν * |Real.sin θ|) (δ := (3 / 4) ^ R)
      (by positivity) η0 η1 (by positivity) (fun _ => by positivity) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) T1
      (fun g s1 => by
        have l1 : ν * Real.sin θ ^ 2 ≤ 1 := by rw [← sq]; exact pow_le_one₀ (by positivity) s1
        have m := miss_le (n := n') h0 (by nlinarith) (le_of_mul_le_mul_left (a := ν) (by
          nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (n' : ℝ))]) ν0)
        obtain ⟨r1, -, b1⟩ := retRot_spec hι hY np 1
        have d := b1 (Real.sin θ ^ 2) (winX n g (Real.sin θ ^ 2) x)
        simp only [one_ne_zero, if_false, Nat.sub_self, pow_zero, mul_one] at d
        have d0 := sub_nonneg.1 (d ▸ sum_nonneg fun _ _ => sq_nonneg _)
        have := mul_le_mul d0 (pow_le_pow_left₀ (miss_nonneg _ _) m R) (pow_nonneg (miss_nonneg _ _) _)
          (le_trans (by positivity) d0)
        simp only [hT, hb, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        linarith) tot (by
        have v1 := mul_le_mul_of_nonneg_left (amp1_var' hn θ) (sq_nonneg ‖al θ x‖)
        have v2 := mul_le_mul_of_nonneg_left (amp1_var' hn (-θ)) (sq_nonneg ‖al (-θ) x‖)
        rw [Real.sin_neg, abs_neg] at v2
        have q : ν * (Real.pi / (2 * n)) ^ 2 ≤ η ^ 2 / 4 := by
          have := pow_le_pow_left₀ (by have := Real.pi_pos; positivity) hη 2
          rw [div_pow, mul_pow, Real.sq_sqrt ν0.le] at this
          exact le_of_eq_of_le (by field_simp; ring) (div_le_div_of_nonneg_right this (by norm_num))
        refine le_trans ?_ (mul_le_mul_of_nonneg_right q (by rw [pln_al]; positivity))
        refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left (add_le_add v1 v2) (show 0 ≤ ν / (2 * n) by positivity)).trans_eq
          (by rw [pln_al]; field_simp))
        simp only [pln_winX, ← mul_sub, mul_pow, Real.sq_sqrt ν0.le, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun g _ => by ring)
    simp only [sq] at k
    refine ⟨?_, k.1, k.2⟩
    rw [← tot]
    exact sum_le_sum fun g _ => by
      split_ifs; exacts [T1 g, (sum_nonneg fun _ _ => sq_nonneg _).trans (T1 g)]
omit hι hY in
theorem dph_out {ν : ℝ} (hν : 0 ≤ ν) (n n' R : ℕ) (h) (y : F) (ne : (dph ι Y ν n n' R).K h y ≠ 0) :
    0 ≤ (dph ι Y ν n n' R).out h ∧ (dph ι Y ν n n' R).out h ≤ 1 := by
  refine ⟨mul_nonneg hν (sq_nonneg _), ?_⟩
  by_contra c
  refine ne ?_
  show (retRot ι Y n' (R + 1)).K h.2.1 ((if eo ν n (show Fin n from h.1) ≤ 1 then winK (Rot ι Y) n (show Fin n from h.1) else 0) y) = 0
  split_ifs with k
  exacts [absurd k c, by simp]
end

end QueryEngine
