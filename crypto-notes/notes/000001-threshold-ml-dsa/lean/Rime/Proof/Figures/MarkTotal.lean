import Rime.Proof.Figures.MarkBase
noncomputable section
namespace Rime.Constants
open Real Shared.Games
open scoped ENNReal

theorem mark_shortfall {φ a g : ℝ} (hφ : φ < 1) (ha : 0 < a) (hg : 0 < g) :
    max (min 1 a - 1 + max (φ - a * g) 0) 0 ≤ max (φ - g) 0 := by
  have h1 := le_max_left (φ - g) 0
  have h2 := le_max_right (φ - g) 0
  refine max_le ?_ h2
  rcases le_total 1 a with h | h
  · rw [min_eq_left h, sub_self, zero_add]
    exact max_le (by nlinarith) h2
  · rw [min_eq_right h]
    rcases le_total (φ - a * g) 0 with k | k
    · rw [max_eq_right k]; linarith
    · rw [max_eq_left k]
      rcases le_total g 1 with j | j <;> nlinarith

theorem mark_sub_le_of {e d : ℝ} {k : ℝ≥0∞} (hd : 0 ≤ d) (h : ENNReal.ofReal e ≤ k + .ofReal d) : ENNReal.ofReal (e - d) ≤ k := by
  rw [ENNReal.ofReal_sub _ hd]; exact tsub_le_iff_right.2 h
theorem mark_le_add_of {e r ε : ℝ} {k : ℝ≥0∞} (hk : k ≠ ⊤) (hε : 0 ≤ ε) (h : e ≤ k.toReal + (max r 0 + ε)) :
    ENNReal.ofReal e ≤ k + (.ofReal r + .ofReal ε) := by
  rw [← mark_ofReal_max r, ← ENNReal.ofReal_add (le_max_right _ _) hε, ← ENNReal.ofReal_toReal hk,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (add_nonneg (le_max_right _ _) hε)]
  exact ENNReal.ofReal_le_ofReal h

theorem scale_facts {s D β w : ℝ} (s0 : 0 ≤ s) (D0 : 0 ≤ D) (DB : D ≤ β) (hβ : β ≤ 1 / 8) (w0 : 0 ≤ w) (up : 2 ^ 28 * s ≤ D)
    (low : D - w ≤ 2 ^ 28 * s) : s ≤ 2 ^ (-28 : ℤ) ∧ 2 ^ 55 * s ^ 2 ≤ D ^ 2 / 2 ∧ D ^ 2 / 2 - β * w ≤ 2 ^ 55 * s ^ 2 ∧
      (s * √((2 : ℝ) ^ 56 + 4)) ^ 2 = 2 ^ 56 * s ^ 2 + 4 * s ^ 2 ∧ s * √((2 : ℝ) ^ 56 + 4) ≤ β * √(1 + (2 : ℝ) ^ (-54 : ℤ)) := by
  have t0 : 0 ≤ 2 ^ 28 * s := by positivity
  have e : 2 ^ 55 * s ^ 2 = (2 ^ 28 * s) ^ 2 / 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zpow_neg, ← one_div, le_div_iff₀ (by positivity)]; norm_num at up ⊢; linarith
  · rw [e]; generalize 2 ^ 28 * s = t at *; nlinarith
  · rw [e]; generalize 2 ^ 28 * s = t at *; nlinarith
  · rw [mul_pow, sq_sqrt (by positivity)]; ring
  · rw [mark_root_up, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

section
variable (hP : Puts) {φ a s D w z δ ε b B : ℝ} {k : ℤ → ℝ≥0∞} (hk : ∀ xi, k xi ≠ ⊤) (a0 : 0 < a) (φ0 : 0 ≤ φ) (δ0 : 0 ≤ δ)
  (ε0 : 0 ≤ ε) (b0 : 0 ≤ b) (bB : b ≤ B) (bsq : b ^ 2 = 2 ^ 56 * s ^ 2 + 4 * s ^ 2)
include hP hk a0 φ0 δ0 ε0 b0 bB bsq
theorem total_high (φ1 : φ < 1) (sq : D ^ 2 / 2 + w - z ≤ 2 ^ 55 * s ^ 2)
    (A : avg xiLaw (fun x => .ofReal (φ - exp (-D ^ 2 / 2 - w - s * x))) ≤ .ofReal ((1 + δ) * put φ (-D ^ 2 / 2 - w - 2 * s ^ 2) b))
    (h : ∀ xi : ℤ, min 1 a - max (min 1 a - 1 + max (φ - a * exp (-D ^ 2 / 2 - w - s * xi)) 0) 0 - ε ≤ (k xi).toReal) :
    ENNReal.ofReal (min 1 a) ≤ avg xiLaw k + .ofReal ((1 + δ) * put φ (-z - B ^ 2 / 2) B + ε) := by
  have p1 : put φ (-D ^ 2 / 2 - w - 2 * s ^ 2) b ≤ put φ (-z - B ^ 2 / 2) B :=
    ((hP _ (-z - b ^ 2 / 2) _ b b φ0 b0 b0).1 (by linarith)).1.trans ((hP _ (-z) 0 b B φ0 b0 (b0.trans bB)).2.2.2.2.1 bB).1
  have p0 := (hP _ (-D ^ 2 / 2 - w - 2 * s ^ 2) 0 b b φ0 b0 b0).2.2.1
  calc ENNReal.ofReal (min 1 a) = avg xiLaw fun _ => .ofReal (min 1 a) := (mark_avg_const _ _).symm
    _ ≤ avg xiLaw fun xi => k xi + (.ofReal (φ - exp (-D ^ 2 / 2 - w - s * xi)) + .ofReal ε) :=
      mark_avg_mono _ fun xi => mark_le_add_of (hk xi) ε0 (by linarith [h xi, mark_shortfall φ1 a0 (exp_pos (-D ^ 2 / 2 - w - s * xi))])
    _ ≤ _ := by
      rw [mark_avg_add, mark_avg_add, mark_avg_const]
      refine add_le_add le_rfl ((add_le_add A le_rfl).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) ε0]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem total_low (a1 : a ≤ 1) (aφ : a ≤ φ) (δ1 : δ ≤ 1) (w0 : 0 ≤ w) (z0 : 0 ≤ z) (sq : D ^ 2 / 2 + w - z ≤ 2 ^ 55 * s ^ 2)
    (sq' : 2 ^ 55 * s ^ 2 ≤ D ^ 2 / 2)
    (A : avg xiLaw (fun x => .ofReal (φ * exp (-D ^ 2 / 2 - s * x) - 1)) ≤ .ofReal ((1 + δ) * call φ (-D ^ 2 / 2 - 2 * s ^ 2) b))
    (G : .ofReal ((1 - δ) * exp (2 ^ 55 * s ^ 2)) ≤ avg xiLaw fun x => .ofReal (exp (-s * x)))
    (h : ∀ xi : ℤ, min 1 (a * exp (-D ^ 2 / 2 - w - s * xi)) - ε ≤ (k xi).toReal) :
    ENNReal.ofReal a ≤ avg xiLaw k + .ofReal ((1 + δ) * call φ (0 - B ^ 2 / 2) B + z + (δ + ε)) := by
  have c1 : call φ (-D ^ 2 / 2 - 2 * s ^ 2) b ≤ call φ (0 - B ^ 2 / 2) B :=
    ((hP _ _ (0 - b ^ 2 / 2) b b φ0 b0 b0).1 (by linarith)).2.trans ((hP _ 0 0 b B φ0 b0 (b0.trans bB)).2.2.2.2.1 bB).2
  have c0 := (hP φ (-D ^ 2 / 2 - 2 * s ^ 2) 0 b b φ0 b0 b0).2.2.2.1
  have lo : a - z - δ ≤ a * exp (-D ^ 2 / 2 - w) * ((1 - δ) * exp (2 ^ 55 * s ^ 2)) := by
    have : 1 - z ≤ exp (-D ^ 2 / 2 - w) * exp (2 ^ 55 * s ^ 2) := by
      rw [← exp_add]; linarith [add_one_le_exp (-D ^ 2 / 2 - w + 2 ^ 55 * s ^ 2)]
    have k : a * (1 - δ) * (1 - z) ≤ a * (1 - δ) * (exp (-D ^ 2 / 2 - w) * exp (2 ^ 55 * s ^ 2)) :=
      mul_le_mul_of_nonneg_left this (by nlinarith)
    have j : a - z - δ ≤ a * (1 - δ) * (1 - z) := by nlinarith [mul_nonneg (mul_nonneg δ0 z0) a0.le]
    exact j.trans (k.trans (le_of_eq (by ring)))
  have key : ENNReal.ofReal (a - z - δ) ≤ avg xiLaw k + (.ofReal ((1 + δ) * call φ (-D ^ 2 / 2 - 2 * s ^ 2) b) + .ofReal ε) :=
    calc _ ≤ ENNReal.ofReal (a * exp (-D ^ 2 / 2 - w)) * .ofReal ((1 - δ) * exp (2 ^ 55 * s ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal lo
      _ ≤ avg xiLaw fun xi : ℤ => ENNReal.ofReal (a * exp (-D ^ 2 / 2 - w - s * xi)) := by
          refine (mul_le_mul' le_rfl G).trans (le_of_eq ?_)
          rw [← mark_avg_mul]; congr 1; funext xi
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]; congr 3; ring
      _ ≤ avg xiLaw fun xi => k xi + (.ofReal (φ * exp (-D ^ 2 / 2 - s * xi) - 1) + .ofReal ε) := by
          refine mark_avg_mono _ fun xi => mark_le_add_of (hk xi) ε0 ?_
          have h := h xi
          have j : a * exp (-D ^ 2 / 2 - w - s * xi) ≤ φ * exp (-D ^ 2 / 2 - s * xi) :=
            mul_le_mul aφ (exp_le_exp.2 (by linarith)) (exp_pos _).le φ0
          have j1 := le_max_left (φ * exp (-D ^ 2 / 2 - s * xi) - 1) 0
          have j2 := le_max_right (φ * exp (-D ^ 2 / 2 - s * xi) - 1) 0
          rcases le_total 1 (a * exp (-D ^ 2 / 2 - w - s * xi)) with i | i
          · rw [min_eq_left i] at h; linarith
          · rw [min_eq_right i] at h; linarith
      _ ≤ _ := by rw [mark_avg_add, mark_avg_add, mark_avg_const]; exact add_le_add le_rfl (add_le_add A le_rfl)
  calc ENNReal.ofReal a ≤ .ofReal (a - z - δ) + .ofReal (z + δ) :=
        (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    _ ≤ _ := by
      refine (add_le_add key le_rfl).trans ?_
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity) ε0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by nlinarith))
end

theorem low_upper {a s D : ℝ} {k : ℤ → ℝ≥0∞} (a0 : 0 < a) (sq' : 2 ^ 55 * s ^ 2 ≤ D ^ 2 / 2)
    (G : avg xiLaw (fun x => .ofReal (exp (-s * x))) ≤ .ofReal (exp (2 ^ 55 * s ^ 2)))
    (h : ∀ xi : ℤ, k xi ≤ .ofReal (a * exp (-D ^ 2 / 2 - s * xi))) : avg xiLaw k ≤ .ofReal a :=
  calc _ ≤ avg xiLaw fun xi : ℤ => ENNReal.ofReal (a * exp (-D ^ 2 / 2)) * .ofReal (exp (-s * xi)) := mark_avg_mono _ fun xi => by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
        exact (h xi).trans (le_of_eq (by congr 3; ring))
    _ ≤ ENNReal.ofReal (a * exp (-D ^ 2 / 2)) * .ofReal (exp (2 ^ 55 * s ^ 2)) := by rw [mark_avg_mul]; exact mul_le_mul' le_rfl G
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right a0.le (exp_le_one_iff.2 (by linarith)))

theorem mark_exponent {P : Place} (hZ : (0 : ℝ) < P.Z) {Q : ℤ} {s D : ℝ} (S : Scale P Q s D) (E xi : ℤ) (w : ℝ) :
    exp (-((E + P.Qb - Q : ℤ) : ℝ) / P.Z - s * xi) = exp (-(E : ℝ) / P.Z) * exp (-D ^ 2 / 2 - s * xi) ∧
    exp (-((E + P.Qb - Q : ℤ) : ℝ) / P.Z - s * xi - w) = exp (-(E : ℝ) / P.Z) * exp (-D ^ 2 / 2 - w - s * xi) := by
  constructor <;> (rw [← exp_add, S.sq]; congr 1; push_cast; field_simp; ring)

theorem total (hC : Counts) (hB : Between) (hP : Puts) : Total := by
  intro ℓ hℓ P hp c N hQ0 hQ x
  obtain ⟨f, fl⟩ := places_fine ℓ hℓ P hp
  have hZ : (0 : ℝ) < P.Z := f.Z_pos
  have S := scale_of hZ hQ0 (energy_lt hℓ hp hQ).2
  have hφ := phi_pos fl
  have hb := bf_le f fl
  have t88 : (0 : ℝ) < 2 ^ (-88 : ℤ) := by positivity
  have hφ1 : phi P + 2 ^ (-88 : ℤ) < 1 :=
    lt_of_lt_of_le (lt_mul_of_one_lt_right (add_pos hφ t88) f.one_lt_M) (phi_M f fl)
  have w0 : (0 : ℝ) ≤ 1 / (2 ^ 32 * P.Z) := by positivity
  obtain ⟨s28, sq1, sq2, bsq, bB⟩ := scale_facts S.s0 S.D0 S.DB hb.2 w0 S.up S.low
  have hz : (1 + bf P) / (2 ^ 32 * P.Z) = 1 / (2 ^ 32 * P.Z) + bf P * (1 / (2 ^ 32 * P.Z)) := by ring
  have z0 : 0 ≤ (1 + bf P) / (2 ^ 32 * P.Z) := by have := hb.1; positivity
  have d0 := (dOpen_le f fl hP).1
  have δ0 : (0 : ℝ) ≤ 2 ^ (-100 : ℤ) := by positivity
  have ε0 : (0 : ℝ) ≤ 2 ^ (-63 : ℤ) := by positivity
  have d62 : (2 : ℝ) ^ (-100 : ℤ) + 2 ^ (-63 : ℤ) ≤ 2 ^ (-62 : ℤ) := by norm_num
  have δ1 : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 := by norm_num
  have b0 := mul_nonneg S.s0 (sqrt_nonneg ((2 : ℝ) ^ 56 + 4))
  have cast : ((2 * ((1 : ℕ) : ℤ) * cross c N x + energy c N + (ofPlace ℓ P).L : ℤ) : ℝ) =
      ((2 * cross c N x + energy c N + P.lnMZ : ℤ) : ℝ) := by simp [ofPlace]
  have X := mark_exponent hZ S (2 * cross c N x + energy c N + P.lnMZ)
  simp only [cast, mark_verdictLaw_eq]
  rcases (hC ℓ hℓ P hp (2 * cross c N x + energy c N + P.lnMZ) (energy c N) hQ0 S.lt).2 with C | ⟨he, C⟩
  · refine ⟨mark_sub_le_of d0 ((total_high (z := (1 + bf P) / (2 ^ 32 * P.Z)) hP (fun _ => PMF.apply_ne_top _ _) (exp_pos _) hφ.le δ0 ε0 b0 bB bsq
      (lt_trans (lt_add_of_pos_right _ t88) hφ1) (by rw [hz]; linarith only [sq2]) (hB _ _ _ S.s0 s28 hφ.le).1
      fun xi => (X xi _).2 ▸ (C xi).2).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))),
      (mark_avg_mono _ fun xi => mark_le_ofReal_of (C xi).1).trans (mark_avg_const _ _).le⟩
    exact add_le_add ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (le_add_of_nonneg_right z0))
      ((le_add_of_nonneg_left δ0).trans d62)
  · have ea : min 1 (exp (-((2 * cross c N x + energy c N + P.lnMZ : ℤ) : ℝ) / P.Z)) = exp (-_ / P.Z) := min_eq_right (by
      by_contra h; rw [min_eq_left (not_le.1 h).le] at he; exact absurd (he.trans_lt hφ1) (lt_irrefl _))
    have G := hB _ (phi P + 2 ^ (-88 : ℤ)) (-√(2 * ((P.Qb - energy c N : ℤ) : ℝ) / P.Z) ^ 2 / 2) S.s0 s28 (add_pos hφ t88).le
    change ENNReal.ofReal (min 1 (exp (-_ / (P.Z : ℝ))) - _) ≤ _ ∧ _ ≤ ENNReal.ofReal (min 1 (exp (-_ / (P.Z : ℝ))))
    rw [ea]
    refine ⟨mark_sub_le_of d0 ((total_low hP (fun _ => PMF.apply_ne_top _ _) (exp_pos _) (add_pos hφ t88).le δ0 ε0 b0 bB bsq
      (ea.symm.le.trans (min_le_left _ _)) (ea.symm.le.trans he) δ1 w0 z0 (by rw [hz]; linarith only [sq2]) sq1 G.2.1 G.2.2.2.1
      fun xi => by rw [← (X xi (1 / (2 ^ 32 * P.Z))).2]; exact (C xi).2).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))),
      low_upper (exp_pos _) sq1 G.2.2.2.2 fun xi => mark_le_ofReal_of (by rw [← (X xi 0).1]; exact (C xi).1)⟩
    rw [zero_sub, ← neg_div]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) le_rfl) d62
end Rime.Constants
