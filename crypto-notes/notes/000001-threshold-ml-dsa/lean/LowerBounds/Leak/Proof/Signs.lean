import LowerBounds.Leak.Proof.Engine
/-! # Sums over fair challenges

`Ec ν τ g` is the sum of `ν c · g c` over the challenges of weight `τ`. A function that changes sign when one coefficient
of the challenge is turned has sum 0. This gives the first two moments of a polynomial of degree 2 in the challenge. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
variable {ν : PMF Poly} {τ : ℕ}

theorem flip_same (e : Fin 256) (c : Poly) : flip e c e = -c e := by simp [flip]
theorem flip_ne {e f : Fin 256} (h : f ≠ e) (c : Poly) : flip e c f = c f := by simp [flip, h]
theorem flip_flip (e : Fin 256) (c : Poly) : flip e (flip e c) = c := by
  funext f; by_cases h : f = e
  · subst h; simp [flip_same]
  · simp [flip_ne h]
theorem flip_ne_zero (e f : Fin 256) (c : Poly) : flip e c f ≠ 0 ↔ c f ≠ 0 := by
  by_cases h : f = e
  · subst h; simp [flip_same]
  · rw [flip_ne h]

theorem mem_ball {c : Poly} : c ∈ Ball τ ↔ (∀ e, c e = -1 ∨ c e = 0 ∨ c e = 1) ∧ #{i | c i ≠ 0} = τ := by
  simp [Ball]
attribute [local irreducible] Ball
theorem flip_mem_ball (e : Fin 256) {c : Poly} (h : c ∈ Ball τ) : flip e c ∈ Ball τ := by
  rw [mem_ball] at h ⊢
  refine ⟨fun f => ?_, by simpa only [flip_ne_zero] using h.2⟩
  by_cases hf : f = e
  · subst hf; rw [flip_same]; rcases h.1 f with a | a | a <;> simp [a]
  · rw [flip_ne hf]; exact h.1 f
theorem flip_mem_ball_iff (e : Fin 256) (c : Poly) : flip e c ∈ Ball τ ↔ c ∈ Ball τ :=
  ⟨fun h => by simpa only [flip_flip] using flip_mem_ball e h, flip_mem_ball e⟩
theorem sq_of_ball {c : Poly} (h : c ∈ Ball τ) (e : Fin 256) : (c e : ℝ) ^ 2 = if c e ≠ 0 then 1 else 0 := by
  rcases (mem_ball.1 h).1 e with a | a | a <;> simp [a]
theorem abs_of_ball {c : Poly} (h : c ∈ Ball τ) (e : Fin 256) : |(c e : ℝ)| = (c e : ℝ) ^ 2 := by
  rcases (mem_ball.1 h).1 e with a | a | a <;> simp [a]
theorem sum_sq_of_ball {c : Poly} (h : c ∈ Ball τ) : ∑ e, (c e : ℝ) ^ 2 = τ := by
  simp only [sq_of_ball h]
  rw [sum_boole, (mem_ball.1 h).2]

/-- The sum of `ν c · g c` over the challenges of weight `τ`. -/
def Ec (ν : PMF Poly) (τ : ℕ) (g : Poly → ℝ) : ℝ := ∑ c ∈ Ball τ, (ν c).toReal * g c

theorem Ec_mono {f g : Poly → ℝ} (h : ∀ c ∈ Ball τ, f c ≤ g c) : Ec ν τ f ≤ Ec ν τ g :=
  sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h c hc) ENNReal.toReal_nonneg
theorem Ec_congr {f g : Poly → ℝ} (h : ∀ c ∈ Ball τ, f c = g c) : Ec ν τ f = Ec ν τ g :=
  sum_congr rfl fun c hc => by rw [h c hc]
theorem Ec_add (f g : Poly → ℝ) : Ec ν τ (fun c => f c + g c) = Ec ν τ f + Ec ν τ g := by
  simp [Ec, mul_add, sum_add_distrib]
theorem Ec_mul (k : ℝ) (f : Poly → ℝ) : Ec ν τ (fun c => k * f c) = k * Ec ν τ f := by
  simp only [Ec, mul_sum]; exact sum_congr rfl fun c _ => by ring
theorem Ec_sum {ι : Type} (s : Finset ι) (f : ι → Poly → ℝ) :
    Ec ν τ (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, Ec ν τ (f i) := by
  simp only [Ec, mul_sum]; exact sum_comm
theorem Ec_nonneg {f : Poly → ℝ} (h : ∀ c ∈ Ball τ, 0 ≤ f c) : 0 ≤ Ec ν τ f :=
  sum_nonneg fun c hc => mul_nonneg ENNReal.toReal_nonneg (h c hc)

theorem Ec_flip (hν : Fair ν) (e : Fin 256) (g : Poly → ℝ) : Ec ν τ (fun c => g (flip e c)) = Ec ν τ g :=
  sum_nbij' (flip e) (flip e) (fun _ h => flip_mem_ball e h) (fun _ h => flip_mem_ball e h)
    (fun c _ => flip_flip e c) (fun c _ => flip_flip e c) fun c _ => by rw [hν e c]
theorem Ec_odd (hν : Fair ν) (e : Fin 256) {g : Poly → ℝ} (h : ∀ c, g (flip e c) = -g c) : Ec ν τ g = 0 := by
  have h1 := Ec_flip (τ := τ) hν e g
  have h2 := Ec_mul (ν := ν) (τ := τ) (-1) g
  simp only [h, neg_one_mul] at h1 h2
  linarith

/-- A mean under `ν`, from a bound `1 + g` on the challenges of weight `τ` and 1 on the others. -/
theorem mean_le_of_Ec (f : Poly → ℝ≥0∞) (g : Poly → ℝ) (h0 : ∀ c ∈ Ball τ, 0 ≤ 1 + g c)
    (h1 : ∀ c ∈ Ball τ, f c ≤ ENNReal.ofReal (1 + g c)) (h2 : ∀ c ∉ Ball τ, f c ≤ 1) :
    mean ν f ≤ ENNReal.ofReal (1 + Ec ν τ g) := by
  have hs : ∀ F : Poly → ℝ≥0∞, ∑' c, F c = ∑ c ∈ Ball τ, F c + ∑' c : ((Ball τ : Set Poly)ᶜ : Set Poly), F c :=
    fun F => (ENNReal.sum_add_tsum_compl (Ball τ) F).symm
  set r := ∑' c : ((Ball τ : Set Poly)ᶜ : Set Poly), ν c
  have h3 : ∑ c ∈ Ball τ, ν c + r = 1 := (hs ν).symm.trans ν.tsum_coe
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h3 ▸ le_add_self)
  have h4 : ∑ c ∈ Ball τ, (ν c).toReal + r.toReal = 1 := by
    rw [← ENNReal.toReal_sum fun c _ => ν.apply_ne_top c, ← ENNReal.toReal_add
      (ENNReal.sum_ne_top.2 fun c _ => ν.apply_ne_top c) hr, h3, ENNReal.toReal_one]
  have h5 : 1 + Ec ν τ g = ∑ c ∈ Ball τ, (ν c).toReal * (1 + g c) + r.toReal := by
    simp only [mul_add, mul_one, sum_add_distrib, Ec]; linarith
  have h6 : ∀ c ∈ Ball τ, 0 ≤ (ν c).toReal * (1 + g c) := fun c hc => mul_nonneg ENNReal.toReal_nonneg (h0 c hc)
  rw [h5, ENNReal.ofReal_add (sum_nonneg h6) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr,
    ENNReal.ofReal_sum_of_nonneg h6, mean, hs]
  refine add_le_add (sum_le_sum fun c hc => ?_) (ENNReal.tsum_le_tsum fun c => mul_le_of_le_one_right' (h2 c c.2))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ν.apply_ne_top c)]
  exact mul_le_mul_right (h1 c hc) _

theorem Ec_one_le : Ec ν τ (fun _ => 1) ≤ 1 := by
  simp only [Ec, mul_one]
  rw [← ENNReal.toReal_sum fun c _ => ν.apply_ne_top c]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one, ← ν.tsum_coe]; exact ENNReal.sum_le_tsum _)

/-! ## A polynomial of degree 2 in the challenge -/

/-- The linear part `∑ c_e a_e`. -/
def lin (a : Fin 256 → ℝ) (c : Poly) : ℝ := ∑ e, c e * a e
/-- The part `∑ c_e c_f m_ef` over pairs of different places. -/
def quad (m : Fin 256 → Fin 256 → ℝ) (c : Poly) : ℝ := ∑ p ∈ univ.offDiag, c p.1 * c p.2 * m p.1 p.2

theorem Ec_one (hν : Fair ν) (e : Fin 256) (k : ℝ) : Ec ν τ (fun c => c e * k) = 0 :=
  Ec_odd hν e fun c => by simp [flip_same]
theorem Ec_two (hν : Fair ν) {e f : Fin 256} (h : e ≠ f) (k : ℝ) : Ec ν τ (fun c => c e * c f * k) = 0 :=
  Ec_odd hν e fun c => by simp [flip_same, flip_ne h.symm]
theorem Ec_three (hν : Fair ν) (e : Fin 256) {f g : Fin 256} (h : f ≠ g) (k : ℝ) :
    Ec ν τ (fun c => c e * (c f * c g) * k) = 0 := by
  by_cases hef : e = f
  · subst hef; exact Ec_odd hν g fun c => by simp [flip_same, flip_ne h]
  · exact Ec_odd hν f fun c => by simp [flip_same, flip_ne hef, flip_ne h.symm]
theorem Ec_four (hν : Fair ν) {e f g h : Fin 256} (h1 : e ≠ f) (h3 : (g, h) ≠ (e, f))
    (h4 : (g, h) ≠ (f, e)) (k : ℝ) : Ec ν τ (fun c => c e * c f * (c g * c h) * k) = 0 := by
  by_cases a : g ≠ e ∧ h ≠ e
  · exact Ec_odd hν e fun c => by simp [flip_same, flip_ne h1.symm, flip_ne a.1, flip_ne a.2]
  · have b : g ≠ f ∧ h ≠ f := by
      simp only [ne_eq, Prod.mk.injEq, not_and] at h3 h4
      rcases not_and_or.1 a with a | a <;> rw [not_not] at a
      · exact ⟨fun x => h1 (a.symm.trans x), h3 a⟩
      · exact ⟨fun x => h4 x a, fun x => h1 (a.symm.trans x)⟩
    exact Ec_odd hν f fun c => by simp [flip_same, flip_ne h1, flip_ne b.1, flip_ne b.2]

theorem Ec_lin (hν : Fair ν) (a : Fin 256 → ℝ) : Ec ν τ (lin a) = 0 := by
  unfold lin; rw [Ec_sum]; exact sum_eq_zero fun e _ => Ec_one hν e _
theorem Ec_quad (hν : Fair ν) (m : Fin 256 → Fin 256 → ℝ) : Ec ν τ (quad m) = 0 := by
  unfold quad; rw [Ec_sum]; exact sum_eq_zero fun p hp => Ec_two hν (mem_offDiag.1 hp).2.2 _

theorem Ec_lin_sq (hν : Fair ν) (a : Fin 256 → ℝ) :
    Ec ν τ (fun c => lin a c ^ 2) = ∑ e, Ec ν τ (fun c => (c e : ℝ) ^ 2) * a e ^ 2 := by
  simp only [lin, sq, sum_mul_sum, Ec_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single e]
  · rw [mul_comm, ← Ec_mul]; exact Ec_congr fun c _ => by ring
  · intro f _ hf
    rw [← Ec_two (τ := τ) hν hf.symm (a e * a f)]; exact Ec_congr fun c _ => by ring
  · simp

theorem Ec_lin_quad (hν : Fair ν) (a : Fin 256 → ℝ) (m : Fin 256 → Fin 256 → ℝ) :
    Ec ν τ (fun c => lin a c * quad m c) = 0 := by
  simp only [lin, quad, sum_mul_sum, Ec_sum]
  refine sum_eq_zero fun e _ => sum_eq_zero fun p hp => ?_
  rw [← Ec_three (τ := τ) hν e (mem_offDiag.1 hp).2.2 (a e * m p.1 p.2)]; exact Ec_congr fun c _ => by ring

theorem sum_offDiag_le {c : Poly} (h : c ∈ Ball τ) : ∑ p ∈ univ.offDiag, (c p.1 : ℝ) ^ 2 * (c p.2 : ℝ) ^ 2 ≤ τ ^ 2 := by
  rw [sq (τ : ℝ), ← sum_sq_of_ball h, sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (fun p _ => by simp) fun p _ _ => by positivity

theorem Ec_quad_sq (hν : Fair ν) (m : Fin 256 → Fin 256 → ℝ) {S : ℝ} (hm : ∀ e f, |m e f| ≤ S) :
    Ec ν τ (fun c => quad m c ^ 2) ≤ 2 * τ ^ 2 * S ^ 2 := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hm 0 0)
  have hmm : ∀ e f g h, m e f * m g h ≤ S ^ 2 := fun e f g h => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]; exact mul_le_mul (hm _ _) (hm _ _) (abs_nonneg _) hS
  calc Ec ν τ (fun c => quad m c ^ 2)
      ≤ ∑ p ∈ univ.offDiag, Ec ν τ fun c => 2 * S ^ 2 * ((c p.1 : ℝ) ^ 2 * (c p.2 : ℝ) ^ 2) := by
        simp only [quad, sq (∑ _ ∈ _, _), sum_mul_sum, Ec_sum]
        refine sum_le_sum fun p hp => ?_
        have hne := (mem_offDiag.1 hp).2.2
        rw [sum_eq_add_of_mem p (p.2, p.1) hp (by simp [hne.symm]) (fun x => hne (congrArg Prod.fst x)), ← Ec_add]
        · refine Ec_mono fun c _ => ?_
          have := hmm p.1 p.2 p.1 p.2
          have := hmm p.1 p.2 p.2 p.1
          have : 0 ≤ (c p.1 : ℝ) ^ 2 * (c p.2 : ℝ) ^ 2 := by positivity
          nlinarith
        · intro x hx hx'
          rw [← Ec_four (τ := τ) hν hne hx'.1 hx'.2 (m p.1 p.2 * m x.1 x.2)]
          exact Ec_congr fun c _ => by ring
    _ ≤ Ec ν τ fun _ => 2 * S ^ 2 * τ ^ 2 * 1 := by
        rw [← Ec_sum]
        refine Ec_mono fun c hc => ?_
        rw [← mul_sum, mul_one]
        exact mul_le_mul_of_nonneg_left (sum_offDiag_le hc) (by positivity)
    _ ≤ 2 * τ ^ 2 * S ^ 2 := by
        rw [Ec_mul]
        have := Ec_one_le (ν := ν) (τ := τ)
        have : 0 ≤ 2 * S ^ 2 * (τ : ℝ) ^ 2 := by positivity
        nlinarith

theorem abs_lin_le {c : Poly} (h : c ∈ Ball τ) {a : Fin 256 → ℝ} {B : ℝ} (ha : ∀ e, |a e| ≤ B) : |lin a c| ≤ τ * B := by
  rw [← sum_sq_of_ball h, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_of_ball h]; exact mul_le_mul_of_nonneg_left (ha e) (sq_nonneg _)
theorem abs_quad_le {c : Poly} (h : c ∈ Ball τ) {m : Fin 256 → Fin 256 → ℝ} {S : ℝ} (hm : ∀ e f, |m e f| ≤ S) :
    |quad m c| ≤ τ ^ 2 * S := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hm 0 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_offDiag_le h) hS)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_mul, abs_of_ball h, abs_of_ball h]
  exact mul_le_mul_of_nonneg_left (hm _ _) (by positivity)

end LowerBounds.Leak
