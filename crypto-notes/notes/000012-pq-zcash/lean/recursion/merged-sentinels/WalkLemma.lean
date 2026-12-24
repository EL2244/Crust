import Mathlib
import CappedPotential
/-! Lemma 1: the walk over the reals, on the torus R/qZ and over Z_q, and its form at u = 14 lam. -/
open Finset Real
set_option linter.unusedSectionVars false
namespace Walk

section Main
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (k : ℕ) (u c S N v : ℝ) (S' : Ω → ℝ)

theorem tail (hv : 0 < v)
    (mgf : ∀ θ, 0 ≤ θ → θ * v ≤ 1/4 → av (fun ω => exp (-θ * (S' ω - S))) ≤ exp (2 * θ^2 * v * N - 13/20 * u * (θ * v)))
    (d : ℝ) : av (fun ω => exp (-(1 / (4 * v)) * (S' ω - S) + d)) ≤ exp (1 / (4 * v) * N / 2 - 13 * u / 80 + d) := by
  have := mgf (1 / (4 * v)) (by positivity) (by apply le_of_eq; field_simp)
  simp only [exp_add, mul_comm _ (exp d), av_mul]
  refine mul_le_mul_of_nonneg_left (this.trans (le_of_eq ?_)) (exp_pos _).le
  congr 1; field_simp; ring

theorem small (hv : 0 < v) (hS : 0 < S) (hN : N ≤ S) (hu : 3 * k / 2 - 13 * u / 80 ≤ 0)
    (mgf : ∀ θ, 0 ≤ θ → θ * v ≤ 1/4 → av (fun ω => exp (-θ * (S' ω - S))) ≤ exp (2 * θ^2 * v * N - 13/20 * u * (θ * v)))
    (h : 3 * k / S * v ≤ 1/4) (G : ℝ) (hG : 0 ≤ G) :
    av (fun ω => G * (2/3 + exp (-(3 * k / S) * (S' ω - S)) / 3)) ≤ G := by
  have a := mgf (3 * k / S) (by positivity) h
  have b : 2 * (3 * k / S)^2 * v * N - 13/20 * u * (3 * k / S * v) ≤ 0 := by
    have : 3 * k / S * N ≤ 3 * k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hS]; exact mul_le_mul_of_nonneg_left hN (by positivity)
    have p : 0 ≤ 3 * k / S * v := by positivity
    nlinarith [mul_nonneg p (show 0 ≤ 13/20 * u - 2 * (3 * k / S * N) by linarith)]
  have c := a.trans (exp_le_one_iff.2 b)
  simp only [div_eq_inv_mul (exp _), av_mul, av_add, av_const]
  nlinarith

/-- additive form -/
theorem core_add (hc : 0 ≤ c) (hv : 0 < v) (hS : 0 < S) (hN : N ≤ S)
    (mgf : ∀ θ, 0 ≤ θ → θ * v ≤ 1/4 → av (fun ω => exp (-θ * (S' ω - S))) ≤ exp (2 * θ^2 * v * N - 13/20 * u * (θ * v))) :
    av (fun ω => cap k c (S' ω)) ≤ (c / S)^k + exp (3 * k / 2 - 13 * u / 80) := by
  have G0 : 0 ≤ (c / S)^k := by positivity
  have t0 : 0 < 1 / (4 * v) := by positivity
  have k0 : (0:ℝ) ≤ k := by positivity
  rcases le_total 0 (3 * k / 2 - 13 * u / 80) with hu | hu
  · have : av (fun ω => cap k c (S' ω)) ≤ 1 := (av_mono fun ω => min_le_left _ _).trans (av_const 1).le
    linarith [one_le_exp hu]
  rcases le_total (3 * k / S * v) (1/4) with h | h
  · have a := small k u S N v S' hv hS hN hu mgf h _ G0
    have b := tail u S N v S' hv mgf (-(1 / (4 * v) * S / 2))
    have b' : exp (1 / (4 * v) * N / 2 - 13 * u / 80 + -(1 / (4 * v) * S / 2)) ≤ exp (3 * k / 2 - 13 * u / 80) :=
      exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hN t0.le])
    refine le_trans ?_ (add_le_add a (b.trans b'))
    rw [← av_add]; refine av_mono fun ω => ?_
    rcases le_total (S / 2) (S' ω) with e | e
    · exact ((min_le_right _ _).trans (ratio k c S _ hc hS e)).trans (le_add_of_nonneg_right (exp_pos _).le)
    · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le (by positivity) (one_le_exp ?_))
      nlinarith [mul_le_mul_of_nonneg_left e t0.le]
  · have a := big k S v hv hS h
    have b := tail u S N v S' hv mgf 0
    have b' : exp (1 / (4 * v) * N / 2 - 13 * u / 80 + 0) ≤ exp (3 * k / 2 - 13 * u / 80) :=
      exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hN t0.le])
    refine le_trans ?_ (add_le_add (av_const (Ω := Ω) _).le (b.trans b'))
    rw [← av_add]; refine av_mono fun ω => ?_
    rcases le_total S (S' ω) with e | e
    · refine ((min_le_right _ _).trans ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
      have : 0 < S' ω := by linarith
      gcongr
    · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le G0 (one_le_exp ?_))
      nlinarith [mul_le_mul_of_nonneg_left e t0.le]

/-- exact supermartingale where the potential is ≥ 1/2 -/
theorem core_exact (hk : 1 ≤ k) (hc : 0 ≤ c) (hv : 0 < v) (hS : 0 < S) (hN : N ≤ S)
    (mgf : ∀ θ, 0 ≤ θ → θ * v ≤ 1/4 → av (fun ω => exp (-θ * (S' ω - S))) ≤ exp (2 * θ^2 * v * N - 13/20 * u * (θ * v)))
    (hu : exp (3 * k / 2 - 13 * u / 80 + 3) ≤ 1/4) (hG : 1/2 ≤ (c / S)^k) :
    av (fun ω => cap k c (S' ω)) ≤ (c / S)^k := by
  have G0 : 0 ≤ (c / S)^k := by positivity
  have t0 : 0 < 1 / (4 * v) := by positivity
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : 3 * k / 2 - 13 * u / 80 ≤ 0 := by linarith [Real.add_one_le_exp (3 * k / 2 - 13 * u / 80 + 3)]
  rcases le_total (3 * k / S * v) (1/4) with h | h
  · refine le_trans (av_mono fun ω => ?_) (small k u S N v S' hv hS hN hu' mgf h _ G0)
    rcases le_total (S / 2) (S' ω) with e | e
    · exact (min_le_right _ _).trans (ratio k c S _ hc hS e)
    · refine (min_le_left _ _).trans ?_
      have b := base (-1/2) le_rfl
      have : exp (-3 * (-1/2)) ≤ exp (-(3 * k / S) * (S' ω - S)) := by
        refine exp_le_exp.2 ?_
        have : -(3 * k / S) * (S' ω - S) = 3 * k * ((S - S' ω) / S) := by ring
        have h2 : 1/2 ≤ (S - S' ω) / S := by rw [le_div_iff₀ hS]; linarith
        rw [this]; nlinarith
      rw [show (1:ℝ) / (1 + -1/2) = 2 by norm_num] at b
      nlinarith
  · have a := big k S v hv hS h
    have b := tail u S N v S' hv mgf 3
    have b' : exp (1 / (4 * v) * N / 2 - 13 * u / 80 + 3) ≤ exp (3 * k / 2 - 13 * u / 80 + 3) :=
      exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hN t0.le])
    have : av (fun ω => cap k c (S' ω)) ≤ (c / S)^k / 2 + 1/4 := by
      refine le_trans ?_ (add_le_add (av_const (Ω := Ω) _).le ((b.trans b').trans hu))
      rw [← av_add]; refine av_mono fun ω => ?_
      rcases le_total (S * (1 + 1 / k)) (S' ω) with e | e
      · refine ((min_le_right _ _).trans ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
        have p : 0 < S * (1 + 1 / k) := by positivity
        have p' : 0 < S' ω := by linarith
        have q : (2:ℝ) ≤ (1 + 1 / k)^k := by
          have := one_add_mul_le_pow (a := (1 / k : ℝ)) (by have : (0:ℝ) ≤ 1 / k := by positivity
                                                            linarith) k
          rw [mul_one_div_cancel (by linarith)] at this; linarith
        calc (c / S' ω)^k ≤ (c / (S * (1 + 1 / k)))^k := by gcongr
          _ = (c / S)^k / (1 + 1 / k)^k := by rw [← div_pow, div_div]
          _ ≤ _ := by gcongr
      · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le (by positivity) (one_le_exp ?_))
        have : 1 / (4 * v) * S * (1 / k) ≤ 3 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; exact a
        nlinarith [mul_le_mul_of_nonneg_left e t0.le]
    linarith
end Main

theorem spread {t : ℕ} (η : Fin t → ℝ) (θ : ℝ) (h0 : 0 ≤ θ) (h : θ * var η ≤ 1/4) :
    av (fun ω => exp (-(θ * z η ω ^ 2))) ≤ exp (-(13/20 * (θ * var η))) := by
  obtain ⟨m2, m4⟩ := moments η 0
  simp only [zero_add] at m2 m4
  have v0 : 0 ≤ θ * var η := mul_nonneg h0 (by unfold var; positivity)
  have : av (fun ω => exp (-(θ * z η ω ^ 2))) ≤ av (fun ω => 1 - θ * z η ω ^ 2 + θ^2 / 2 * z η ω ^ 4) :=
    av_mono fun ω => (exp_neg_le _ (by positivity)).trans (le_of_eq (by ring))
  rw [av_add, av_sub, av_mul, av_mul, av_const, m2] at this
  have sq : (1 - 13/40 * (θ * var η))^2 ≤ exp (-(13/20 * (θ * var η))) := by
    rw [show -(13/20 * (θ * var η)) = ((2:ℕ):ℝ) * (-(13/40 * (θ * var η))) by push_cast; ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(13/40 * (θ * var η)))]) 2
  nlinarith [mul_le_mul_of_nonneg_left m4 (show 0 ≤ θ^2/2 by positivity)]

/-- one coordinate: symmetry + Chebyshev association -/
theorem lane {t : ℕ} (η : Fin t → ℝ) (θ y : ℝ) (h0 : 0 ≤ θ) (h : θ * var η ≤ 1/4) :
    av (fun ω => exp (-θ * ((y + z η ω)^2 - y^2))) ≤ exp (2 * θ^2 * var η * y^2 - 13/20 * (θ * var η)) := by
  set s := 2 * θ * y
  have a : av (fun ω => exp (-θ * ((y + z η ω)^2 - y^2))) = av (fun ω => cosh (s * z η ω) * exp (-(θ * z η ω ^ 2))) := by
    have f := av_equiv (flip t) (fun ω => exp (-θ * ((y + z η ω)^2 - y^2)))
    simp only [z_flip] at f
    have : ∀ ω, cosh (s * z η ω) * exp (-(θ * z η ω ^ 2)) =
        1/2 * (exp (-θ * ((y + -z η ω)^2 - y^2)) + exp (-θ * ((y + z η ω)^2 - y^2))) := by
      intro ω
      rw [Real.cosh_eq, show -θ * ((y + -z η ω)^2 - y^2) = s * z η ω + -(θ * z η ω ^ 2) by simp only [s]; ring,
        show -θ * ((y + z η ω)^2 - y^2) = -(s * z η ω) + -(θ * z η ω ^ 2) by simp only [s]; ring, exp_add, exp_add]; ring
    simp only [this, av_mul, av_add, f]; ring
  have anti : Antivary (fun ω => cosh (s * z η ω)) (fun ω => exp (-(θ * z η ω ^ 2))) := by
    intro i j hij
    have : θ * z η j ^ 2 < θ * z η i ^ 2 := by simpa using hij
    have h2 : z η j ^ 2 ≤ z η i ^ 2 := (lt_of_mul_lt_mul_left this h0).le
    simp only [Real.cosh_le_cosh, abs_mul]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.1 h2) (abs_nonneg _)
  have ch := anti.card_mul_sum_le_sum_mul_sum
  have b : av (fun ω => cosh (s * z η ω) * exp (-(θ * z η ω ^ 2))) ≤
      av (fun ω => cosh (s * z η ω)) * av (fun ω => exp (-(θ * z η ω ^ 2))) := by
    have p := @cpos (Fin t → Coin) _ _
    simp only [av]
    rw [div_mul_div_comm, div_le_div_iff₀ p (by positivity)]
    nlinarith
  have c : av (fun ω => cosh (s * z η ω)) ≤ exp (s^2 * var η / 2) := by
    have e : ∀ ω, cosh (s * z η ω) = 1/2 * (exp (s * z η ω) + exp (-s * z η ω)) := by
      intro ω; rw [Real.cosh_eq, neg_mul]; ring
    have s1 := subg η s
    have s2 := subg η (-s)
    rw [neg_sq] at s2
    simp only [e, av_mul, av_add]; linarith
  rw [a]
  refine b.trans ((mul_le_mul c (spread η θ h0 h) (av_nonneg fun _ => (exp_pos _).le) (exp_pos _).le).trans (le_of_eq ?_))
  rw [← exp_add]; congr 1; simp only [s]; ring

theorem mgf {t u : ℕ} (η : Fin t → ℝ) (a : Fin u → ℝ) (b θ : ℝ) (h0 : 0 ≤ θ) (h : θ * var η ≤ 1/4) :
    av (fun ρ : Fin u → Fin t → Coin => exp (-θ * ((b + ∑ j, (a j + z η (ρ j))^2) - (b + ∑ j, a j ^ 2)))) ≤
      exp (2 * θ^2 * var η * (∑ j, a j ^ 2) - 13/20 * u * (θ * var η)) := by
  simp only [add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum, exp_sum]
  rw [av_pi (fun j ω => exp (-θ * ((a j + z η ω)^2 - a j ^ 2)))]
  refine (prod_le_prod₀ (fun k _ => av_nonneg fun _ => (exp_pos _).le) fun j _ => lane η θ (a j) h0 h).trans (le_of_eq ?_)
  rw [← exp_sum]; congr 1
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

noncomputable def ep (k u : ℕ) : ℝ := exp (3 * k / 2 - 13 * u / 80)

/-- real walk, additive form: any real steps η, any start a. -/
theorem walk_add (k : ℕ) (r : ℝ) (hr : 0 < r) {t u : ℕ} (η : Fin t → ℝ) (a : Fin u → ℝ) :
    av (fun ρ : Fin u → Fin t → Coin => pot k r (fun j => a j + z η (ρ j))) ≤ pot k r a + ep k u := by
  have e : 0 < ep k u := exp_pos _
  by_cases hv : 0 < var η
  · have h1 : av (fun ρ : Fin u → Fin t → Coin => pot k r (fun j => a j + z η (ρ j))) ≤ 1 :=
      (av_mono fun _ => pot_le _ _ _).trans (av_const 1).le
    have := core_add k u (2 * r^2) (r^2 + ∑ j, a j ^ 2) (∑ j, a j ^ 2) (var η) _ (by positivity) hv (by positivity)
      (by nlinarith) (mgf η a (r^2))
    conv_rhs => unfold pot cap
    rw [← min_add_add_right]
    exact le_min (by linarith) this
  · simp only [z_zero η hv, add_zero, av_const]; linarith

/-- real walk, multiplicative form with NO additive error. -/
theorem walk_mul (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) {t u : ℕ} (η : Fin t → ℝ) (a : Fin u → ℝ)
    (δ : ℝ) (hδ : 4 * ep k u ≤ δ) (hδ' : 4 * ep k u ≤ exp (-3)) :
    1 - pot k r a ≤ (1 + δ) * av (fun ρ : Fin u → Fin t → Coin => 1 - pot k r (fun j => a j + z η (ρ j))) := by
  have e : 0 < ep k u := exp_pos _
  have e1 : exp (-3) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have h1 : av (fun ρ : Fin u → Fin t → Coin => pot k r (fun j => a j + z η (ρ j))) ≤ 1 :=
    (av_mono fun _ => pot_le _ _ _).trans (av_const 1).le
  rw [av_sub, av_const]
  rcases le_total (pot k r a) (1/2) with h | h
  · nlinarith [walk_add k r hr η a]
  suffices av (fun ρ : Fin u → Fin t → Coin => pot k r (fun j => a j + z η (ρ j))) ≤ pot k r a by nlinarith
  by_cases hv : 0 < var η
  · refine le_min h1 (core_exact k u (2 * r^2) (r^2 + ∑ j, a j ^ 2) (∑ j, a j ^ 2) (var η) _ hk (by positivity) hv (by positivity)
      (by nlinarith) (mgf η a (r^2)) ?_ (h.trans (min_le_right _ _)))
    have := mul_le_mul_of_nonneg_right hδ' (exp_pos 3).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    rw [exp_add]; unfold ep at this; linarith
  · simp only [z_zero η hv, add_zero, av_const]; exact le_rfl

section torus
variable {q : ℝ} {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] {u t : ℕ}

/-- one step, multiplicative, no additive term. -/
theorem walk_step_mult (k : ℕ) (hk : 1 ≤ k) (r r0 R B δ : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R) (hB : 0 ≤ B) (hq0 : 0 < q)
    (hq : (4 * t + 1) * R ≤ q) (hδ : 4 * ep k u ≤ δ) (hδ' : δ ≤ exp (-3)) (hfar : far k r0 R ≤ δ / 2)
    (y ξ : Fin u → C → AddCircle q) (η : Fin t → C → AddCircle q) (hη : ∀ i c, ‖η i c‖ ≤ R) (hξ : ∀ j c, ‖ξ j c‖ ≤ B) :
    1 - g k (r + √u * B) (y + ξ) ≤ (1 + δ) * av fun ρ => 1 - g k r (step y η ρ) := by
  have e : 0 < ep k u := exp_pos _
  have e1 : exp (-3) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have s := g_shift k r B hr hB y ξ hξ
  rcases unwrap k r r0 R hr h0 hR hq0 hq y η hη with h | ⟨a, e', h, h'⟩
  · have : 1 - δ / 2 ≤ av fun ρ => 1 - g k r (step y η ρ) :=
      (av_const _).ge.trans (av_mono fun ρ => by linarith [h ρ])
    nlinarith [(g_mem k r y).1]
  · have w := walk_mul k hk r hr e' a δ hδ (hδ.trans hδ')
    have : (av fun ρ : Fin u → Fin t → Coin => 1 - pot k r fun j => a j + z e' (ρ j)) ≤ av fun ρ => 1 - g k r (step y η ρ) :=
      av_mono fun ρ => by linarith [h' ρ]
    nlinarith

/-- additive form for EVERY η (walk_step_mult and walk_large_noise in one) -/
theorem walk_step_additive (k : ℕ) (r r0 R B : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R) (hB : 0 ≤ B) (hq0 : 0 < q)
    (hq : (4 * t + 1) * R ≤ q) (y ξ : Fin u → C → AddCircle q) (η : Fin t → C → AddCircle q) (hξ : ∀ j c, ‖ξ j c‖ ≤ B) :
    (av fun ρ => g k r (step y η ρ)) ≤ g k (r + √u * B) (y + ξ) + ep k u + far k r0 R := by
  have e : 0 < ep k u := exp_pos _
  have f0 : 0 ≤ far k r0 R := by unfold far; positivity
  have s := g_shift k r B hr hB y ξ hξ
  have g0 := (g_mem k r y).1
  by_cases hη : ∀ i c, ‖η i c‖ ≤ R
  · rcases unwrap k r r0 R hr h0 hR hq0 hq y η hη with h | ⟨a, e', h, h'⟩
    · linarith [(av_mono h).trans (av_const _).le]
    · linarith [(av_mono h').trans (walk_add k r hr e' a)]
  · have : (1/2:ℝ)^u ≤ ep k u := by
      have a : (1/2:ℝ) ≤ exp (-(13/80)) := by linarith [Real.add_one_le_exp (-(13/80))]
      refine (pow_le_pow_left₀ (by norm_num) a u).trans ?_
      rw [← exp_nat_mul]; exact exp_le_exp.2 (by have : (0:ℝ) ≤ k := by positivity
                                                 linarith)
    linarith [walk_large_noise k r r0 R hr h0 hR y η hη]
end torus

section zmod
variable (q : ℕ) [NeZero q]

/-- the potential on Z_q^(u × C): minimum over columns of min(1,(2r²/(r²+|a|²))^lam) -/
noncomputable def gq {u : ℕ} {C : Type} [Fintype C] [Nonempty C] (l : ℕ) (r : ℝ) (y : Matrix (Fin u) C (ZMod q)) : ℝ :=
  univ.inf' univ_nonempty fun c => min 1 ((2 * r^2 / (r^2 + ∑ j, nrm (y j c) ^ 2))^l)

theorem gq_eq {u : ℕ} {C : Type} [Fintype C] [Nonempty C] (l : ℕ) (r : ℝ) (y : Matrix (Fin u) C (ZMod q)) :
    gq q l r y = g l r fun j c => emb q (y j c) := by simp only [gq, g, pot, cap, norm_emb]
theorem emb_step {u t : ℕ} {C : Type} (y : Matrix (Fin u) C (ZMod q)) (η : Matrix (Fin t) C (ZMod q)) (ρ) :
    (fun j c => emb q ((y + cm q ρ * η) j c)) = step (fun j c => emb q (y j c)) (fun j c => emb q (η j c)) ρ := by
  ext j c; simp [step, Matrix.mul_apply, cm, ← zsmul_eq_mul]
theorem gq_mem {u : ℕ} {C : Type} [Fintype C] [Nonempty C] (l : ℕ) (r : ℝ) (y : Matrix (Fin u) C (ZMod q)) :
    0 ≤ gq q l r y ∧ gq q l r y ≤ 1 := by classical rw [gq_eq]; exact g_mem _ _ _

/-- **Lemma 1, (W0), (W1), (W2) and (W4)**, over Z_q. ep k u is ε_W, and C indexes the u' columns. -/
theorem walk_lemma {u t : ℕ} {C : Type} [Fintype C] [Nonempty C] (k : ℕ) (hk : 1 ≤ k) (r r0 R B : ℝ) (hr : 0 < r) (h0 : r ≤ r0)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hq : (4 * t + 1) * R ≤ q) (y ξ : Matrix (Fin u) C (ZMod q)) (hξ : Box q B ξ)
    (η : Matrix (Fin t) C (ZMod q)) :
    (gq q k r y ≤ gq q k (r + √u * B) (y + ξ) ∧ (√u * B ≤ r → gq q k r ξ = 1)) ∧
    (∀ δ, 4 * ep k u ≤ δ → δ ≤ exp (-3) → far k r0 R ≤ δ / 2 → Box q R η →
      1 - gq q k (r + √u * B) (y + ξ) ≤ (1 + δ) * av fun ρ : Fin u → Fin t → Coin => 1 - gq q k r (y + cm q ρ * η)) ∧
    ((¬ Box q R η → (av fun ρ : Fin u → Fin t → Coin => gq q k r (y + cm q ρ * η)) ≤ (1/2)^u + far k r0 R) ∧
      (1/2)^u ≤ ep k u) ∧
    (av fun ρ : Fin u → Fin t → Coin => gq q k r (y + cm q ρ * η)) ≤ gq q k (r + √u * B) (y + ξ) + ep k u + far k r0 R := by
  classical
  have q0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have ad : (fun j c => emb q ((y + ξ) j c)) = (fun j c => emb q (y j c)) + fun j c => emb q (ξ j c) := by ext; simp
  have hx : ∀ a b, ‖emb q (ξ a b)‖ ≤ B := fun a b => (norm_emb q _).trans_le (hξ a b)
  simp only [gq_eq, emb_step, ad]
  refine ⟨⟨g_shift k r B hr hB _ _ hx, fun h => short_vector_full k r B hr hB h _ hx⟩,
    fun δ h1 h2 h3 hη => walk_step_mult k hk r r0 R B δ hr h0 hR hB q0 hq h1 h2 h3 _ _ _
      (fun a b => (norm_emb q _).trans_le (hη a b)) hx,
    ⟨fun hη => walk_large_noise k r r0 R hr h0 hR _ _ (by simpa only [norm_emb, Box] using hη), ?_⟩,
    walk_step_additive k r r0 R B hr h0 hR hB q0 hq _ _ _ hx⟩
  have a : (1/2:ℝ) ≤ exp (-(13/80)) := by linarith [Real.add_one_le_exp (-(13/80))]
  refine (pow_le_pow_left₀ (by norm_num) a u).trans ?_
  have k0 : (0:ℝ) ≤ k := by positivity
  rw [← exp_nat_mul]; exact exp_le_exp.2 (by linarith)

open Classical in
/-- **Lemma 1, (W3)**, over Z_q -/
theorem random_signs {C : Type} [Fintype C] (b : ℝ) (z : ZMod q) (y : C → ZMod q) (h : 2 * b < nrm z) :
    (av fun γ : C → Coin => if ∀ c, nrm (y c + (cb (γ c) : ZMod q) * z) ≤ b then (1:ℝ) else 0) ≤ (1/2)^Fintype.card C := by
  have := half_all (ι := C) (fun _ : Fin 1 => emb q z) (fun c => emb q (y c)) b 0 (by rwa [norm_emb])
  refine le_trans (le_of_eq ?_) this
  rw [av, av, Fintype.card_congr (Equiv.piCongrRight fun _ : C => Equiv.funUnique (Fin 1) Coin)]
  congr 1
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : C => Equiv.funUnique (Fin 1) Coin) _ _ fun γ => ?_).symm
  simp [← norm_emb, ← zsmul_eq_mul]

open Classical in
/-- the fact about the projection in the proof of Lemma 10 -/
theorem projection_miss {t u' L : ℕ} [NeZero u'] (b Λ : ℝ) (h : 2 * b ≤ Λ) (y0 : Matrix (Fin t) (Fin u') (ZMod q))
    (Z : Matrix (Fin t) (Fin L) (ZMod q)) (hZ : ¬ Box q Λ Z) :
    (av fun γ : Fin u' → Fin L → Coin => if Box q b (y0 + Z * (cm q γ).transpose) then (1:ℝ) else 0) ≤ (1/2)^u' := by
  have := large_shift_rare b Λ h (fun j c => emb q (y0 j c)) (fun j c => emb q (Z j c))
    (by simpa only [norm_emb, Box, not_forall, not_le] using hZ)
  rw [Fintype.card_fin] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ext γ
  simp [Box, ← norm_emb, Matrix.mul_apply, cm, mul_comm (Z _ _), ← zsmul_eq_mul]

/-- **Walk lemma with constants u = 14 lam, R ≥ 4r, 8tR ≤ q**, matrix form. -/
theorem walk_matrix_form {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (l t : ℕ) (ht : 1 ≤ t) (r R : ℝ) (hr : 0 < r) (hR : 4 * r ≤ R)
    (hq : 8 * t * R ≤ q) (y : Matrix (Fin (14 * l)) C (ZMod q)) (η : Matrix (Fin t) C (ZMod q)) :
    (Box q R η → (av fun ρ : Fin (14 * l) → Fin t → Coin => gq q l r (y + cm q ρ * η)) ≤ gq q l r y + (1/2)^l) ∧
    (¬ Box q R η → (av fun ρ : Fin (14 * l) → Fin t → Coin => gq q l r (y + cm q ρ * η)) ≤ 2 * (1/2)^l) ∧
    (∀ (b : ℝ) (p : Matrix (Fin (14 * l)) C (ZMod q)), 0 < b → (∀ c, ∑ j, nrm (p j c) ^ 2 ≤ b^2) →
      gq q l r y ≤ gq q l (r + b) (y + p) ∧ gq q l b p = 1) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have f : far l r R ≤ (1/2)^l := by
    refine pow_le_pow_left₀ (by positivity) ?_ l
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have p : ep l (14 * l) ≤ (1/2)^l := by
    rw [ep, show (3 * l / 2 - 13 * ((14 * l : ℕ) : ℝ) / 80) = l * (-(31/40)) by push_cast; ring, exp_nat_mul]
    refine pow_le_pow_left₀ (exp_pos _).le ?_ l
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 31/40 by norm_num)]
  simp only [gq_eq, emb_step]
  refine ⟨fun hη => ?_, fun hη => ?_, fun b p hb hp => ⟨?_, ?_⟩⟩
  · rcases unwrap l r r R hr le_rfl (by linarith) q0 (by nlinarith) (fun j c => emb q (y j c)) (fun j c => emb q (η j c))
      (fun a b => (norm_emb q _).trans_le (hη a b)) with h | ⟨a, e', h, h'⟩
    · linarith [(av_mono h).trans (av_const _).le, (g_mem l r fun j c => emb q (y j c)).1]
    · linarith [(av_mono h').trans (walk_add l r hr e' a)]
  · have := walk_large_noise l r r R hr le_rfl (by linarith) (fun j c => emb q (y j c)) (fun j c => emb q (η j c))
      (by simpa only [norm_emb, Box] using hη)
    have h : (1/2:ℝ)^(14 * l) ≤ (1/2)^l := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · exact le_inf' _ _ fun c _ => (g_le l r _ c).trans (pot_shift l r b hr hb.le _ _ (fun j => ‖emb q (p j c)‖)
      (fun _ => norm_nonneg _) (fun j => by simpa using norm_add_le _ _) (by simpa only [norm_emb] using hp c))
  · exact le_antisymm (g_mem _ _ _).2 (le_inf' _ _ fun c _ => (pot_one l b hb _ (by simpa only [norm_emb] using hp c)).ge)
end zmod
end Walk
#print axioms Walk.walk_lemma
#print axioms Walk.random_signs
#print axioms Walk.projection_miss
#print axioms Walk.walk_matrix_form
