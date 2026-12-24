import LowerBounds.Joint.Proof.ShortPieces

/-! # One curious party -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Real ShortRun
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {C K Ω Ω' : Type} [Fintype C] [Fintype K] [Fintype Ω] [Fintype Ω']

/-- Two parts of distributions with sub-Gaussian tails that are close in `L¹` have close means. -/
theorem means_close {w w' f f' X X' S S' : Ω → ℝ} (w0 : ∀ ω, 0 ≤ w ω) (w0' : ∀ ω, 0 ≤ w' ω) (wf : ∀ ω, w ω ≤ f ω)
    (wf' : ∀ ω, w' ω ≤ f' ω) {j V k Λ : ℝ} (j0 : 0 ≤ j) (V0 : 0 < V) (k0 : 0 < k) (Λ0 : 0 ≤ Λ) (hX : ∀ ω, |X ω| ≤ j + |S ω|)
    (hX' : ∀ ω, |X' ω| ≤ j + |S' ω|) (t : ∀ r, 0 ≤ r → pr f (fun ω => r < |S ω|) ≤ 2 * exp (-r ^ 2 / (2 * V ^ 2)))
    (t' : ∀ r, 0 ≤ r → pr f' (fun ω => r < |S' ω|) ≤ 2 * exp (-r ^ 2 / (2 * V ^ 2))) :
    |∑ ω, w ω * X ω - ∑ ω, w' ω * X' ω| ≤ (j + V * (k / 2 + Λ / k)) * dist' costL w X w' X' + 4 * V * exp (-Λ) / k := by
  classical
  set U := univ.image X ∪ univ.image X'
  have h : ∀ ω, X ω ∈ U := fun ω => by simp [U]
  have h' : ∀ ω, X' ω ∈ U := fun ω => by simp [U]
  let g : ℝ → ℝ := fun u => max 0 (max 0 (|u| - j) ^ 2 - 2 * V ^ 2 * Λ)
  have ex : ∀ {f X S : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → (∀ ω, |X ω| ≤ j + |S ω|) →
      (∀ r, 0 ≤ r → pr f (fun ω => r < |S ω|) ≤ 2 * exp (-r ^ 2 / (2 * V ^ 2))) →
      ∑ ω, f ω * g (X ω) ≤ 4 * V ^ 2 * exp (-Λ) := fun {f X S} f0 hX t => by
    have := excess_le (s := 2 * V ^ 2 * Λ) (pow_pos V0 2) (by positivity) t
    rw [show -(2 * V ^ 2 * Λ) / (2 * V ^ 2) = -Λ by field_simp] at this
    refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right ?_ _)) (f0 ω)) this
    rw [← sq_abs (S ω)]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) (by linarith [hX ω])) 2
  have e1 := ex (fun ω => (w0 ω).trans (wf ω)) hX t
  have e2 := ex (fun ω => (w0' ω).trans (wf' ω)) hX' t'
  rw [← sum_img f h g] at e1; rw [← sum_img f' h' g] at e2
  rw [dist'_eq merges_L.zero w w' h h', ← sum_img w h fun u => u, ← sum_img w' h' fun u => u, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun u => (j + V * (k / 2 + Λ / k)) * costL (img w X u) (img w' X' u) +
    (g u * img f X u + g u * img f' X' u) / (2 * k * V)) fun u _ => ?_).trans ?_)
  · have d : |img w X u - img w' X' u| ≤ img f X u + img f' X' u := by
      have := img_nonneg w0 X u; have := img_nonneg w0' X' u; have := img_mono wf X u; have := img_mono wf' X' u
      rw [abs_le]; constructor <;> linarith
    have b : |u| ≤ j + V * (k / 2 + Λ / k) + g u / (2 * k * V) := by
      have y1 : |u| - j ≤ max 0 (|u| - j) := le_max_right _ _
      have y2 : max 0 (|u| - j) ^ 2 - 2 * V ^ 2 * Λ ≤ g u := le_max_right _ _
      have : V * (k / 2 + Λ / k) + g u / (2 * k * V) = (k ^ 2 * V ^ 2 + 2 * V ^ 2 * Λ + g u) / (2 * k * V) := by field_simp
      rw [add_assoc, this, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (max 0 (|u| - j) - k * V), mul_le_mul_of_nonneg_right y1 (show 0 ≤ 2 * k * V by positivity)]
    rw [← mul_sub, abs_mul, costL, ← mul_add, mul_div_right_comm]
    have g0 : 0 ≤ g u / (2 * k * V) := div_nonneg (le_max_left _ _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right b (abs_nonneg (img w X u - img w' X' u)), mul_le_mul_of_nonneg_left d g0]
  · rw [sum_add_distrib, ← sum_div, sum_add_distrib]
    refine add_le_add le_rfl ((div_le_div_of_nonneg_right (add_le_add e1 e2) (by positivity)).trans (le_of_eq ?_))
    field_simp; ring

theorem dist'_tri (w w' : Ω → ℝ) (γ : Ω' → ℝ) (X X' : Ω → ℝ) (Z : Ω' → ℝ) :
    dist' costL w X w' X' ≤ dist' costL w X γ Z + dist' costL w' X' γ Z := by
  classical
  set S := univ.image X ∪ univ.image X' ∪ univ.image Z
  have h0 : ∀ ω, X ω ∈ S := fun ω => by simp [S]
  have h1 : ∀ ω, X' ω ∈ S := fun ω => by simp [S]
  have h2 : ∀ ω, Z ω ∈ S := fun ω => by simp [S]
  rw [dist'_eq merges_L.zero _ _ h0 h1, dist'_eq merges_L.zero _ _ h0 h2, dist'_eq merges_L.zero _ _ h1 h2, ← sum_add_distrib]
  exact sum_le_sum fun u _ => (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem ShortRun.long_sym {R : ShortRun ι D C K Ω} {b η : ℝ} (hL : R.Long b η) (Y u : C → K → ℝ) (Y0 : ∀ c a, 0 ≤ Y c a)
    (u0 : ∀ c a, 0 ≤ u c a) (h : ∀ c a a', b ^ 2 / 2 ≤ R.len c a a' → (Y c a + Y c a') / 2 ≤ u c a + u c a') :
    η * R.avg Y ≤ 2 * R.avg u := by
  classical
  simp only [ShortRun.avg, mul_sum _ (fun c => R.data c * _)]
  refine sum_le_sum fun c _ => ?_
  rw [mul_left_comm, mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (R.data_prob.1 c)
  have k0 := (R.key_prob c).1
  let I : K → K → ℝ := fun a a' => if b ^ 2 / 2 ≤ R.len c a a' then R.key c a * R.key c a' else 0
  have sym : ∀ a a', I a a' = I a' a := fun a a' => by
    have : R.len c a a' = R.len c a' a := sum_congr rfl fun k _ => by ring
    simp only [I, this, mul_comm]
  have a1 : η * ∑ a, R.key c a * Y c a ≤ ∑ a, ∑ a', I a a' * Y c a := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hL c a) (k0 a)).trans (le_of_eq ?_)) (Y0 c a)
    rw [pr, sum_mul]
    exact sum_congr rfl fun a' _ => by
      by_cases l : b ^ 2 / 2 ≤ R.len c a a'
      · rw [if_pos (by exact l), show I a a' = _ from if_pos l, mul_comm]
      · rw [if_neg (by exact l), show I a a' = _ from if_neg l, zero_mul]
  have a2 : ∑ a, ∑ a', I a a' * Y c a = ∑ a, ∑ a', I a a' * Y c a' := by
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by rw [sym]
  have a3 := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun a' _ =>
    show I a a' * Y c a + I a a' * Y c a' ≤ 2 * (R.key c a' * (R.key c a * u c a) + R.key c a * (R.key c a' * u c a')) by
      have := mul_nonneg (k0 a) (k0 a')
      simp only [I]; split_ifs with l
      · nlinarith [h c a a' l]
      · nlinarith [u0 c a, u0 c a']
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, (R.key_prob c).2, one_mul] at a3
  simp only [← sum_mul] at a1 a2
  linarith

theorem claimOneCurious : ClaimOneCurious := by
  intro ι _ _ _ D C K Ω Ω' _ _ _ _ R m α γ out b η E hb E0 E1 hL α0 α1 ht hs γ0 hE
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = log (2 / E) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := hΛ ▸ log_nonneg (by rw [le_div_iff₀ E0]; linarith)
  have eΛ : exp (-Λ) = E / 2 := by rw [exp_neg, hΛ, exp_log (by positivity), inv_div]
  obtain ⟨s, hs'⟩ : ∃ s, s = √(1 + Λ) := ⟨_, rfl⟩
  have s0 : 0 < s := hs' ▸ sqrt_pos.2 (by positivity)
  have s2 : s ^ 2 = 1 + Λ := by rw [hs', sq_sqrt (by positivity)]
  have r2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have r0 : 0 < √2 := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = √2 * s := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have kk : k / 2 + Λ / k + 1 / k = k := by
    have : k ^ 2 = 2 * (1 + Λ) := by rw [hk, mul_pow, r2, s2]
    field_simp; linarith
  let e : ι → C → K → ℝ := fun i c a => dist' costL (R.pass c a) (R.view {i} c a) (γ i c) (out i c)
  have e0 : ∀ i c a, 0 ≤ e i c a := fun i c a => dist'_nonneg costL_nonneg ..
  let V : ι → ℝ := fun i => √(α i) * (√2 / b)
  have V0 : ∀ i, 0 ≤ V i := fun i => by positivity
  have c0 : 0 ≤ k / 2 + Λ / k := by positivity
  have weak : ∀ {f S : Ω → ℝ} {q W : ℝ}, 0 < q → q ≤ W ^ 2 →
      (∀ r, 0 ≤ r → pr f (fun ω => r < |S ω|) ≤ 2 * exp (-r ^ 2 / (2 * q))) →
      ∀ r, 0 ≤ r → pr f (fun ω => r < |S ω|) ≤ 2 * exp (-r ^ 2 / (2 * W ^ 2)) := fun q0 qW t r hr =>
    (t r hr).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith))) zero_le_two)
  have main := ShortRun.long_sym hL (fun c a => ∑ ω, R.pass c a ω)
    (fun c a => ∑ i, (V i * (k / 2 + Λ / k) * e i c a + 0 * 0 + V i * E / k) +
      ((1 / 2 + √2 / b * (k / 2 + Λ / k)) * e i₀ c a + 0 * 0 + √2 / b * E / k))
    (fun c a => sum_nonneg fun ω _ => R.pass_nonneg c a ω)
    (fun c a => add_nonneg (sum_nonneg fun i _ => by have := V0 i; have := e0 i c a; positivity)
      (by have := e0 i₀ c a; positivity)) fun c a a' l => by
    obtain ⟨d1, d0, dp⟩ := dir_spec hb l
    set v := R.dir c a a'
    have dp' : R.proxy v ≤ (√2 / b) ^ 2 := by rwa [div_pow, r2]
    let X : ι → Ω → ℝ := fun i ω => (R.piece ω i - m c i) ⬝ᵥ v
    have μ : ∀ i (φ : (ι → Fin D → ℝ) × (Fin D → ℝ) → ℝ), dist' costL (R.pass c a) (fun ω => φ (R.view {i} c a ω))
        (R.pass c a') (fun ω => φ (R.view {i} c a' ω)) ≤ e i c a + e i c a' := fun i φ =>
      (dist'_tri _ _ (γ i c) _ _ fun ω => φ (out i c ω)).trans (add_le_add
        (dist'_map merges_L (R.pass_nonneg c a) (γ0 i c) _ _ φ) (dist'_map merges_L (R.pass_nonneg c a') (γ0 i c) _ _ φ))
    have one : ∀ i, ∑ ω, R.pass c a' ω * X i ω - ∑ ω, R.pass c a ω * X i ω ≤
        V i * (k / 2 + Λ / k) * (e i c a + e i c a') + 2 * (V i * E / k) := fun i => by
      have q0 := (ht c a i v d0).1
      have αp : 0 < α i := lt_of_le_of_ne (α0 i) fun z => by simp [← z] at q0
      have qV : α i * R.proxy v ≤ V i ^ 2 := by
        rw [mul_pow, sq_sqrt (α0 i)]; exact mul_le_mul_of_nonneg_left dp' (α0 i)
      have := means_close (X := X i) (X' := X i) (j := 0) (V := V i) (R.pass_nonneg c a) (R.pass_nonneg c a') (R.pass_le c a)
        (R.pass_le c a') le_rfl (by positivity) k0 Λ0 (fun ω => (zero_add _).ge) (fun ω => (zero_add _).ge)
        (weak q0 qV (ht c a i v d0).2) (weak q0 qV (ht c a' i v d0).2)
      have m1 := μ i fun t => (t.1 i - m c i) ⬝ᵥ v
      simp only [ShortRun.view, mem_singleton, if_true] at m1
      have := mul_le_mul_of_nonneg_left m1 (mul_nonneg (V0 i) c0)
      rw [eΛ, zero_add, show 4 * V i * (E / 2) / k = 2 * (V i * E / k) by ring] at *
      linarith [neg_abs_le (∑ ω, R.pass c a ω * X i ω - ∑ ω, R.pass c a' ω * X i ω)]
    have sX : ∀ ω, (∑ i, R.piece ω i - ∑ i, m c i) ⬝ᵥ v = ∑ i, X i ω := fun ω => by
      rw [← sum_sub_distrib, sum_dotProduct]
    have q0 := (hs c a v d0).1
    have z := means_close (X := fun ω => ∑ i, X i ω + 1 / 2) (X' := fun ω => ∑ i, X i ω - 1 / 2) (j := 1 / 2) (V := √2 / b)
      (S := fun ω => (∑ i, R.piece ω i - ∑ i, m c i) ⬝ᵥ v) (S' := fun ω => (∑ i, R.piece ω i - ∑ i, m c i) ⬝ᵥ v)
      (R.pass_nonneg c a) (R.pass_nonneg c a') (R.pass_le c a) (R.pass_le c a') (by norm_num) (by positivity) k0 Λ0
      (fun ω => by rw [sX, add_comm (1 / 2 : ℝ)]; exact (abs_add_le _ _).trans (by norm_num [abs_of_pos]))
      (fun ω => by rw [sX, add_comm (1 / 2 : ℝ)]; exact (abs_sub _ _).trans (by norm_num [abs_of_pos]))
      (weak q0 dp' (hs c a v d0).2) (weak q0 dp' (hs c a' v d0).2)
    have m1 := μ i₀ fun t => (t.2 - ∑ i, m c i - R.shift c a') ⬝ᵥ v - 1 / 2
    have f1 : ∀ a₁ ω, ((R.view {i₀} c a₁ ω).2 - ∑ i, m c i - R.shift c a') ⬝ᵥ v =
        ∑ i, X i ω + (R.shift c a₁ - R.shift c a') ⬝ᵥ v := fun a₁ ω => by
      rw [← sX, ← add_dotProduct]; simp only [ShortRun.view, ShortRun.resp]; congr 1; abel
    simp only [f1, d1, sub_self, zero_dotProduct, add_zero, add_sub_assoc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at m1
    have m2 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 1 / 2 + √2 / b * (k / 2 + Λ / k) by positivity)
    have sm := sum_le_sum (s := univ) fun i _ => one i
    rw [sum_sub_distrib, sum_comm, sum_comm (f := fun i ω => R.pass c a ω * X i ω)] at sm
    rw [eΛ, show 4 * (√2 / b) * (E / 2) / k = 2 * (√2 / b * E / k) by ring] at z
    have z' := (le_abs_self _).trans z
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, mul_zero, add_zero] at z' sm m2 ⊢
    linarith
  have lin : ∀ i (x z : ℝ), 0 ≤ x → R.avg (fun c a => x * e i c a + 0 * 0 + z) ≤ x * E + z := fun i x z hx => by
    rw [avg_lin (R := R) (e i) (fun _ _ => 0)]
    linarith [mul_le_mul_of_nonneg_left (show R.avg (e i) ≤ E from hE i) hx]
  have sp := avg_lin (R := R) (fun c a => ∑ i, (V i * (k / 2 + Λ / k) * e i c a + 0 * 0 + V i * E / k))
    (fun c a => (1 / 2 + √2 / b * (k / 2 + Λ / k)) * e i₀ c a + 0 * 0 + √2 / b * E / k) 1 1 0
  simp only [one_mul, add_zero _] at sp
  rw [avg_sum] at sp
  have s1 := sum_le_sum (s := univ) fun i _ => (lin i _ (V i * E / k) (mul_nonneg (V0 i) c0)).trans_eq
    (show _ = V i * (k * E) by linear_combination V i * E * kk)
  have s3 := lin i₀ _ (√2 / b * E / k) (show 0 ≤ 1 / 2 + √2 / b * (k / 2 + Λ / k) by positivity)
  have cs : ∑ i, √(α i) ≤ √(Fintype.card ι) := by
    refine le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
    simp only [sq_sqrt (α0 _), card_univ]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) α1
  rw [← sum_mul, show ∑ i, V i = (∑ i, √(α i)) * (√2 / b) from (sum_mul ..).symm] at s1
  have s4 := mul_le_mul_of_nonneg_right cs (show 0 ≤ √2 / b * (k * E) by positivity)
  have e1 : (1 / 2 + √2 / b * (k / 2 + Λ / k)) * E + √2 / b * E / k = E / 2 + √2 / b * (k * E) := by
    linear_combination √2 / b * E * kk
  have e2 : 4 * (√(Fintype.card ι) + 1) / b * E * s = 2 * (√(Fintype.card ι) * (√2 / b * (k * E)) + √2 / b * (k * E)) := by
    rw [hk]; linear_combination (-2 * (√(Fintype.card ι) + 1) / b * E * s) * r2
  rw [← hΛ, ← hs', e2]
  simp only [add_zero, mul_zero] at main sp s1 s3
  rw [show R.avg (fun c a => ∑ ω, R.pass c a ω) = R.rate from rfl, sp] at main
  linarith

end LowerBounds.Joint
