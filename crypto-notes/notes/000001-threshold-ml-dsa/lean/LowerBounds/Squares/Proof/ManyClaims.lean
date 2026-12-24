import LowerBounds.Squares.Proof.Many
import LowerBounds.Squares.Proof.Engine

/-! # The claims on many attempts -/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory
open scoped NNReal

/-- A width for each coordinate, for any guarantee on test functions. -/
lemma many_widths {Run View : Type} [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    {J K M : ℕ} (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin J → Fin K → ℝ)
    {a b : Fin K → ℝ≥0} {h : ℝ≥0} {g p₀ B Y : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (g0 : 0 ≤ g)
    (hg : ∀ i, (a i : ℝ) + b i ≤ g * a i) (hh : 0 < h) (hp : 0 ≤ p₀) (hM : FewNonces shown x M)
    (hm : ∀ j i, (a i : ℝ) ≤ ∫ r, x r j i ^ 2 ∂P) (hY : ∀ r j, relSq a (x r j) ≤ Y ^ 2)
    (ht : ∀ r j ν, relSq a ν ≤ B ^ 2 → p₀ * Real.exp (logRatio a (x r j) ν) ≤ 1)
    (Ω : Measure (View × (Fin J → Bool × (Fin K → ℝ)))) [IsProbabilityMeasure Ω] (hτ : tail K h B Y ≤ 1)
    {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (loss : ∀ D : Data (Fin J) (Fin K) Run View, D.Good → D = ⟨P, shown, x, a, b, fun i => a i + b i,
      fun i => h * a i ^ 2 / (a i + b i), h, p₀, B⟩ →
      D.Tested Ω α β γ (J * (g * B ^ 2 / (2 * h) + ∑ i, Real.log (1 + h * a i / b i) / 2))) :
    owed J K M (tail K h B Y) h p₀ (∑ i, Real.log (1 + a i / b i) / 2) ≤
      β + γ - α + slack J K (tail K h B Y) h g B Y (∑ i, Real.log (1 + h * a i / b i) / 2) := by
  let D : Data (Fin J) (Fin K) Run View :=
    ⟨P, shown, x, a, b, fun i => a i + b i, fun i => h * a i ^ 2 / (a i + b i), h, p₀, B⟩
  have G : D.Good := ⟨ha, hb, fun _ => rfl, hh, fun _ => rfl, hp, ht⟩
  have : IsProbabilityMeasure D.P := ‹_›
  have key := Data.many G hY g0 (fun i => by simpa [D] using hg i) hM (fun j => ?_) Ω hα hα1 hβ hγ
    (by simpa only [D, Fintype.card_fin] using loss D G rfl) (by simpa using hτ)
  · have e1 : ∀ i, ((a i + b i : ℝ≥0) : ℝ) / b i = 1 + a i / b i := fun i => by
      have : (0 : ℝ) < b i := hb i
      push_cast; field_simp; ring
    simpa only [D, e1, Fintype.card_fin, owed] using key
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hm j i
    rw [integral_fintype (Integrable.of_finite)] at this
    simp only [← mul_div_assoc, ← Finset.sum_div]
    gcongr
    exact this

theorem manyWidths_holds : ManyWidthsClaim := by
  intro Run View _ _ _ _ _ _ J K M P _ shown x a b h g p₀ B Y L ha hb g0 hg hh hp hL hM hm hY ht Ω _ loss τ hτ
  have := many_widths P shown x ha hb g0 hg hh hp hM hm hY ht Ω hτ zero_le_one le_rfl hL zero_le_one (by
    rintro D G rfl
    exact Data.tested_of_klDiv G Ω hL (fun ν hν => loss ν fun j => hν j trivial) _)
  simpa only [add_sub_cancel_right] using this

theorem eventsWidths_holds : EventsWidthsClaim := by
  intro Run View _ _ _ _ _ _ J K M P _ shown x a b h g p₀ B Y C ι ε ha hb g0 hg hh hp hC hι hι1 hε hM hm hY ht Ω _
    loss τ ℓ hτ
  have l0 : 0 ≤ ℓ := Finset.sum_nonneg fun i _ => capLog_nonneg i
  have T0 : 0 ≤ (J : ℝ) * (g * B ^ 2 / (2 * h) + ℓ) := by positivity
  have := many_widths P shown x ha hb g0 hg hh hp hM hm hY ht Ω hτ le_rfl zero_le_one
    (add_nonneg (div_nonneg (mul_nonneg hC (sub_nonneg.mpr hι1)) hι.le) (mul_nonneg hε T0)) hC (by
    rintro D G rfl
    exact Data.tested_of_events G Ω hC hι hι1 hε T0 fun ν hν => loss ν fun j => hν j trivial)
  refine this.trans (le_of_eq ?_)
  have : C * (1 - ι) / ι + C = C / ι := by field_simp; ring
  linarith

/-- Equal widths, for any guarantee on test functions. -/
lemma many_uniform {Run View : Type} [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    {J K M : ℕ} (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin J → Fin K → ℝ)
    {a Γ h : ℝ≥0} {p₀ B Y : ℝ} (ha : 0 < a) (hΓ : 0 < Γ) (hh : 0 < h) (hp : 0 ≤ p₀) (hM : FewNonces shown x M)
    (hm : ∀ j, (K : ℝ) ≤ ∫ r, relSq (fun _ => a) (x r j) ∂P) (hY : ∀ r j, relSq (fun _ => a) (x r j) ≤ Y ^ 2)
    (ht : ∀ r j ν, relSq (fun _ => a) ν ≤ B ^ 2 → p₀ * Real.exp (logRatio (fun _ => a) (x r j) ν) ≤ 1)
    (Ω : Measure (View × (Fin J → Bool × (Fin K → ℝ)))) [IsProbabilityMeasure Ω] (hτ : tail K h B Y ≤ 1)
    {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (loss : ∀ D : Data (Fin J) (Fin K) Run View, D.Good → D = ⟨P, shown, x, fun _ => a, fun _ => a / Γ,
      fun _ => a + a / Γ, fun _ => h * a ^ 2 / (a + a / Γ), h, p₀, B⟩ →
      D.Tested Ω α β γ (J * ((1 + 1 / Γ) * B ^ 2 / (2 * h) + K / 2 * Real.log (1 + h * Γ)))) :
    owed J K M (tail K h B Y) h p₀ (K / 2 * Real.log (1 + Γ)) ≤
      β + γ - α + slack J K (tail K h B Y) h (1 + 1 / Γ) B Y (K / 2 * Real.log (1 + h * Γ)) := by
  have ha' : (0 : ℝ) < a := ha
  have hΓ' : (0 : ℝ) < Γ := hΓ
  let D : Data (Fin J) (Fin K) Run View :=
    ⟨P, shown, x, fun _ => a, fun _ => a / Γ, fun _ => a + a / Γ, fun _ => h * a ^ 2 / (a + a / Γ), h, p₀, B⟩
  have G : D.Good := ⟨fun _ => ha, fun _ => div_pos ha hΓ, fun _ => rfl, hh, fun _ => rfl, hp, ht⟩
  have : IsProbabilityMeasure D.P := ‹_›
  have e1 : ((a + a / Γ : ℝ≥0) : ℝ) / ((a / Γ : ℝ≥0) : ℝ) = 1 + Γ := by push_cast; field_simp; ring
  have e2 : (h : ℝ) * a / ((a / Γ : ℝ≥0) : ℝ) = h * Γ := by push_cast; field_simp
  have key := Data.many G hY (g := 1 + 1 / Γ) (by positivity) (fun i => by
    simp only [D]; push_cast; exact le_of_eq (by ring)) hM (fun j => ?_) Ω hα hα1 hβ hγ
    (by simpa only [D, e2, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
      mul_div_right_comm (K : ℝ)] using loss D G rfl) (by simpa using hτ)
  · simpa only [D, e1, e2, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
      mul_div_right_comm (K : ℝ), owed] using key
  · have := hm j
    rw [integral_fintype (Integrable.of_finite)] at this
    simp only [relSq, ← Finset.sum_div, smul_eq_mul, ← mul_div_assoc] at this
    rw [le_div_iff₀ ha'] at this
    simp only [D, ← Finset.sum_div, ← mul_div_assoc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr

theorem many_holds : ManyClaim := by
  intro Run View _ _ _ _ _ _ J K M P _ shown x a Γ h p₀ B Y L ha hΓ hh hp hL hM hm hY ht Ω _ loss τ hτ
  have := many_uniform P shown x ha hΓ hh hp hM hm hY ht Ω hτ zero_le_one le_rfl hL zero_le_one (by
    rintro D G rfl
    exact Data.tested_of_klDiv G Ω hL (fun ν hν => loss ν fun j => hν j trivial) _)
  simpa only [add_sub_cancel_right] using this

theorem events_holds : EventsClaim := by
  intro Run View _ _ _ _ _ _ J K M P _ shown x a Γ h p₀ B Y C ι ε ha hΓ hh hp hC hι hι1 hε hM hm hY ht Ω _ loss τ ℓ hτ
  have l0 : 0 ≤ ℓ := mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have T0 : 0 ≤ (J : ℝ) * ((1 + 1 / Γ) * B ^ 2 / (2 * h) + ℓ) := by positivity
  have := many_uniform P shown x ha hΓ hh hp hM hm hY ht Ω hτ le_rfl zero_le_one
    (add_nonneg (div_nonneg (mul_nonneg hC (sub_nonneg.mpr hι1)) hι.le) (mul_nonneg hε T0)) hC (by
    rintro D G rfl
    exact Data.tested_of_events G Ω hC hι hι1 hε T0 fun ν hν => loss ν fun j => hν j trivial)
  refine this.trans (le_of_eq ?_)
  have : C * (1 - ι) / ι + C = C / ι := by field_simp; ring
  linarith

/-- The arithmetic at 2,816 coordinates. -/
lemma price_numbers {J m : ℕ} {Γ p₀ B Y : ℝ} (h1 : 1 ≤ Γ) (h2 : Γ ≤ 2 ^ 20) (hJ : (J : ℝ) ≤ 2 ^ 64)
    (hQ : 2 ^ 59 ≤ J * p₀) (b1 : 1 / 2 ^ 22 ≤ B) (b2 : B ≤ 1) (y0 : 0 ≤ Y) (hBY : B * Y ≤ 2816) :
    let h := B ^ 2 / 11264
    let τ := tail 2816 h B Y
    let ℓ := ((2816 : ℕ) : ℝ) / 2 * Real.log (1 + h * Γ)
    τ ≤ 1 ∧ J * ((1 + 1 / Γ) * B ^ 2 / (2 * h) + ℓ) ≤ 2 ^ 83 ∧
      (owed J 2816 (2 ^ m) τ h p₀ (((2816 : ℕ) : ℝ) / 2 * Real.log (1 + Γ)) ≤ 2 + slack J 2816 τ h (1 + 1 / Γ) B Y ℓ →
        J * p₀ * 2816 * (Real.logb 2 (1 + Γ) / 2 - 0.002) ≤ m) := by
  intro h τ ℓ
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) b1
  have h0 : 0 < h := by positivity
  have hB2 : B ^ 2 ≤ 1 := by nlinarith
  have hh : h ≤ 1 / 11264 := by simp only [h]; gcongr
  have hl : 1 / 2 ^ 44 / 11264 ≤ h := by
    simp only [h]; gcongr
    calc (1 : ℝ) / 2 ^ 44 = (1 / 2 ^ 22) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have hY2 : h * Y ^ 2 ≤ 704 := by
    have : (B * Y) ^ 2 ≤ 2816 ^ 2 := by gcongr
    simp only [h]; nlinarith
  have t0 : 0 ≤ τ := (Real.exp_pos _).le
  have t1 : τ ≤ 1 / 2 ^ 200 := by
    have e1 : -B ^ 2 / (4 * h) = -2816 := by simp only [h]; field_simp; norm_num
    have e2 : τ ≤ Real.exp (-(200 : ℕ)) := by
      simp only [τ, tail, e1]; push_cast
      exact Real.exp_le_exp.mpr (by linarith)
    refine e2.trans ?_
    rw [Real.exp_neg, ← Real.exp_one_pow, one_div]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have j0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have jt : J * τ ≤ 1 / 2 ^ 136 := by
    calc _ ≤ (2 : ℝ) ^ 64 * (1 / 2 ^ 200) := by gcongr
      _ = _ := by norm_num
  have jt0 : 0 ≤ J * τ := by positivity
  have pw : (1 + τ) ^ J ≤ 1 + 1 / 10 ^ 6 := by
    calc _ ≤ Real.exp τ ^ J := by gcongr; linarith [Real.add_one_le_exp τ]
      _ = Real.exp (J * τ) := (Real.exp_nat_mul τ J).symm
      _ ≤ 1 / (1 - J * τ) := Real.exp_bound_div_one_sub_of_interval jt0 (jt.trans_lt (by norm_num))
      _ ≤ _ := by
          have : J * τ ≤ 1 / 10 ^ 7 := jt.trans (by norm_num)
          rw [div_le_iff₀ (by linarith)]; nlinarith
  have pw0 : 0 ≤ (1 + τ) ^ J := by positivity
  have l0 : 0 ≤ ℓ := mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have l1 : ℓ ≤ 2 ^ 17 := by
    have a1 := Real.log_le_sub_one_of_pos (show 0 < 1 + h * Γ by positivity)
    have a2 : h * Γ ≤ 1 / 11264 * 2 ^ 20 := by gcongr
    simp only [ℓ]; push_cast; linarith
  have g1 : (1 + 1 / Γ) * B ^ 2 / (2 * h) ≤ 11264 := by
    have a1 : 1 / Γ ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    have e : (1 + 1 / Γ) * B ^ 2 / (2 * h) = (1 + 1 / Γ) * 5632 := by simp only [h]; field_simp; norm_num
    rw [e]; linarith
  have g0 : 0 ≤ (1 + 1 / Γ) * B ^ 2 / (2 * h) := by positivity
  have T1 : J * ((1 + 1 / Γ) * B ^ 2 / (2 * h) + ℓ) ≤ 2 ^ 83 := by
    calc _ ≤ (2 : ℝ) ^ 64 * (11264 + 2 ^ 17) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨t1.trans (by norm_num), T1, fun key => ?_⟩
  have sl : slack J 2816 τ h (1 + 1 / Γ) B Y ℓ ≤ 1 := by
    rw [slack]
    calc _ ≤ (1 : ℝ) / 2 ^ 136 * (1 + 2 * 2 ^ 84) := by
          gcongr
          · linarith
          · push_cast; linarith
      _ ≤ 1 := by norm_num
  set s := Real.log (1 + Γ) with hs
  have s0 : 0 ≤ s := Real.log_nonneg (by linarith)
  have s1 : s ≤ 15 := by
    have : s ≤ Real.log (2 ^ 21) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  set Q := J * p₀ with hQ'
  have A1 : 1 - 1 / 50000 ≤ (1 - J * τ) * Real.exp (-(2816 : ℕ) * h ^ 2 / 2) := by
    have a1 := Real.add_one_le_exp (-(2816 : ℕ) * h ^ 2 / 2)
    have a2 : h ^ 2 ≤ (1 / 11264) ^ 2 := by gcongr
    have a3 : 1 - 12 / 10 ^ 6 ≤ Real.exp (-(2816 : ℕ) * h ^ 2 / 2) := by push_cast at a1 ⊢; linarith
    have a4 : J * τ ≤ 1 / 10 ^ 7 := jt.trans (by norm_num)
    calc _ ≤ (1 - 1 / 10 ^ 7) * (1 - 12 / 10 ^ 6 : ℝ) := by norm_num
      _ ≤ _ := by gcongr; linarith
  rw [owed, Nat.cast_pow, Real.log_pow] at key
  set A := (1 - J * τ) * Real.exp (-(2816 : ℕ) * h ^ 2 / 2) with hA
  set u := (m : ℝ) * Real.log ((2 : ℕ) : ℝ) with hu
  have u0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg 2)
  have X : A * Q * (((2816 : ℕ) : ℝ) / 2 * s) - (1 + τ) ^ J * u ≤ Q * 2816 * (24 / 2 ^ 15) := by
    have a1 := key.trans (add_le_add le_rfl sl)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at a1
    have a2 : h * (Q * 2816 * (24 / 2 ^ 15)) ≥ 6 := by
      calc (6 : ℝ) = 1 / 2 ^ 44 / 11264 * (2 ^ 59 * 2816 * (24 / 2 ^ 15)) := by norm_num
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left (by linarith) h0
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have Z : Q * 2816 * (s / 2 - 0.00138) ≤ u := by
    by_contra hc
    rw [not_le] at hc
    have a1 : (1 - 1 / 50000) * (Q * s) ≤ A * (Q * s) := by gcongr
    have a2 : (1 + τ) ^ J * u ≤ (1 + 1 / 10 ^ 6) * u := by gcongr
    have a3 : Q * s ≤ Q * 15 := by gcongr
    push_cast at X
    nlinarith
  rw [Real.logb, hu] at *
  push_cast at Z
  have : Q * 2816 * (s / Real.log 2 / 2 - 0.002) * Real.log 2 ≤ m * Real.log 2 := by
    have e : Q * 2816 * (s / Real.log 2 / 2 - 0.002) * Real.log 2 = Q * 2816 * (s / 2 - 0.002 * Real.log 2) := by
      field_simp
    rw [e]
    refine le_trans ?_ Z
    gcongr Q * 2816 * ?_
    linarith
  exact le_of_mul_le_mul_right this (by linarith)

theorem price_holds : PriceClaim := by
  intro F Cell Run View _ _ _ _ _ _ _ J m E P _ a Γ p₀ B Y ha h1 h2 hJ hQ b1 b2 y0 hBY hm hY ht Ω _ loss
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) b1
  obtain ⟨n1, n2, n3⟩ := price_numbers (m := m) (Γ := Γ) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast hJ) hQ b1 b2 y0 hBY
  have hp : 0 ≤ p₀ := by
    by_contra hc
    have : (J : ℝ) * p₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg J) (not_le.mp hc).le
    linarith [show (0 : ℝ) < 2 ^ 59 by positivity]
  have few : FewNonces E.shown E.attemptNonce (2 ^ m) := fun v => by
    refine le_trans ?_ ((engineCount_holds F Cell Run View _ m E).2 v)
    have : E.attemptNonce = (fun y j i => y (finProdFinEquiv (j, i))) ∘ E.nonce := rfl
    rw [this, Set.image_comp]
    exact Set.ncard_image_le (Set.toFinite _)
  let h : ℝ≥0 := ⟨B ^ 2 / 11264, by positivity⟩
  have h0 : 0 < h := by change (0 : ℝ) < B ^ 2 / 11264; positivity
  have hΓ : 0 < Γ := lt_of_lt_of_le one_pos h1
  refine n3 ?_
  rcases loss with loss | ⟨C, ι, ε, c0, i0, i1, c1, e0, e1, loss⟩
  · exact many_holds Run View J 2816 (2 ^ m) P E.shown E.attemptNonce a Γ h p₀ B Y 2 ha hΓ h0 hp zero_le_two few
      (by exact_mod_cast hm) hY ht Ω (by simpa using loss) n1
  · refine (events_holds Run View J 2816 (2 ^ m) P E.shown E.attemptNonce a Γ h p₀ B Y C ι ε ha hΓ h0 hp c0 i0 i1 e0
      few (by exact_mod_cast hm) hY ht Ω loss n1).trans (add_le_add ?_ le_rfl)
    have : ε * (J * ((1 + 1 / Γ) * B ^ 2 / (2 * (B ^ 2 / 11264)) +
        ((2816 : ℕ) : ℝ) / 2 * Real.log (1 + B ^ 2 / 11264 * Γ))) ≤ 1 / 2 ^ 100 * 2 ^ 83 :=
      (mul_le_mul_of_nonneg_left n2 e0).trans (by gcongr)
    change C / ι + ε * (J * ((1 + 1 / Γ) * B ^ 2 / (2 * (B ^ 2 / 11264)) +
        ((2816 : ℕ) : ℝ) / 2 * Real.log (1 + B ^ 2 / 11264 * Γ))) ≤ 2
    linarith [show (1 : ℝ) / 2 ^ 100 * 2 ^ 83 ≤ 0.1 by norm_num]

end LowerBounds.Squares

end
