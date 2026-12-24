import RimeCapped.Proof.Early.Step
/-! # The early box against the late box, and Lemma 5 from its parts -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Real Common Row Early
open scoped ENNReal

theorem stopTerm_nonneg (ρ : Row) : 0 ≤ stopTerm ρ := by unfold stopTerm; positivity

theorem earlyLate_of (hR : Readings) : EarlyLate := by
  intro ρ κ f A g S st m p T k
  have h1 := (one_le_e1 f).1
  have h2 : 1 ≤ 1 + 2 ^ 22 * (κ.e1 - 1) := le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.2 h1))
  have near := beneath_hidden (touch S) (obs S A) (next S) (late S A) (K := factor κ.e1 (1 + 2 ^ 22 * (κ.e1 - 1))) (E := error)
    (Inv := fun i u => Fine S A i.1 i.2 u.1 u.2)
    (fun i => one_le_mul (one_le_pow₀ (ENNReal.one_le_ofReal.2 h1)) (one_le_pow₀ (ENNReal.one_le_ofReal.2 h2)))
    (fun x u i h => Early.step h1 h2 st (reads hR f g m) h x) (alone p T) ⟨.empty, fun _ => none, S.start⟩ (fun _ => PMF.pure 0)
    (ρ.Qa, range ρ.Qa) Fine.start
  have early (v) : (lawWith (hidden (touch S) (obs S A) (next S)) (alone p T) (⟨.empty, fun _ => none, S.start⟩, v)).map Prod.fst =
      law (Box.run true S A p) T := by rw [← lawWith_early, Box.run, law_beside]; rfl
  have hk : factor κ.e1 (1 + 2 ^ 22 * (κ.e1 - 1)) (ρ.Qa, range ρ.Qa) ≤ .ofReal k := by
    rw [factor, card_range, ← mul_pow, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (exp (κ.e1 - 1) * exp (2 ^ 22 * (κ.e1 - 1))) ^ ρ.Qa := by
          gcongr <;> linarith [add_one_le_exp (κ.e1 - 1), add_one_le_exp (2 ^ 22 * (κ.e1 - 1))]
      _ = k := by rw [← exp_add, ← exp_nat_mul]; congr 1; ring
  have he : error (ρ.Qa, range ρ.Qa) = .ofReal (stopTerm ρ) := by
    rw [error, stopTerm, div_eq_mul_one_div (ρ.Qa : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [early, PMF.bind_const] at near
  rw [← answer_late, ← law_beside] at near
  have near := near.mono hk he.le ind ind_le_one
  rw [mean_ind_true, mean_ind_true] at near
  have k0 : 0 ≤ k := (exp_pos _).le
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)) near.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal k0,
      ENNReal.toReal_ofReal (stopTerm_nonneg ρ)] at this
  · have := toReal_le_mul_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top near.1
    rwa [ENNReal.toReal_ofReal k0, ENNReal.toReal_ofReal (stopTerm_nonneg ρ)] at this

/-! ## Lemma 5 -/
theorem own_stable (ρ : Row) (x φ : Centre) : (own ρ x φ).Stable := fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
theorem copy_stable (ρ : Row) (V φ : Centre) (ω : Tape ρ) : (copy ρ V φ ω).Stable := fun _ _ _ _ =>
  ⟨fun _ h => by simp only [copy, update_of_ne h.ne], fun _ _ _ _ => rfl, fun _ => rfl⟩
theorem le_of_toReal_le {a b : ℝ≥0∞} {k e : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hk : 0 ≤ k) (he : 0 ≤ e) (h : a.toReal ≤ k * b.toReal + e) :
    a ≤ .ofReal k * b + .ofReal e := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_add (by positivity) he]
  exact ENNReal.ofReal_le_ofReal h

theorem slots_of (hE : EarlyLate) (hL : LateCopy) : Slots := by
  intro ρ κ f A g x φ p T late early m
  have h1 := sub_nonneg.2 (one_le_e1 f).1
  have s0 := stopTerm_nonneg ρ
  have o0 (p : P Prop) : 0 ≤ odds p T := ENNReal.toReal_nonneg
  set k := exp ((2 ^ 22 + 1) * ρ.Qa * (κ.e1 - 1)) with hk
  set k' := exp (ρ.Qa * (κ.e1 - 1)) with hk'
  have k0 : 0 ≤ k := (exp_pos _).le
  have k1 : 1 ≤ k' := one_le_exp (by positivity)
  have kk : k * k' ≤ boxFactor ρ κ := by
    rw [hk, hk', ← exp_add, boxFactor]
    exact exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ρ.Qa) h1])
  have k2 : k ≤ boxFactor ρ κ := (le_mul_of_one_le_right k0 k1).trans kk
  rcases List.mem_pair.1 m with rfl | rfl
  · obtain ⟨a, b⟩ := hE ρ κ f A g _ (own_stable ρ x φ) (List.mem_cons_self ..) p T
    exact ⟨a.trans (mul_le_mul_of_nonneg_right k2 (add_nonneg (o0 _) s0)), b.trans (by gcongr; exact o0 _)⟩
  have : IsProbabilityMeasure (standard.prod (tapes ρ)) := by unfold tapes standard normal; infer_instance
  obtain ⟨a, b⟩ := hL ρ κ f A g x φ p T
  have near (ω : Centre × Tape ρ) := hE ρ κ f A g _ (copy_stable ρ (noisy ρ x ω.1) φ ω.2) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) p T
  have fin (F : Centre × Tape ρ → PMF Prop) : ∫⁻ ω, F ω True ∂standard.prod (tapes ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω => PMF.coe_le_one _ _).trans (by simp))
  have lift (F G : Centre × Tape ρ → PMF Prop) {e : ℝ} (he : 0 ≤ e) (h : ∀ ω, (F ω True).toReal ≤ k * (G ω True).toReal + e) :
      (∫⁻ ω, F ω True ∂standard.prod (tapes ρ)).toReal ≤ k * (∫⁻ ω, G ω True ∂standard.prod (tapes ρ)).toReal + e := by
    have : ∫⁻ ω, F ω True ∂standard.prod (tapes ρ) ≤ .ofReal k * ∫⁻ ω, G ω True ∂standard.prod (tapes ρ) + .ofReal e := by
      refine (lintegral_mono fun ω => le_of_toReal_le (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) k0 he (h ω)).trans_eq ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    have := toReal_le_mul_add (fin G) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top this
    rwa [ENNReal.toReal_ofReal k0, ENNReal.toReal_ofReal he] at this
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _)) a
  have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans k1)] at a b
  have c := lift _ _ (mul_nonneg k0 s0) fun ω => (near ω).1.trans_eq (mul_add _ _ _)
  have d := lift _ _ s0 fun ω => (near ω).2
  refine ⟨?_, ?_⟩
  · calc _ ≤ k' * (k * onCopy A x φ p T + k * stopTerm ρ) := a.trans (mul_le_mul_of_nonneg_left c (zero_le_one.trans k1))
      _ = k * k' * (onCopy A x φ p T + stopTerm ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right kk (add_nonneg ENNReal.toReal_nonneg s0)
  · calc _ ≤ k * (k' * late) + stopTerm ρ := d.trans (add_le_add_left (mul_le_mul_of_nonneg_left b k0) _)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact o0 _
end RimeCapped
