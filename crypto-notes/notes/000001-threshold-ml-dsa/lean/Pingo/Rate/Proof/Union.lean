import Pingo.Rate.Proof.Rows

/-! # The union over all rests, and the claims -/
noncomputable section
namespace Pingo.Rate
open Classical Finset Real Common Common.Spectrum Coin Squares Ramp
open scoped ENNReal

/-- If each rest fails with a chance of at most `ε`, a deal passes with a chance of at least `1 - n ε`. -/
theorem union {ρ : Row} {X : Type} (P : PMF ((X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair)) {ε : ℝ} (h0 : 0 ≤ ε)
    {good : Part → Prop} (h : ∀ A i, #A = ρ.active → i ∈ A → mean P (fun d => ind ¬good (d.1.2 i A)) ≤ .ofReal ε) :
    1 - ρ.N.choose ρ.active * ρ.active * ε ≤
      (P.toOuterMeasure {d | ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, good (d.1.2 i A)}).toReal := by
  set E := fun d : (X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair => ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, good (d.1.2 i A)
  have bad : mean P (fun d => ind ¬E d) ≤ .ofReal (ρ.N.choose ρ.active * ρ.active * ε) := by
    calc mean P (fun d => ind ¬E d)
        ≤ mean P fun d => ∑ A ∈ powersetCard ρ.active univ, ∑ i ∈ A, ind ¬good (d.1.2 i A) := mean_mono _ fun d _ => by
          refine le_trans (ind_mono fun n => ?_) ((ind_exists_mem_le _ fun A => ∃ i ∈ A, ¬good (d.1.2 i A)).trans
            (sum_le_sum fun A _ => ind_exists_mem_le _ _))
          simp only [E, not_forall] at n
          obtain ⟨A, hA, i, hi, n⟩ := n
          exact ⟨A, mem_powersetCard.2 ⟨subset_univ _, hA⟩, i, hi, n⟩
      _ ≤ ∑ A ∈ powersetCard ρ.active (univ : Finset (Fin ρ.N)), (ρ.active : ℝ≥0∞) * .ofReal ε := by
          rw [mean_sum]
          refine sum_le_sum fun A hA => ?_
          have hA := (mem_powersetCard.1 hA).2
          rw [mean_sum]
          exact (sum_le_card_nsmul _ _ _ fun i hi => h A i hA hi).trans_eq (by rw [hA, nsmul_eq_mul])
      _ = _ := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have one : mean P (fun d => ind (E d)) + mean P (fun d => ind ¬E d) = 1 := by
    rw [← mean_add]; simp only [ind_add_ind_not, mean_const]
  have := congrArg ENNReal.toReal one
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind] at this
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) bad
  simp only [ENNReal.toReal_one] at *
  linarith

theorem smooth {n : ℕ} (h : n ≤ 2 ^ 40) : ENNReal.ofReal (1 + Gauss.delta 3) ^ n ≤ .ofReal (1000001 / 1000000) := by
  have d0 := Gauss.delta_nonneg 3
  have d1 : Gauss.delta 3 ≤ 1 / 2 ^ 100 := Gauss.delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-255.2 : ℝ) ≤ -(100 : ℕ) by norm_num)).trans_eq (by rw [rpow_neg zero_le_two, rpow_natCast, one_div]))
  have n1 : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h
  have x1 : n * Gauss.delta 3 ≤ 1 / 2 ^ 60 := (mul_le_mul n1 d1 d0 (by positivity)).trans_eq (by norm_num)
  rw [← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) (show _ ≤ exp (Gauss.delta 3) by linarith [add_one_le_exp (Gauss.delta 3)]) n).trans ?_)
  rw [← exp_nat_mul]
  refine (exp_le_exp.2 x1).trans ((exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))

theorem coord_tail {X ι : Type} [Fintype ι] {P : PMF X} {φ : X → ι → ℝ} {v : ι → ℝ} {C : ℝ≥0∞} (h : Tilt P φ v 0 C) (c : ι) {a t : ℝ}
    (t0 : 0 ≤ t) (big : -(a * t) + t ^ 2 * v c / 2 ≤ -82) : mean P (fun x => ind (a < |φ x c|)) ≤ C * .ofReal (2 / 10 ^ 35) := by
  have one (s : ℝ) (hs : s ^ 2 = t ^ 2) : mean P (fun x => .ofReal (exp (-(a * t))) * .ofReal (exp (s * φ x c))) ≤ C * .ofReal (1 / 10 ^ 35) := by
    have := h (Pi.single c s)
    rw [Fintype.prod_eq_single c fun i hi => by simp [normalTilt, hi]] at this
    simp only [Pi.zero_apply, neg_zero, zero_mul, zero_add, Pi.single_apply, ite_mul, sum_ite_eq', mem_univ, if_true, normalTilt, mul_zero,
      add_zero, sqrt_one, inv_one, one_mul, mul_one, hs] at this
    rw [mean_mul]
    refine (mul_le_mul_right this _).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((exp_le_exp.2 big).trans ?_)) _
    rw [exp_neg, ← one_div, show (82 : ℝ) = (82 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 82))
  rw [show (2 / 10 ^ 35 : ℝ) = 1 / 10 ^ 35 + 1 / 10 ^ 35 by ring, ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  refine le_trans ?_ (add_le_add (one t rfl) (one (-t) (neg_sq t)))
  rw [← mean_add]
  refine mean_mono _ fun x _ => ?_
  unfold ind; split_ifs with e
  · simp only [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    rcases lt_abs.1 e with e | e
    · exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
    · exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  · exact zero_le

theorem ranged_rate : RangedRate := by
  intro ρ row ramp
  have hc := rows_check ρ row ramp
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨cert, hs, big, few, m1, m2, small, ε0, ⟨w1, w2⟩, lev, -⟩ := hc
  have cert' := cert
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at cert'
  obtain ⟨⟨k0, μ0, -, -, ω, -⟩, -⟩ := cert'
  have hw := (rowsWide_proof ρ row).1
  have ε1 : (0 : ℝ) ≤ (certOf ρ).ε := by exact_mod_cast ε0
  have main := union ((rampOf ρ).deal ρ (rampRule ρ)) (ε := 1000001 / 1000000 * ((certOf ρ).ε + 2816 * (2 / 10 ^ 35))) (by positivity)
    (good := fun x => x.Passes ρ ∧ Ranged x) fun A i hA hi => by
    have card (n : ℕ) : Fintype.card (Sets ρ.N n) ≤ 2 ^ 25 := (Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos few)
    have : Countable ((rampOf ρ).Draw ρ) := Function.Injective.countable (f := fun d => (d.piece, d.est)) fun d d' e => by
      cases d; cases d'; simpa using e
    have sm := smooth (n := 2816 * (Fintype.card (Sets ρ.N (rampOf ρ).s) + Fintype.card (Sets ρ.N (ρ.active - 1))))
      (by have := card (rampOf ρ).s; have := card (ρ.active - 1); omega)
    have tilt := (tilt_ramp hi hA hs big (μ := fun c => 128 * ((certOf ρ).μ * (certOf ρ).k) /
      byPart (variance ρ false : ℝ) (variance ρ true) c) fun c => by
        have k0 : (0 : ℝ) < (certOf ρ).k := by exact_mod_cast k0
        have μ0 : (0 : ℝ) ≤ (certOf ρ).μ := by exact_mod_cast μ0
        have := var_pos hw false; have := var_pos hw true
        unfold byPart; split_ifs
        · exact ⟨by positivity, by exact_mod_cast m1⟩
        · exact ⟨by positivity, by exact_mod_cast m2⟩).mono sm
    have flat := (tilt_ramp hi hA hs big (μ := 0) fun c => by simp).mono sm
    have far (c : Place) := coord_tail flat c (a := byPart 127 31 c) (t := byPart 1.3 7 c) (by unfold byPart; split_ifs <;> norm_num) (by
      have w1 : ((restVar ρ).1 : ℝ) ≤ 98 := by exact_mod_cast w1
      have w2 : ((restVar ρ).2 : ℝ) ≤ 5 := by exact_mod_cast w2
      unfold restVar at w1 w2
      unfold byPart; split_ifs <;> linarith)
    have sum := (mean_sum univ _ _).trans_le (sum_le_card_nsmul _ _ _ fun c _ => far c)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at sum
    rw [deal, mean_map', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add ε1 (by norm_num), mul_add]
    refine le_trans ?_ (add_le_add (ideal_fails hw cert tilt) (sum.trans_eq (by norm_num)))
    rw [← mean_add]
    refine mean_mono _ fun d _ => le_trans (ind_mono fun bad => ?_) ((ind_or_le _ _).trans
      (add_le_add_right (ind_exists_mem_le univ fun c => byPart 127 31 c < |unrounded i A d c|) _))
    by_contra! ⟨good, near⟩
    have L0 : 0 < Ramp.scale ρ := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp; omega)
    refine bad (show (d.store (rampRule ρ) i A).Passes ρ ∧ Ranged (d.store (rampRule ρ) i A) from ?_)
    rw [Draw.store, if_pos hi]
    refine ⟨passes_of_ideal (x := (d.part 0 i A).rest) row ω (by positivity) (fun j t => by exact_mod_cast (rest_near hi hA 0 d j t).1)
      (fun j t => (rest_near hi hA 0 d j t).2) small good _, fun j t => ?_⟩
    have a := (rest_near hi hA (rampRule ρ) d j t).2
    have b := near (j, t) (mem_univ _)
    have c : ((1 / (2048 * Ramp.scale ρ) : ℚ) : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ Ramp.scale ρ := by exact_mod_cast L0
      push_cast; rw [div_le_one (by positivity)]; linarith
    have e := abs_sub_abs_le_abs_sub ((d.part (rampRule ρ) i A).rest j t) (unrounded i A d (j, t))
    unfold byPart at b
    split_ifs at b ⊢ <;> linarith
  have lev := (Rat.cast_le (K := ℝ)).2 lev
  push_cast at lev
  rw [factor, ← mul_div_assoc, one_le_div (by norm_num)]
  exact lev.trans (mul_le_mul_of_nonneg_right main (by positivity))

theorem ramp_rate : RampRate := fun ρ row ramp => by
  have hc := rows_check ρ row ramp
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨(ranged_rate ρ row ramp).trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (mean_ind _ _ ▸ mean_ind_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ fun d hd A hA i hi => (hd A hA i hi).1)) (by unfold factor; positivity)), ?_⟩
  rw [factor, div_le_iff₀ (by norm_num)]
  exact le_trans (Nat.cast_le.2 hc.2.2.2.2.2.2.2.2.2.2) (by norm_num)

/-- The figures at the true factor give the figures at each larger one. -/
theorem figures_of_rate {N : Budget} {ρ : Row} {p R₀ x y : ℝ} (h0 : 0 ≤ p) (h : 1 ≤ p * R₀) (fig : ∀ R, p * R = 1 → N.Figures ρ R x y) :
    N.Figures ρ R₀ x y := by
  have p0 : 0 < p := h0.lt_of_ne fun e => by rw [← e, zero_mul] at h; linarith
  have R : p⁻¹ ≤ R₀ := by rwa [inv_le_iff_one_le_mul₀' p0]
  obtain ⟨a, b⟩ := fig _ (mul_inv_cancel₀ p0.ne')
  exact ⟨fun c => (a c).trans (by gcongr), fun c => (b c).trans (by gcongr)⟩

theorem in_bits : InBits := by
  intro N ρ R x y fig b hb hR
  have root {r e : ℝ} {m : ℕ} (r0 : 0 ≤ r) (he : e * (1000 : ℕ) = m) (h : r ^ 1000 ≤ 2 ^ m) : r ≤ 2 ^ e :=
    le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) (by positivity) (by rwa [← rpow_natCast (2 ^ e), ← rpow_mul zero_le_two, he, rpow_natCast])
  have key : b.1 ≤ 2 ^ (b.2 - 0.588) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine root (m := 178) (by norm_num) (by norm_num) ?_
      rw [show (1.131 : ℝ) = 1131 / 1000 by norm_num, div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (by decide +kernel : 1131 ^ 1000 ≤ 2 ^ 178 * 1000 ^ 1000)
    · refine root (m := 433) (by norm_num) (by norm_num) ?_
      rw [show (1.35 : ℝ) = 135 / 100 by norm_num, div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (by decide +kernel : 135 ^ 1000 ≤ 2 ^ 433 * 100 ^ 1000)
  have m : 0 ≤ max y (1 / 2 ^ 192) := le_max_of_le_right (by positivity)
  refine ⟨fun c => (fig.1 c).trans ?_, fun c => (fig.2 c).trans ?_⟩
  · rw [show b.2 = 0.588 + (b.2 - 0.588) by ring, rpow_add two_pos]; gcongr; exact hR.trans key
  · rw [show b.2 + 0.1 = 0.688 + (b.2 - 0.588) by ring, rpow_add two_pos]; gcongr; exact hR.trans key
end Pingo.Rate
