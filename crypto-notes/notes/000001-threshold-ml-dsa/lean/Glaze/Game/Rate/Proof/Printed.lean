import Glaze.Game.Rate.Proof.Bridge
import Glaze.Game.Rate.Proof.Plain8of8
import Glaze.Game.Rate.Proof.Plain12of12
import Glaze.Game.Rate.Proof.Plain16of16
import Glaze.Game.Rate.Proof.Plain20of20
/-! # The printed rule: a rest with short coefficients and room for the worst errors passes -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Common.Spectrum Common.Subgaussian Classical Finset Real
open scoped ENNReal
variable {ρ : Row} {J : Job} {w : ℚ}

/-- The floor of the root, in units of the root of `w`. -/
def least (ρ : Row) (w : ℚ) : ℝ := √((1 - ρ.spare) / w) / 1024

theorem printed_fits (h : Meets ρ J w) {R : ℚ} (k : (0.99999 * J.U) ^ 2 * (1 - ρ.spare) ≤ ρ.scaleLo ^ 2 * w ∧ J.U * R ≤ 20000 ∧ 0 < J.U ∧
    0 ≤ ρ.scaleLo) (x : Pair) (h4 : stat J.w J.A (fun j => loads ρ x j / w) ≤ J.q) (top : ∀ j, max √(loads ρ x j / w) (least ρ w) ≤ R)
    (short : ∀ t, t ≠ 0 → |J.U * coef (fun j => max √(loads ρ x j / w) (least ρ w)) t| ≤ 364)
    (room : ∀ e : Fin 128 → ℝ, (∀ j, |e j| ≤ 255) → (∑ j, e j ^ 2) / 128 ≤ 63.76 →
      J.U ^ 2 * stat J.w J.A (fun j => (max √(loads ρ x j / w) (least ρ w) + 87.4 / J.U + e j / J.U) ^ 2) ≤ J.b₀ ^ 2) :
    ρ.Clears x (ρ.printed x) := by
  obtain ⟨S0, Shi, Slo, ω1, res⟩ := scale_facts h
  have w0 : (0 : ℝ) < w := by exact_mod_cast h.2.2.1
  have U0 : (0 : ℝ) < J.U := by exact_mod_cast k.2.2.1
  have g0 : ∀ j, 0 ≤ loads ρ x j := fun j => by rw [loads_eq]; exact energy_nonneg _ _ _
  set τ : Fin 128 → ℝ := fun j => max √(loads ρ x j / w) (least ρ w) with hτ
  set V : ℝ := ρ.scale * √(w / (1 - ρ.spare)) with hV
  have V0 : 0 < V := by positivity
  have V2 : V ^ 2 * (1 - ρ.spare) = ρ.scale ^ 2 * w := by rw [hV, mul_pow, sq_sqrt (by positivity)]; field_simp
  have VU : V ≤ J.U := by
    have : (ρ.scaleHi : ℝ) ^ 2 * w ≤ J.U ^ 2 * (1 - ρ.spare) := by
      exact_mod_cast (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) h.2.2.1.le) (by norm_num)).trans h.2.2.2.2.2.2.2.1
    refine (pow_le_pow_iff_left₀ V0.le U0.le two_ne_zero).1 (le_of_mul_le_mul_right (V2.trans_le (le_trans (by gcongr) this)) ω1)
  have UV : 0.99999 * J.U ≤ V := by
    have := (Rat.cast_le (K := ℝ)).2 k.1
    push_cast at this
    have l0 : (0 : ℝ) ≤ ρ.scaleLo := by exact_mod_cast k.2.2.2
    refine (pow_le_pow_iff_left₀ (by positivity) V0.le two_ne_zero).1 (le_of_mul_le_mul_right ?_ ω1)
    rw [V2]; norm_num at this ⊢; exact this.trans (by gcongr)
  have fl : V * least ρ w = ρ.scale / 1024 := by
    rw [hV, least, mul_assoc, ← mul_div_assoc, ← sqrt_mul (by positivity), show w / (1 - ρ.spare) * ((1 - ρ.spare) / w : ℝ) = 1 by field_simp,
      sqrt_one]; ring
  have T : ∀ j, ρ.scale * max √(loads ρ x j / (1 - ρ.spare)) (2⁻¹ ^ 10) = V * τ j := fun j => by
    rw [hτ, mul_max_of_nonneg _ _ V0.le, mul_max_of_nonneg _ _ S0.le, fl, hV, mul_assoc, ← sqrt_mul (by positivity),
      show w / (1 - ρ.spare) * (loads ρ x j / w) = loads ρ x j / (1 - ρ.spare) by field_simp]
    congr 1; ring
  have τ0 : ∀ j, 0 ≤ τ j := fun j => le_max_of_le_left (sqrt_nonneg _)
  set κ : Fin 128 → ℤ := fun t => round (coef (fun j => V * τ j) t) with hκ
  have κ1 : ∀ t, t ≠ 0 → |κ t| ≤ 364 := fun t ht => by
    have : |coef (fun j => V * τ j) t| ≤ 364 := by
      rw [show coef (fun j => V * τ j) t = V * coef τ t by simp only [coef, mul_assoc, ← mul_sum, mul_div_assoc], abs_mul, abs_of_pos V0]
      have := short t ht
      rw [abs_mul, abs_of_pos U0] at this
      exact (mul_le_mul_of_nonneg_right VU (abs_nonneg _)).trans this
    have r := abs_le.1 (abs_sub_round (coef (fun j => V * τ j) t))
    obtain ⟨a, b⟩ := abs_le.1 this
    have a' : (-365 : ℝ) < κ t := by simp only [κ]; linarith
    have b' : (κ t : ℝ) < 365 := by simp only [κ]; linarith
    have a' : -365 < κ t := by exact_mod_cast a'
    have b' : κ t < 365 := by exact_mod_cast b'
    exact abs_le.2 ⟨by omega, by omega⟩
  set ε : Fin 128 → ℝ := fun t => κ t - coef (fun j => V * τ j) t with hε
  have ε1 : ∀ t, |ε t| ≤ 1 / 2 := fun t => by rw [abs_sub_comm]; exact abs_sub_round _
  have tw : ∀ t, 0 ≤ twice t := fun t => by unfold twice; split_ifs <;> norm_num
  have val : ∀ j, vals (fun t => κ t) j = V * τ j + vals ε j := fun j => by
    rw [← congrFun (vals_coef fun j => V * τ j) j]
    simp only [vals, ← sum_add_distrib, ε]
    exact sum_congr rfl fun t _ => by ring
  have size : ∀ j, |vals ε j| ≤ 85.35 := fun j => (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun t => 1 / 2 * (twice t * |cs t j|))
    fun t _ => by
      rw [abs_mul, abs_mul, abs_of_nonneg (tw t)]
      nlinarith [mul_le_mul_of_nonneg_left (ε1 t) (mul_nonneg (tw t) (abs_nonneg (cs t j)))]).trans (by
    rw [← mul_sum]; linarith [sum_abs_cs j]))
  have sq : (∑ j, vals ε j ^ 2) / 128 ≤ 63.75 := by
    have tws : ∑ t, twice t = 255 := by rw [Fin.sum_univ_succ]; simp [twice, Fin.succ_ne_zero]; norm_num
    rw [mean_vals_sq]
    refine (sum_le_sum (g := fun t => twice t * (1 / 4)) fun t _ => mul_le_mul_of_nonneg_left ?_ (tw t)).trans (by rw [← sum_mul, tws]; norm_num)
    nlinarith [abs_le.1 (ε1 t)]
  set m : ℝ := ⨆ j, V * τ j * (1 + 10⁻¹ ^ 9) - vals (fun t => κ t) j with hm
  have z : ρ.printed x = fun t => if t = 0 then κ t + (⌈m⌉ + 1) else κ t := by
    have e : (fun t => if t = 0 then κ t else max (-364) (min 364 (κ t))) = κ := funext fun t => by
      split_ifs with ht
      · rfl
      · obtain ⟨a, b⟩ := abs_le.1 (κ1 t ht); rw [min_eq_right b, max_eq_right a]
    have v := fun j => value_selfAdjoint κ 1 j
    simp only [div_one] at v
    simp only [Row.printed, cs_eq, res, load_eq, T]
    change (fun t => if t = 0 then (fun t => if t = 0 then κ t else max (-364) (min 364 (κ t))) t + (⌈⨆ j, V * τ j * (1 + 10⁻¹ ^ 9) - (value
      (fun t => selfAdjoint (fun t => if t = 0 then κ t else max (-364) (min 364 (κ t))) t) (upper j)).re⌉ + 1) else
      (fun t => if t = 0 then κ t else max (-364) (min 364 (κ t))) t) = _
    rw [e]
    simp only [v, hm]
  have val' : ∀ j, vals (fun t => ρ.printed x t) j = V * τ j + vals ε j + (⌈m⌉ + 1) := fun j => by
    have e : ∀ t, twice t * (ρ.printed x t : ℝ) * cs t j = twice t * κ t * cs t j + if t = 0 then (⌈m⌉ + 1 : ℝ) else 0 := fun t => by
      rw [z]; dsimp only; split_ifs with ht
      · subst ht; rw [cs_zero, twice, if_pos rfl]; push_cast; ring
      · rw [add_zero]
    rw [← val, vals, sum_congr rfl fun t _ => e t, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), vals]
  have up' : ∀ j, V * τ j * (1 + 10⁻¹ ^ 9) ≤ vals (fun t => ρ.printed x t) j := fun j => by
    have h1 : V * τ j * (1 + 10⁻¹ ^ 9) - vals (fun t => κ t) j ≤ m := le_ciSup (f := fun j => V * τ j * (1 + 10⁻¹ ^ 9) - vals (fun t => κ t) j)
      (Finite.bddAbove_range _) j
    rw [val] at h1
    rw [val']; linarith [Int.le_ceil m]
  have up : ∀ j, V * τ j ≤ vals (fun t => ρ.printed x t) j := fun j =>
    (le_mul_of_one_le_right (mul_nonneg V0.le (τ0 j)) (by norm_num)).trans (up' j)
  have lift : (⌈m⌉ + 1 : ℝ) ≤ 87.36 := by
    have : m ≤ 85.36 := ciSup_le fun j => by
      have a : (J.U : ℝ) * R ≤ 20000 := by exact_mod_cast k.2.1
      have b := mul_le_mul VU (top j) (τ0 j) U0.le
      rw [val]; linarith [(abs_le.1 (size j)).1]
    linarith [Int.ceil_lt_add_one m]
  refine clears_of_values h x h4 (fun t ht => by rw [z]; simpa only [if_neg ht] using κ1 t ht) (fun j => ⟨?_, ?_⟩) ?_
  · have a := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) V0.le)
      (by norm_num)).trans (up' j)) 2
    rw [mul_pow, mul_pow, sq_sqrt (div_nonneg (g0 j) w0.le)] at a
    have := g0 j
    calc ρ.scale ^ 2 * (loads ρ x j * (1 + 10⁻¹ ^ 9)) = V ^ 2 * (loads ρ x j / w) * (1 + 10⁻¹ ^ 9) * (1 - ρ.spare) := by
          rw [mul_right_comm, mul_right_comm (V ^ 2), V2]; field_simp
      _ ≤ V ^ 2 * (loads ρ x j / w) * (1 + 10⁻¹ ^ 9) ^ 2 * (1 - ρ.spare) := by gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right a ω1.le
  · exact le_trans (mul_le_mul_of_nonneg_right (fl.ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) V0.le)) (by norm_num)) (up' j)
  · have q : J.U / V ≤ 1.00002 := by rw [div_le_iff₀ V0]; linarith
    have q0 : 0 ≤ J.U / V := by positivity
    have w1 : (0 : ℝ) ≤ J.w := by rw [h.1]; norm_num
    have A1 : (0 : ℝ) ≤ J.A := by rw [h.2.1]; norm_num
    have r := room (fun j => J.U / V * vals ε j) (fun j => by rw [abs_mul, abs_of_nonneg q0]; nlinarith [size j, abs_nonneg (vals ε j)]) (by
      simp only [mul_pow, ← mul_sum]
      rw [mul_div_assoc]
      nlinarith [mul_le_mul (pow_le_pow_left₀ q0 q 2) sq (by positivity) (by norm_num)])
    have s := stat_shift w1 A1 (m := 87.4 / J.U - (⌈m⌉ + 1) / V) (by
      rw [sub_nonneg, div_le_div_iff₀ V0 U0]; nlinarith) (a := fun j => vals (fun t => ρ.printed x t) j / V)
      fun j => div_nonneg ((mul_nonneg V0.le (τ0 j)).trans (up j)) V0.le
    have e1 : ∀ j, vals (fun t => ρ.printed x t) j / V + (87.4 / J.U - (⌈m⌉ + 1) / V) = τ j + 87.4 / J.U + J.U / V * vals ε j / J.U :=
      fun j => by rw [val']; field_simp; ring
    have e2 : ∀ j, vals (fun t => ρ.printed x t) j ^ 2 = V ^ 2 * (vals (fun t => ρ.printed x t) j / V) ^ 2 := fun j => by field_simp
    simp only [e1] at s
    rw [funext e2, stat_mul (sq_nonneg V)]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ V0.le VU 2) s ?_ (sq_nonneg _)) r
    unfold stat; positivity

/-- At `T = N` the pieces are independent. -/
theorem sound_of_pieces (h : ρ ∈ rows.drop 8) (k : Meets ρ J w) {ε R : ℝ} (ε1 : ε ≤ 1) (ε0 : 0 ≤ ε) (R0 : 0 < R) (hR : 1 ≤ R * (1 - ε) ^ ρ.N)
    (miss : ∀ i, mean (deal ρ) (fun d => ind ¬ ρ.Clears ((d.heldBy i).share univ i - 0) (ρ.printed ((d.heldBy i).share univ i - 0))) ≤ .ofReal ε) :
    ∃ r ≤ R, (ρ.trier []).Sound r := by
  obtain ⟨e, T0, -, D1, -⟩ := rows_even ρ h
  have hS : #(univ : Finset (Party ρ)) = ρ.T := by rw [card_univ, Fintype.card_fin, e]
  obtain ⟨U, hU⟩ := share_even e D1 hS ⟨0, e ▸ T0⟩
  have one : ENNReal.ofReal (1 - ε) ≤ mean (wide ρ.α) fun x => ind (ρ.Clears x (ρ.printed x)) := by
    have a := miss ⟨0, e ▸ T0⟩
    simp only [hU, sub_zero] at a
    rw [mean_deal_piece U fun x => ind ¬ ρ.Clears x (ρ.printed x)] at a
    rw [ENNReal.ofReal_sub _ ε0, ENNReal.ofReal_one, tsub_le_iff_right, ← mean_ind_add_not (wide ρ.α) fun x => ρ.Clears x (ρ.printed x)]
    exact add_le_add le_rfl a
  have card : Fintype.card (PieceSet ρ) = ρ.N := by
    rw [Fintype.card_finset_len, Fintype.card_fin, e, Nat.choose_symm_of_eq_add (a := ρ.N - 1) (b := 1) (by omega), Nat.choose_one_right]
  have all : ENNReal.ofReal ((1 - ε) ^ ρ.N) ≤ (deal ρ).toOuterMeasure {d | (ρ.trier []).pass d} := by
    rw [← mean_ind, ENNReal.ofReal_pow (by linarith), ← card, ← card_univ, ← prod_const]
    refine (prod_le_prod' fun _ _ => one).trans ((mean_pi_prod (fun _ : PieceSet ρ => wide ρ.α)
      fun _ x => ind (ρ.Clears x (ρ.printed x))).ge.trans ?_)
    have : mean (Subgaussian.pi fun _ : PieceSet ρ => wide ρ.α) (fun y => ∏ V, ind (ρ.Clears (y V) (ρ.printed (y V)))) =
        mean (deal ρ) fun d => ∏ V, ind (ρ.Clears (d.piece V) (ρ.printed (d.piece V))) := by
      simp only [deal, mean_bind', mean_pure', mean_const, indep_eq_pi]
    rw [this]
    refine mean_mono _ fun d _ => ?_
    by_cases p : (ρ.trier []).pass d
    · rw [ind_pos p]; exact prod_le_one' fun _ _ => ind_le_one _
    · obtain ⟨V, hV⟩ : ∃ V, ¬ ρ.Clears (d.piece V) (ρ.printed (d.piece V)) := by
        by_contra c
        refine p fun S hS _ i _ => ?_
        obtain ⟨V, hV⟩ := share_even e D1 hS i
        simp only [cut_even h, hV, sub_zero]
        exact ⟨_, List.mem_cons_self, not_not.1 fun k => c ⟨V, k⟩⟩
      rw [prod_eq_zero (mem_univ V) (ind_neg hV)]; exact zero_le
  have fin : (deal ρ).toOuterMeasure {d | (ρ.trier []).pass d} ≠ ⊤ := by rw [← mean_ind]; exact mean_ind_ne_top _ _
  have low := (ENNReal.ofReal_le_iff_le_toReal fin).1 all
  exact trier_sound k _ _ R0 (hR.trans (mul_le_mul_of_nonneg_left low R0.le))

theorem printed_of_cert (hρ : ρ ∈ rows.drop 8) {ε R : ℚ} {H : Spectrum.Chain} (h1 : J.plainFirst H = true) (h2 : J.plainClose H = true)
    (h3 : J.total H ≤ ε) (h : Meets ρ J ρ.evenB ∧ (J.a = ρ.evenA / ρ.evenB ∧ J.b = 1) ∧ J.μ = 3 / 2 ∧
      ((0.99999 * J.U) ^ 2 * (1 - ρ.spare) ≤ ρ.scaleLo ^ 2 * ρ.evenB ∧ J.U * (H.n * H.δ) ≤ 20000 ∧ 0 < J.U ∧ 0 ≤ ρ.scaleLo) ∧
      (0 ≤ H.S.s ∧ (1 - ρ.spare) / ρ.evenB ≤ (1024 * H.S.s) ^ 2) ∧ 0 ≤ ε ∧ (1 + 1 / 10 ^ 3) * ε ≤ 1 ∧ 0 < R ∧
      1 ≤ R * (1 - (1 + 1 / 10 ^ 3) * ε) ^ ρ.N) : ∃ r ≤ (R : ℝ), (ρ.trier []).Sound r := by
  obtain ⟨k, e, μ, k', ⟨s0, hs⟩, ε0, ε1, R0, hR⟩ := h
  have w0 := k.2.2.1
  refine sound_of_pieces hρ k (ε := ((1 + 1 / 10 ^ 3) * ε : ℚ)) (by exact_mod_cast ε1) (by positivity) (by exact_mod_cast R0)
    (by exact_mod_cast hR) fun i => ?_
  have m := Mgf.job w0 e (mgf_even_wide hρ (μ₀ := J.μ / ρ.evenB) (by rw [μ]; positivity) (by rw [div_mul_cancel₀ _ w0.ne', μ])
    (S := univ) (by rw [card_univ, Fintype.card_fin, (rows_even ρ hρ).1]) i)
  have b := Job.plain_sound m (fun d _ j => div_nonneg (by rw [loads_eq]; exact energy_nonneg _ _ _) (by exact_mod_cast w0.le)) h1 h2
    (f := least ρ ρ.evenB) (by
      rw [least, div_le_iff₀ (by norm_num), mul_comm, sqrt_le_iff]
      exact ⟨by positivity, by exact_mod_cast hs⟩)
    (E := fun d => stat J.w J.A (fun j => loads ρ ((d.heldBy i).share univ i - 0) j / ρ.evenB) ≤ J.q →
      ρ.Clears ((d.heldBy i).share univ i - 0) (ρ.printed ((d.heldBy i).share univ i - 0)))
    fun d top short room h4 => printed_fits k k' _ h4 top short room
  refine (mean_ind_mono _ fun d _ hn c => hn (c.2 c.1)).trans (b.trans ?_)
  rw [Rat.cast_mul, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast h3))

theorem rate_mono {Δ Δ' : Dealer ρ} {R R' : ℝ} (s : Δ.Sound R) (s' : Δ'.Sound R') (h : ∀ d, Δ.pass d → Δ'.pass d) : R' ≤ R := by
  have le := ENNReal.toReal_mono (a := (deal ρ).toOuterMeasure {d | Δ.pass d}) (b := (deal ρ).toOuterMeasure {d | Δ'.pass d}) (by rw [← mean_ind]; exact mean_ind_ne_top _ _)
    ((deal ρ).toOuterMeasure.mono (show {d | Δ.pass d} ⊆ _ from h))
  have a := s.rate
  have b := s'.rate
  have x0 := lt_of_le_of_ne ENNReal.toReal_nonneg (left_ne_zero_of_mul_eq_one a).symm
  have r0 := (mul_pos_iff_of_pos_left x0).1 (a ▸ one_pos)
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right le r0.le]) (x0.trans_le le)

theorem ratePrinted : RatePrinted := by
  suffices ∀ p ∈ (rows.drop 8).zip printedRates, ∃ R ≤ p.2, (p.1.trier []).Sound R from fun p hp =>
    ⟨this p hp, fun Δ R s keep => let ⟨_, h, s'⟩ := this p hp; (rate_mono s' s keep).trans h⟩
  intro p hp
  simp only [rows, printedRates, List.drop, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact_mod_cast printed_of_cert (R := 1.82) (by simp [rows]) Plain8of8.first Plain8of8.close Plain8of8.total (by decide +kernel)
  · exact_mod_cast printed_of_cert (R := 1.68) (by simp [rows]) Plain12of12.first Plain12of12.close Plain12of12.total (by decide +kernel)
  · exact_mod_cast printed_of_cert (R := 2.02) (by simp [rows]) Plain16of16.first Plain16of16.close Plain16of16.total (by decide +kernel)
  · exact_mod_cast printed_of_cert (R := 2.61) (by simp [rows]) Plain20of20.first Plain20of20.close Plain20of20.total (by decide +kernel)
end Glaze.Game.Rate
