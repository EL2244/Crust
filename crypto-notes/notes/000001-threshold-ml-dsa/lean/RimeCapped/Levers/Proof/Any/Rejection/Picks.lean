import RimeCapped.Levers.Proof.Rejection.Arming
/-! # The pick when it may fail, and planting at any bias -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {g : Seed → Out}

/-- **The pick.** If g/k times the mean of ψ at a fit value is at most b, then so is the mean of ψ at the pick, where no pick counts as b. -/
theorem mean_pick_or {ch : Out → Challenge} (h : ∃ o, ρ.Fits (ch o)) (hk : (ρ.k : ℕ) ≤ ρ.g) (s : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ) (ψ : Out → ℝ≥0∞)
    {b : ℝ≥0∞} (hb : .ofReal (ρ.g / ρ.k) * mean (fitLaw ρ ch) ψ ≤ b) :
    mean (unif (Deal ρ)) (fun d => (pick (ch ∘ d.1) (s (ch ∘ d.1)) d.2).elim b fun n => ψ (d.1 n)) ≤ b := by
  have k0 : (0 : ℝ) < ρ.k := Nat.cast_pos.2 ρ.k.pos
  let full (os : Fin ρ.G → Out) := #(firsts (ch ∘ os)) = ρ.g
  have one (i : Fin ρ.g) : (mean (unif (Fin ρ.G → Out)) fun os => (nth ch os i).elim 0 fun n => ψ (os n)) =
      mean (unif (Fin ρ.G → Out)) (fun os => ind (full os)) * mean (fitLaw ρ ch) ψ := by
    rw [← redraw ch h i fun os n => ψ (os n), ← mean_mul_const]
    refine congrArg _ (funext fun os => ?_)
    obtain ⟨c, n, e⟩ | ⟨c, e⟩ := nth_cases ch os i <;> simp [e, ind, full, c]
  have all : mean (unif (Fin ρ.G → Out)) (fun os => if full os then (∑ n ∈ firsts (ch ∘ os), ψ (os n)) * (ρ.k : ℝ≥0∞)⁻¹ else 0) =
      mean (unif (Fin ρ.G → Out)) (fun os => ind (full os)) * (.ofReal (ρ.g / ρ.k) * mean (fitLaw ρ ch) ψ) := by
    have e (os) : (if full os then (∑ n ∈ firsts (ch ∘ os), ψ (os n)) * (ρ.k : ℝ≥0∞)⁻¹ else 0) =
        (∑ i : Fin ρ.g, (nth ch os i).elim 0 fun n => ψ (os n)) * (ρ.k : ℝ≥0∞)⁻¹ := by
      split_ifs with c
      · exact congrArg (· * _) ((numbers_earlier.sum_among c ρ.g _).trans
          (sum_congr (filter_true_of_mem fun n hn => c ▸ numbers_earlier.2 n hn) fun _ _ => rfl)).symm
      · simp only [nth, among_none c, Option.elim_none, sum_const_zero, zero_mul]
    simp only [e, mean_mul_const, mean_sum, one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos k0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]; ring
  rw [mean_unif_prod]
  refine le_trans (mean_mono (g' := fun os => (if full os then (∑ n ∈ firsts (ch ∘ os), ψ (os n)) * (ρ.k : ℝ≥0∞)⁻¹ else 0) + ind (¬ full os) * b) _
    fun os _ => ?_) ?_
  · by_cases c : full os
    · rw [if_pos c, ind_neg (not_not.2 c), zero_mul, add_zero, mean_unif, Fintype.card_fin, div_eq_mul_inv]
      refine mul_le_mul_left (le_trans (le_of_eq (sum_congr rfl fun u _ => ?_))
        (((numbers_rank (s := s (ch ∘ os))).sum_among c ρ.k fun n => ψ (os n)).le.trans (sum_le_sum_of_subset (filter_subset ..)))) _
      obtain ⟨n, e⟩ := (numbers_rank (s := s (ch ∘ os))).exists_among c (u.2.trans_le hk)
      simp only [pick_eq, e, Option.elim_some]
    · simp only [pick_eq, among_none c, Option.elim_none, mean_const, if_neg c, ind_pos c, one_mul, zero_add, le_refl]
  · rw [mean_add, all, mean_mul_const]
    refine (add_le_add_left (mul_le_mul_right hb _) _).trans (le_of_eq ?_)
    rw [← add_mul, mean_ind_add_not, one_mul]

/-- A planted list has g fit values just if the list had them. -/
theorem planted_full {s arm} (h : ∀ o ∈ arm, ρ.Fits (chal g o)) (d : Deal ρ) (i : Fin ρ.g) (b : Bool) :
    #(firsts (chal g ∘ (planted g s arm d i b).1.1)) = ρ.g ↔ #(firsts (chal g ∘ d.1)) = ρ.g := by
  obtain ⟨c, n, e⟩ | ⟨c, e⟩ := nth_cases (chal g) d.1 i <;> simp only [planted, e, Option.elim_some, Option.elim_none]
  rcases arm with _ | o
  · rfl
  · simp only [Option.elim_some, comp_update]
    rw [firsts_update (fits_of_mem (among_some e).2.1) (h o rfl)]
theorem planted_short {s arm} {d : Deal ρ} (c : #(firsts (chal g ∘ d.1)) ≠ ρ.g) (i : ℕ) (b : Bool) : planted g s arm d i b = (d, b) := by
  rw [planted, nth, among_none c]; rfl
/-- **If g values are fit, the planted list, the rank and the hit are uniform values, a uniform rank and a coin of bias 1/M,** for each M ≥ g/k above 1. -/
theorem planting_bias {M : ℝ} (hk : (ρ.k : ℕ) ≤ ρ.g) (hM : (ρ.g : ℝ) / ρ.k ≤ M) (M1 : 1 < M) (h : ∃ o, ρ.Fits (chal g o))
    (s : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ) (φ : Deal ρ × Bool → ℝ≥0∞) :
    mean ((coin (ρ.g / ρ.k / M)).bind fun b => if b then (fitLaw ρ (chal g)).map some else .pure none) (fun arm =>
      mean (unif (Deal ρ)) fun d => mean (unif (Fin ρ.g)) fun i => if #(firsts (chal g ∘ d.1)) = ρ.g then φ (planted g s arm d i false) else 0) =
      mean (unif (Deal ρ)) fun d => if #(firsts (chal g ∘ d.1)) = ρ.g then mean (coin (1 / M)) fun b => φ (d, b) else 0 := by
  have k0 : (0 : ℝ) < ρ.k := Nat.cast_pos.2 ρ.k.pos
  have g0 : (0 : ℝ) < ρ.g := Nat.cast_pos.2 ρ.g.pos
  have hk' : (ρ.k : ℝ) ≤ ρ.g := Nat.cast_le.2 hk
  have p0 : 0 ≤ ρ.g / ρ.k / M := by positivity
  have p1 : ρ.g / ρ.k / M ≤ 1 := (div_le_one (by linarith)).2 hM
  have M0 : 0 ≤ 1 / M := by positivity
  have M2 : 1 / M ≤ 1 := (div_le_one (by linarith)).2 M1.le
  let m (os : Fin ρ.G → Out) (b : Bool) := mean (unif (Fin ρ.k)) fun u => φ ((os, u), b)
  let Φ (os : Fin ρ.G → Out) (n : Fin ρ.G) := (Sim.ranked (chal g ∘ os) (s (chal g ∘ os)) n).elim (m os false) fun u => φ ((os, u), true)
  let full (os : Fin ρ.G → Out) := #(firsts (chal g ∘ os)) = ρ.g
  have one (arm : Option Out) : (mean (unif (Deal ρ)) fun d => mean (unif (Fin ρ.g)) fun i => if full d.1 then φ (planted g s arm d i false) else 0) =
      mean (unif (Fin ρ.g)) fun i => mean (unif (Fin ρ.G → Out)) fun os =>
        (nth (chal g) os i).elim 0 fun n => arm.elim (m os false) fun o => Φ (update os n o) n := by
    rw [mean_comm, mean_congr _ fun i _ => mean_unif_prod _]
    refine congrArg _ (funext fun i => congrArg _ (funext fun os => ?_))
    obtain ⟨c, n, e⟩ | ⟨c, e⟩ := nth_cases (chal g) os i <;> simp only [planted, e, Option.elim_some, Option.elim_none]
    · simp only [full, if_pos c]
      rcases arm with _ | o
      · rfl
      · simp only [Option.elim_some, Φ]
        rcases Sim.ranked _ _ n with _ | u
        · rfl
        · exact mean_const _ (φ ((update os n o, u), true))
    · simp only [full, if_neg c, mean_const]
  have armed : (mean (fitLaw ρ (chal g)) fun o => mean (unif (Fin ρ.g)) fun i => mean (unif (Fin ρ.G → Out)) fun os =>
      (nth (chal g) os i).elim 0 fun n => Φ (update os n o) n) = mean (unif (Fin ρ.G → Out)) fun os =>
      if full os then .ofReal (ρ.k / ρ.g) * m os true + .ofReal ((ρ.g - ρ.k) / ρ.g) * m os false else 0 := by
    have swap (i : Fin ρ.g) : (mean (fitLaw ρ (chal g)) fun o => mean (unif (Fin ρ.G → Out)) fun os => (nth (chal g) os i).elim 0 fun n => Φ (update os n o) n) =
        mean (unif (Fin ρ.G → Out)) fun os => (nth (chal g) os i).elim 0 (Φ os) := by
      refine (mean_comm ..).trans ((mean_congr _ fun os _ => ?_).trans (redraw (chal g) h i Φ))
      rcases nth (chal g) os i with _ | n
      exacts [mean_const .., rfl]
    rw [mean_comm, mean_congr _ fun i _ => swap i, mean_comm]
    refine congrArg _ (funext fun os => ?_)
    split_ifs with c
    · rw [mean_unif, Fintype.card_fin]
      refine (congrArg (· / _) ((numbers_earlier.sum_among c ρ.g _).trans ((sum_congr (filter_true_of_mem fun n hn => c ▸ numbers_earlier.2 n hn)
        fun _ _ => rfl).trans (sum_ranked hk c ..)))).trans ?_
      have e : ∑ u, φ ((os, u), true) = (ρ.k : ℕ) * m os true := by
        rw [show m os true = _ from mean_unif _, Fintype.card_fin, ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 ρ.k.ne_zero) (ENNReal.natCast_ne_top _)]
      rw [← Nat.cast_sub (R := ℝ) (show (ρ.k : ℕ) ≤ ρ.g from hk), ENNReal.ofReal_div_of_pos g0, ENNReal.ofReal_div_of_pos g0, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.add_div, e]
      simp only [div_eq_mul_inv, mul_right_comm]
    · simp only [nth, among_none c, Option.elim_none, mean_const]
  have unarmed : (mean (unif (Fin ρ.g)) fun i => mean (unif (Fin ρ.G → Out)) fun os => (nth (chal g) os i).elim 0 fun _ => m os false) =
      mean (unif (Fin ρ.G → Out)) fun os => if full os then m os false else 0 := by
    rw [mean_comm]
    refine congrArg _ (funext fun os => (mean_congr _ fun i _ => ?_).trans (mean_const ..))
    obtain ⟨c, n, e⟩ | ⟨c, e⟩ := nth_cases (chal g) os i <;> simp [e, full, c]
  rw [mean_bind, mean_coin p0 p1]
  simp only [if_true, Bool.false_eq_true, if_false, mean_map, mean_pure]
  simp only [show ∀ d : Deal ρ, (#(firsts (chal g ∘ d.1)) = ρ.g) = full d.1 from fun _ => rfl, one, Option.elim_some, Option.elim_none, armed, unarmed,
    ← mean_mul, ← mean_add]
  rw [mean_unif_prod]
  refine congrArg _ (funext fun os => ?_)
  split_ifs
  · rw [mean_comm, mean_coin M0 M2, mul_add, ← mul_assoc, ← mul_assoc, add_assoc, ← add_mul, ← ENNReal.ofReal_mul p0, ← ENNReal.ofReal_mul p0,
      ← ENNReal.ofReal_add (mul_nonneg p0 (div_nonneg (by linarith) g0.le)) (by linarith)]
    congr 3 <;> field_simp
    ring
  · simp
end RimeCapped.Levers.Reject
