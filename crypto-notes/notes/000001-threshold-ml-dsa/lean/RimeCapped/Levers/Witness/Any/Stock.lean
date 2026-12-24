import RimeCapped.Levers.Witness.Any.Claims
import RimeCapped.Levers.Earned.Proof.Rows.Plan
import RimeCapped.Levers.Proof.Any.Rows.Rest
import RimeCapped.Levers.Proof.Share.Main
import RimeCapped.Witness.Stock
import RimeCapped.Witness.Any.SmallStock
/-! # A small row on stock pieces, with all levers on -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Common Levers.Row
open RimeCapped.Wit (smallChoice grid_le small_certified smallFits stock_clip peak_of_sum sum_abs_ball)
open RimeCapped.Any.Wit (lintegral_energy exp_neg_le)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {m : ℕ} {st : Bool} {v : ℝ}

theorem small_var (I : (small m st v).Places) : (∀ i, (24000 : ℝ) ^ 2 ≤ (small m st v).var1 i) ∧ ∀ p, (8184 : ℝ) ^ 2 ≤ var I p := by
  refine ⟨fun i => ?_, fun p => ?_⟩
  · unfold var1; split_ifs <;> norm_num [small]
  · unfold var byRow; split_ifs <;> norm_num [small]
/-- One pair of constants bounds the coarse normalisers for each number of nonces. -/
theorem small_coarse {h : ℝ} (hh : 1 ≤ h) : let ρ := small m st v; let N := ρ.byRow (1.001 / 16368 : ℝ) (1.001 / 32736)
    (∀ p a, normaliser (ρ.dA p) (h * ρ.byRow ρ.VA ρ.VW p - 0 * ρ.VB) a ≤ N p) ∧ 0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * N p) := by
  intro ρ N
  refine ⟨fun p a => ?_, ?_⟩
  · simp only [dA, Ls, N, byRow]
    split_ifs
    · rw [show 523776 / (ρ.L : ℕ) = 16368 from show 523776 / 32 = 16368 by norm_num]
      show normaliser 16368 (h * 16368 ^ 2 - 0 * 8184 ^ 2) a ≤ 1.001 / 16368
      exact (grid_le (by norm_num) (by push_cast; linarith) a).trans (by norm_num)
    · rw [show 523776 / (ρ.L0 : ℕ) = 32736 from show 523776 / 16 = 32736 by norm_num]
      show normaliser 32736 (h * 32736 ^ 2 - 0 * 8184 ^ 2) a ≤ 1.001 / 32736
      exact (grid_le (by norm_num) (by push_cast; linarith) a).trans (by norm_num)
  · have e (p) : 16 * ρ.Ls p / (q * N p) = 16 * ((32 : ℕ+) : ℕ) / (q * (1.001 / 16368) : ℝ) := by
      simp only [Ls, N, byRow]
      split_ifs
      · rfl
      · change 16 * ((16 : ℕ) : ℝ) / _ = 16 * ((32 : ℕ) : ℝ) / _
        norm_num [q]
    simp only [e, prod_const, card_univ, Fintype.card_fin]
    exact RimeCapped.Wit.small_rate
theorem small_good : mean (unif Mat) (fun A => ind ¬ Good (small m st v) smallChoice A) ≤ .ofReal (1 / 2 ^ 200) := by
  have hm := Smoothing.certified_sound (by norm_num) (by norm_num) small_certified
  refine Smoothing.markov_unif (fun A => Smoothing.epsA A ((16767 ^ 2 : ℚ) : ℝ) ((1651 ^ 2 : ℚ) : ℝ))
    (fun A => Smoothing.epsA_nonneg A (by norm_num) (by norm_num)) _ (b := 1 / 2 ^ 240) (by positivity) (fun A hA I => le_trans ?_ hA)
    (((Smoothing.mean_eps_le (by norm_num)).trans hm).trans_eq (by rw [div_mul_div_comm, one_mul, ← pow_add]))
  obtain ⟨u, w⟩ := small_var I
  refine Smoothing.epsM_mono _ ?_ ?_ <;> rintro (i | i)
  · exact Smoothing.dualVar_pos (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (lt_of_lt_of_le (by norm_num) (u _)))
  · exact Smoothing.dualVar_pos (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (lt_of_lt_of_le (by norm_num) (w _)))
  · refine Smoothing.dualVar_anti (v := ((16767 ^ 2 : ℚ) : ℝ)) (by norm_num) (show _ ≤ (1 / 2 : ℝ) * _ from ?_)
    have := u (finProdFinEquiv i)
    push_cast; linarith
  · refine Smoothing.dualVar_anti (v := ((1651 ^ 2 : ℚ) : ℝ)) (by norm_num) (show _ ≤ (1 / 2 : ℝ) * _ from ?_)
    have := w (finProdFinEquiv i)
    push_cast; linarith
theorem small_nu {c : Challenge} (hc : Peak 2401 c) (I : (small m st v).Places) (x : Centre) :
    1000 * nu I c x ^ 2 ≤ 2401000 / 24000 ^ 2 * energy x.1 + 2401000 / 8184 ^ 2 * energy x.2 := by
  obtain ⟨u, w⟩ := small_var I
  have h1 : ∑ i, ((small m st v).shift c x).1 i * ((small m st v).shift c x).1 i / (small m st v).var1 i ≤ energy (scale c x.1) / 24000 ^ 2 := by
    rw [energy, sum_div]
    refine sum_le_sum fun p _ => (div_le_div_of_nonneg_left (mul_self_nonneg _) (by norm_num) (u p)).trans_eq ?_
    exact show (1 - 0) * scale c x.1 p * ((1 - 0) * scale c x.1 p) / 24000 ^ 2 = scale c x.1 p ^ 2 / 24000 ^ 2 by ring
  have h2 : ∑ p, ((small m st v).shift c x).2 p * ((small m st v).shift c x).2 p / var I p ≤ energy (scale c x.2) / 8184 ^ 2 := by
    rw [energy, sum_div]
    refine sum_le_sum fun p _ => (div_le_div_of_nonneg_left (mul_self_nonneg _) (by norm_num) (w p)).trans_eq ?_
    exact show (1 - 0) * scale c x.2 p * ((1 - 0) * scale c x.2 p) / 8184 ^ 2 = scale c x.2 p ^ 2 / 8184 ^ 2 by ring
  have p1 := hc.lift x.1; have p2 := hc.lift x.2
  unfold nu Row.inner
  rw [sq_sqrt (add_nonneg (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (le_trans (by norm_num) (u p)))
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (le_trans (by norm_num) (w p))))]
  linarith
theorem small_admissible (v0 : 0 < v) (v1 : v ≤ 25 / 3) {c : Challenge} (hc : Peak 2401 c) (I : (small m st v).Places) : Admissible I c := by
  have (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  have a := lintegral_energy (n := 5) (t := 2401000 / 24000 ^ 2) (b := 0.037) v0
    ((exp_neg_le (y := 1 - 2 * (2401000 / 24000 ^ 2) * (25 / 3)) 3 (by norm_num) (by norm_num [sum_range_succ]) (by norm_num)).trans (by linarith))
  have b := lintegral_energy (n := 6) (t := 2401000 / 8184 ^ 2) (b := 0.457) v0
    ((exp_neg_le (y := 1 - 2 * (2401000 / 8184 ^ 2) * (25 / 3)) 7 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num)).trans (by linarith))
  refine (lintegral_mono (g := fun x : Centre => .ofReal (exp (2401000 / 24000 ^ 2 * energy x.1)) * .ofReal (exp (2401000 / 8184 ^ 2 * energy x.2)))
    fun x => ?_).trans ?_
  · refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal (le_of_le_of_eq (exp_le_exp.2 ?_) (exp_add _ _))) (ENNReal.ofReal_mul (exp_pos _).le)
    have := small_nu hc I x
    change 1000 * _ - (0 * energy x.1 + 0 * energy x.2 - 0) ≤ _
    linarith
  have m (n : ℕ) (t : ℝ) : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (exp (t * energy y)) := by unfold energy; fun_prop
  rw [lintegral_prod_mul (f := fun y : Vec 5 ℝ => .ofReal (exp (2401000 / 24000 ^ 2 * energy y)))
    (g := fun y : Vec 6 ℝ => .ofReal (exp (2401000 / 8184 ^ 2 * energy y))) (m _ _).aemeasurable (m _ _).aemeasurable]
  refine (mul_le_mul' a b).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num [small]))
theorem small_fits (c : Challenge) : (small m st v).Fits c ↔ (∀ i, (small m st v).fixed i ≠ 0 → c i = (small m st v).fixed i) ∧ c ∈ Ball :=
  and_congr_right fun _ => by show c - _ + _ ∈ Ball ↔ _; rw [show (small m st v).fixed = fun i => if i.val < 2 then 1 else 0 from rfl, sub_add_cancel]
theorem small_row (h1 : 1 ≤ m) (h2 : m ≤ 256) (v0 : 1 ≤ v) (v1 : v ≤ 25 / 3) (hs : st → v = 20 / 3) : Levers.Fit (small m st v) smallChoice := by
  have F := smallFits m h1 h2
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := F.orders
  have one {α : Type} {x y : α} (h : x ∈ [y, y]) : x = y := by simpa using h
  have s : √v ^ 2 = v := sq_sqrt (by linarith)
  have p : 0 < √v := sqrt_pos.2 (by linarith)
  refine ⟨⟨one_le_two, le_rfl, h2, show 32 * 4 ∣ 523776 by norm_num, show 16 ∣ 523776 by norm_num⟩, by norm_num [small],
    fun x hx => ?_, ⟨by norm_num [small], fun e he a => ?_⟩, by norm_num [small],
    ⟨p, p, by norm_num [small], le_rfl, le_rfl, ?_⟩, ⟨by norm_num [small, smallChoice], F.smoothing.2.1, F.smoothing.2.2.1, F.smoothing.2.2.2.1, F.smoothing.2.2.2.2.1, small_good⟩,
    ⟨by norm_num [small], o2, o3, o4, o5, o6, stock_clip⟩, ⟨zero_le_one, fun z hz => absurd hz (Nat.not_lt_zero z)⟩,
    fun I a => ⟨fun n n' e => ?_, fun _ p hp => if_neg hp⟩, ⟨show (1 : ℕ+) ≤ 2 by decide, show 2 ≤ 2 ^ 12 by norm_num, show ((2 : ℕ) : ℝ) / (1 : ℕ) ≤ 81 by norm_num, fun _ => show (1 : ℝ) < (1 : ℕ) * (81 - 1) by norm_num, ?_⟩, fun c hc => ?_,
    fun I c hc => small_admissible (by linarith) v1 hc I, fun x s _ => ⟨by simp [Row.excess, small], fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
  · have := small_coarse (m := m) (st := st) (v := v) le_rfl
    simp only [one_mul] at this
    rw [one hx]; exact this
  · rw [one he]
    have n := RimeCapped.Wit.small_fine (m := m) (.inl rfl) a
    change (1 + 1 / 2 ^ 20) * normaliser (RimeCapped.Wit.small m).dB ((RimeCapped.Wit.small m).fineVar 0) a ^ (5 * m) ≤ (1.001 / 4092) ^ (5 * m)
    have n0 := normaliser_nonneg (RimeCapped.Wit.small m).dB ((RimeCapped.Wit.small m).fineVar 0) a
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (show 5 * m ≠ 0 by omega)) (pow_nonneg n0 _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left n (by norm_num)).trans (by norm_num)) _
  · split_ifs with c
    · exact ⟨s.trans (hs c), s.trans (hs c), rfl, rfl, rfl, rfl⟩
    · intro x hx
      rw [one hx]
      change 1 + 2 * 0 * √v ^ 2 ≤ 2 ^ 20 * √v ^ 2 ∧ 1 / √v ^ 2 + 0 < 2 ^ 18
      rw [s]; exact ⟨by linarith, by have := (div_le_one (by linarith)).2 v0; linarith⟩
  · obtain ⟨p, hp⟩ := card_pos.1 ((show 0 < 5 * m by omega).trans_eq (card_places I).symm)
    have := congrFun e p
    simp only [small, if_pos hp] at this
    exact (by decide : ∀ n n' : Fin 2, ((n.val : ℕ) : ZMod 16) = n'.val → n = n') n n' this
  · refine le_trans (by norm_num) ((Share.fitShare (2, 0.0012) (by simp) (small m st v).fixed (fun i => by dsimp only [small]; split_ifs <;> simp)
      (show #{i : Fin 256 | (if i.val < 2 then 1 else 0 : ℤ) ≠ 0} = 2 by decide +kernel)).trans ?_)
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)
    obtain ⟨b, a, -⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨b, (small_fits c).2 ⟨a, b⟩⟩
  · obtain ⟨a, b⟩ := (small_fits c).1 hc
    refine ⟨b, peak_of_sum (le_trans (sum_le_sum fun k _ => ?_) (sum_abs_ball b))⟩
    by_cases e : (small m st v).fixed k = 0
    · simp [e]
    · simp [a k e]
theorem stockFits : StockFits := fun m h1 h2 => by
  have s : √(20 / 3 : ℝ) ^ 2 = 20 / 3 := sq_sqrt (by norm_num)
  have s' : √(25 / 3 : ℝ) ^ 2 = 25 / 3 := sq_sqrt (by norm_num)
  refine ⟨small_row h1 h2 (by norm_num) (by norm_num) fun _ => rfl, fun C => ⟨⟨small_row h1 h2 (by norm_num) le_rfl nofun, nofun, le_rfl,
    show 3 ≤ 2 ^ 16 by norm_num⟩, by norm_num [stock, small], ⟨by norm_num [stock], by norm_num [stock], by norm_num [stock], by norm_num [stock], fun i S hi => ?_⟩,
    (if_pos rfl).mpr ⟨s, s, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h hh x hx => ?_,
    ⟨show (3 - 2 + 1) * Nat.choose (3 - 1) (2 - 1) ≤ 2 ^ 2 by decide, fun z hz => absurd hz (Nat.not_lt_zero z)⟩,
    fun x s _ => ⟨by simp [Row.excess, stock, small], fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩⟩
  · have : restVar i S = 5 / 4 := by
      rw [Rows.restVar_eq hi]
      norm_num [stock, small, RimeCapped.Any.Rows.classes, RimeCapped.Any.Rows.count, sum_range_succ]
    rw [this]
    exact ⟨s'.trans (by rw [show (stock m C).σ1 ^ 2 = 20 / 3 from s]; norm_num), s'.trans (by rw [show (stock m C).σ2 ^ 2 = 20 / 3 from s]; norm_num)⟩
  · rw [show x = (0, (stock m C).Ns h) from (List.mem_pair.1 hx).elim id id]
    exact small_coarse (by exact_mod_cast (mem_Icc.1 hh).1)
end RimeCapped.Levers.Any.Wit
