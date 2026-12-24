import DealtWrap.Witness.Base
import DealtWrap.Proof.LawView
import DealtWrap.Proof.Step
import Gyre.Band.Proof.Often
/-! # How often a view passes -/
noncomputable section
namespace DealtWrap.Witness
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal
open Gyre.Band (mean_share mean_not share_three weightOf low_mark tilt_arith expect_pi expect_three toReal_mean_unif)
open Gyre.Online (widening widens law_matrix law_sample_mean muOf law_bind')

/-- A mark on `p = ψ'` that reads neither `w₁` nor the low bits of `V`: `none` if test (b) may fail, and else whether (c) may count it. -/
def mark (e : ℤ) (p : Fq) : Option Bool := if 3167 ≤ p.val ∧ p.val < 8376977 then
  some (decide (16 * (523759 - e) - 15 ≤ p.val ∨ p.val < 16 * (1 - e) + 15)) else none
theorem mark_some {e : ℤ} {p : Fq} (h : mark e p ≠ none) : 3167 ≤ p.val ∧ p.val < 8376977 := by
  unfold mark at h; split_ifs at h with c; exacts [c, absurd rfl h]
theorem pass_p (e : ℤ) : 1 - 6607 / q ≤ 𝔼 x : Fq, (if mark e x = none then 0 else 1 : ℝ) := by
  rw [mean_not]
  have := share_three (p := fun x : Fq => mark e x = none) (a := 3167) (b := 8376977) (c := 0) (w := 0) (n := 6607)
    (by norm_num) (by norm_num [q]) le_rfl (by norm_num [q]) fun x hx => by
      unfold mark at hx; split_ifs at hx with c; omega
  push_cast at this
  linarith
theorem hint_p (e : ℤ) : 𝔼 x : Fq, (if mark e x = some true then 1 else 0 : ℝ) ≤ 16 * ((|e| : ℤ) : ℝ) / q := by
  rw [mean_share]
  have := share_three (p := fun x : Fq => mark e x = some true) (a := 0) (b := q)
    (c := if 0 ≤ e then 16 * (523759 - e) - 15 else 3167) (w := 16 * |e|) (n := 16 * |e|) le_rfl le_rfl
    (by positivity) (by omega) fun x hx => by
      unfold mark at hx
      split_ifs at hx with c
      have h' := of_decide_eq_true (Option.some.inj hx)
      refine Or.inr (Or.inr ?_)
      rcases abs_cases e with a | a <;> split_ifs <;> omega
  rw [Int.cast_mul, Int.cast_ofNat] at this
  exact this
theorem low_all (e : Vec 6 ℤ) : (1 - 6607 / q : ℝ) ^ (6 * 256) ≤ ∏ j, 𝔼 x : Fq, (if mark (e j) x = none then 0 else 1 : ℝ) := by
  have low := prod_le_prod₀ (s := (univ : Finset (Fin (6 * 256)))) (fun _ _ => show (0 : ℝ) ≤ 1 - 6607 / q by norm_num [q])
    fun j _ => pass_p (e j)
  rwa [prod_const, card_univ, Fintype.card_fin] at low
/-- All marks stand, and at most 55 are set. -/
def Clear (e : Vec 6 ℤ) (z : Vec 6 Fq) : Prop := (∀ k, mark (e k) (z k) ≠ none) ∧ #{k | mark (e k) (z k) = some true} ≤ 55
/-- The low part passes, with at most 55 places counted. -/
theorem low_often {e : Vec 6 ℤ} (he : ∑ k, |e k| ≤ 1536 * 14000) :
    (1 - 6607 / q) ^ 1536 * (1 - Real.exp 14 / (4 / 3) ^ 56) ≤ 𝔼 z : Vec 6 Fq, (if Clear e z then 1 else 0 : ℝ) := by
  refine le_trans ?_ (expect_le_expect fun z _ => (low_mark fun k => mark (e k) (z k)).trans_eq (if_congr Iff.rfl rfl rfl))
  rw [expect_sub_distrib, ← expect_div, expect_pi fun k (x : Fq) => if mark (e k) x = none then (0 : ℝ) else 1,
    expect_pi fun k (x : Fq) => weightOf (mark (e k) x)]
  have lo (k) := pass_p (e k)
  have q0 : (999 / 1000 : ℝ) ≤ 1 - 6607 / q := by norm_num [q]
  have one (k) : 𝔼 x : Fq, weightOf (mark (e k) x) ≤
      (𝔼 x : Fq, (if mark (e k) x = none then 0 else 1 : ℝ)) * Real.exp (((|e k| : ℤ) : ℝ) * (14 / (1536 * 14000))) := by
    have s : 𝔼 x : Fq, weightOf (mark (e k) x) = (𝔼 x : Fq, (if mark (e k) x = none then 0 else 1 : ℝ)) +
          1 / 3 * 𝔼 x : Fq, (if mark (e k) x = some true then 1 else 0 : ℝ) := by
      rw [mul_expect, ← expect_add_distrib]
      refine expect_congr rfl fun x _ => ?_
      rcases mark (e k) x with _ | _ | _ <;> simp [weightOf]
      norm_num
    have h := hint_p (e k)
    have x := Real.add_one_le_exp (((|e k| : ℤ) : ℝ) * (14 / (1536 * 14000)))
    have a : (0 : ℝ) ≤ ((|e k| : ℤ) : ℝ) := Int.cast_nonneg (abs_nonneg _)
    have l := q0.trans (lo k)
    rw [s]
    exact tilt_arith l h a x
  have up := prod_le_prod₀ (s := univ) (fun k _ => expect_nonneg fun x _ => by unfold weightOf; split_ifs <;> norm_num)
    fun k _ => one k
  rw [prod_mul_distrib, ← Real.exp_sum, ← sum_mul] at up
  have ex : Real.exp ((∑ k, ((|e k| : ℤ) : ℝ)) * (14 / (1536 * 14000))) ≤ Real.exp 14 := by
    have : (∑ k, ((|e k| : ℤ) : ℝ)) ≤ 1536 * 14000 := by exact_mod_cast he
    exact Real.exp_le_exp.2 (by linarith)
  have low := low_all e
  have p0 : (0 : ℝ) ≤ (1 - 6607 / q) ^ (6 * 256) := pow_nonneg (le_trans (by norm_num) q0) _
  have y1 : Real.exp 14 / (4 / 3) ^ 56 ≤ 1 := by
    rw [show (14 : ℝ) = (14 : ℕ) * 1 by norm_num, Real.exp_nat_mul, div_le_one (by positivity)]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 14).trans (by norm_num)
  have l0 := p0.trans low
  have fin := div_le_div_of_nonneg_right (up.trans (mul_le_mul_of_nonneg_left ex l0))
    (show (0 : ℝ) ≤ (4 / 3) ^ 56 by positivity)
  rw [mul_div_assoc] at fin
  refine (mul_le_mul_of_nonneg_right low (sub_nonneg.2 y1)).trans ?_
  rw [mul_sub, mul_one]
  exact sub_le_sub_left fin _
set_option exponentiation.threshold 2000 in
theorem windows_number : (184 / 1000 : ℝ) ≤ (1 - 6607 / q) ^ 1536 * (1047605 / M) ^ 1280 := by
  have : 184 * (8380417 ^ 1536 * 1047997 ^ 1280) ≤ 8373810 ^ 1536 * 1047605 ^ 1280 * 1000 := by decide +kernel
  rw [show (1 - 6607 / q : ℝ) = 8373810 / 8380417 by norm_num [q], div_pow, div_pow, div_mul_div_comm,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast this
theorem often_number : (16 / 100 : ℝ) ≤ (1 - 6607 / q) ^ 1536 * (1 - Real.exp 14 / (4 / 3) ^ 56) * (1047605 / M) ^ 1280 := by
  have e : Real.exp 14 / (4 / 3) ^ 56 ≤ 1213 / 10000 := by
    rw [show (14 : ℝ) = (14 : ℕ) * 1 by norm_num, Real.exp_nat_mul, div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 14).trans (by norm_num)
  have p := windows_number
  rw [mul_right_comm]
  generalize (1 - 6607 / q : ℝ) ^ 1536 * (1047605 / M) ^ 1280 = x at *
  generalize Real.exp 14 / (4 / 3) ^ 56 = y at *
  nlinarith

/-- The window on the response, as a product. -/
def inside' (y : Vec 5 (ZMod M)) : ℝ := ∏ i, if 196 ≤ (y i).val ∧ (y i).val < M - 196 then 1 else 0
theorem inside_mean : 𝔼 y, inside' y = ((1047605 : ℝ) / M) ^ (5 * 256) := by
  have one : 𝔼 x : ZMod M, (if 196 ≤ x.val ∧ x.val < M - 196 then 1 else 0 : ℝ) = 1047605 / M := by
    rw [expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card,
      card_val_Ico (a := 196) (b := M - 196) (Nat.sub_le _ _) fun _ => Iff.rfl, show M - 196 - 196 = 1047605 by norm_num]
    norm_num
  unfold inside'
  rw [expect_pi fun _ (x : ZMod M) => if 196 ≤ x.val ∧ x.val < M - 196 then (1 : ℝ) else 0, one, prod_const, card_univ,
    Fintype.card_fin]
variable {k : Kind} {A : Mat} {t : Vec 6 Fq} {c : Fin 256 → ℤ} {v : View}
/-- Marks that all stand give test (b), and they cover the places that (c) counts. -/
theorem of_marks {n : ℕ} (ha : inside' v.2.1 ≠ 0)
    (hb : ∀ j, mark (scale c (low t) j) ((shiftOf k A t c v.2.1 + v.2.2) j) ≠ none)
    (hc : #{j | mark (scale c (low t) j) ((shiftOf k A t c v.2.1 + v.2.2) j) = some true} ≤ n) :
    PassesWith { own with hints := n } k A t c v := by
  have key (j) : ∃ r : ℕ, r < 16 ∧ ((lowAt A t c v.2.1 (stored k A t c v) j).val : ℤ) =
      ((shiftOf k A t c v.2.1 + v.2.2) j).val - r := by
    have e : lowAt A t c v.2.1 (stored k A t c v) j = (shiftOf k A t c v.2.1 + v.2.2) j - ((stored k A t c v j).val % 16 : ℕ) := by
      rw [eq_sub_iff_add_eq, lowAt_add]
      cases k
      · rfl
      · simp only [shiftOf, stored, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
    have hr : (stored k A t c v j).val % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have := mark_some (hb j)
    exact ⟨_, hr, val_of_int (by rw [e, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]) (by omega) (by omega)⟩
  refine passesWith_iff.2 ⟨fun i => by_contra fun no => ha (prod_eq_zero (mem_univ i) (if_neg no)), fun j => ?_,
    le_trans (card_le_card fun j hj => ?_) hc⟩
  · obtain ⟨r, hr, e⟩ := key j
    have := mark_some (hb j); have hw : (v.1 j).val < 16 := ZMod.val_lt _
    simp only [own, vAt]; omega
  · obtain ⟨r, hr, e⟩ := key j
    have h := mark_some (hb j); have hw : (v.1 j).val < 16 := ZMod.val_lt _
    have := (mem_filter.1 hj).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [mark, if_pos h, decide_eq_true]
    simp only [own, vAt] at this; omega
attribute [local irreducible] shiftOf PassesWith Passes inside' mark
/-- A bound from below on the chance of an event that the marks and the window imply. -/
theorem lower (rule : Vec 6 (ZMod 16) → Fin 256 → ℤ) (F : Vec 6 (ZMod 16) → Vec 6 Fq → Prop) (E : View → Prop)
    (h : ∀ v : View, inside' v.2.1 ≠ 0 → F v.1 (shiftOf k A t (rule v.1) v.2.1 + v.2.2) → E v) :
    (𝔼 w, (𝔼 z, (if F w z then 1 else 0 : ℝ)) * (1047605 / M) ^ (5 * 256)) ≤ ((unif View).toOuterMeasure {v | E v}).toReal := by
  let σ : View ≃ View := ⟨fun v => (v.1, v.2.1, shiftOf k A t (rule v.1) v.2.1 + v.2.2),
    fun v => (v.1, v.2.1, v.2.2 - shiftOf k A t (rule v.1) v.2.1), fun v => by simp, fun v => by simp⟩
  rw [← mean_ind, toReal_mean_unif (f := fun v => (ind (E v)).toReal) (fun _ => ind_le_one _) fun _ => rfl, ← inside_mean,
    ← expect_three (fun w z => if F w z then (1 : ℝ) else 0) inside',
    ← Fintype.expect_equiv σ _ (fun v => (if F v.1 v.2.2 then (1 : ℝ) else 0) * inside' v.2.1) fun _ => rfl]
  refine expect_le_expect fun v _ => ?_
  change (if F v.1 (shiftOf k A t (rule v.1) v.2.1 + v.2.2) then (1 : ℝ) else 0) * inside' v.2.1 ≤ _
  by_cases e : inside' v.2.1 = 0
  · rw [e, mul_zero]; exact ENNReal.toReal_nonneg
  · split_ifs with f
    · rw [ind_pos (h v e f), ENNReal.toReal_one, one_mul]
      unfold inside'
      exact prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num
    · rw [zero_mul]; exact ENNReal.toReal_nonneg

theorem flatRate : FlatRate := by
  intro k A t rule
  have p0 : (0 : ℝ) ≤ (1047605 / M) ^ (5 * 256) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (lower (k := k) (A := A) (t := t) rule (fun w z => ∀ j, mark (scale (rule w) (low t) j) (z j) ≠ none) _
      fun v h1 h2 => of_marks h1 h2 ((card_le_univ _).trans (by simp)))
    refine le_expect univ_nonempty fun w _ => le_trans (by norm_num) (windows_number.trans (mul_le_mul_of_nonneg_right ?_ p0))
    refine (low_all (scale (rule w) (low t))).trans_eq ?_
    rw [← expect_pi fun j (x : Fq) => if mark (scale (rule w) (low t) j) x = none then (0 : ℝ) else 1]
    refine expect_congr rfl fun z _ => ?_
    split_ifs with h
    · exact prod_eq_one fun j _ => if_neg (h j)
    · obtain ⟨j, hj⟩ := not_forall.1 h
      exact prod_eq_zero (mem_univ j) (if_pos (not_not.1 hj))
  · refine le_trans ?_ (lower (k := k) (A := A) (t := t) rule (fun w z => Clear (scale (rule w) (low t)) z) _
      fun v h1 h2 => passes_iff.2 (passesWith_iff.1 (of_marks h1 h2.1 h2.2)))
    dsimp only
    rw [← mean_ind, mean_unif_prod]
    simp only [mean_const]
    rw [toReal_mean_unif (f := fun w => if Typical t (rule w) then 1 else 0) (fun _ => ind_le_one _)
      fun w => by unfold ind; split_ifs <;> simp, mul_expect]
    refine expect_le_expect fun w _ => ?_
    split_ifs with h
    · exact le_trans (by norm_num) (often_number.trans (mul_le_mul_of_nonneg_right (low_often h) p0))
    · rw [mul_zero]; exact mul_nonneg (expect_nonneg fun z _ => by split_ifs <;> norm_num) p0
  · dsimp only
    rw [← mean_ind]
    have := rare k A t rule
    rw [show (19 / 100 : ℝ) = 0.19 by norm_num] at this
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this

theorem typicalMet : TypicalMet := fun c => by
  rw [Typical, Gyre.Online.low_zero, scale_zero]; simp
theorem flat_le (k : Kind) (A : Mat) (t : Vec 6 Fq) (rule : Vec 6 (ZMod 16) → Fin 256 → ℤ) :
    ENNReal.ofReal 0.16 * mean (unif View) (fun v => ind (Typical t (rule v.1))) ≤
      mean (unif View) fun v => ind (Passes k A t (rule v.1) v) := by
  have := (flatRate k A t rule).2.1
  dsimp only at this
  rw [← mean_ind, ← mean_ind] at this
  have f1 : mean (unif View) (fun v => ind (Typical t (rule v.1))) ≠ ⊤ := mean_ind_ne_top _ _
  have f2 : mean (unif View) (fun v => ind (Passes k A t (rule v.1) v)) ≠ ⊤ := mean_ind_ne_top _ _
  generalize mean (unif View) (fun v => ind (Typical t (rule v.1))) = x at *
  generalize mean (unif View) (fun v => ind (Passes k A t (rule v.1) v)) = y at *
  refine (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f1) f2).1 ?_
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
attribute [local irreducible] Typical
theorem often : Often := by
  intro H expandA k msg
  dsimp only
  let mu (rho : Rho) (s : Pair) := muOf H (.of (rho, expandA rho) (image (expandA rho) s)) msg
  let P (rho : Rho) (s : Pair) (b : Vec 6 Fq) : ℝ≥0∞ := mean (draw (expandA rho) b) fun d =>
    ind (Passes k (expandA rho) (image (expandA rho) s) (cOf H (mu rho s) d.w1) (d.view k s (cOf H (mu rho s) d.w1)))
  have test (rho b) : mean (law (passTest (.plain H expandA) k msg (rho, expandA rho) b)) ind =
      mean Stock.key fun s => mean widening fun e => P rho s (b + image (expandA rho) e) := by
    refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => (law_sample_mean _ _ _).trans
      (congrArg _ (funext fun e => ?_))))
    refine (congrArg (mean · ind) (law_bind' (view (fixedHash H) _ s _ k (mu rho s)) _)).trans ?_
    rw [mean_bind, mean_view]
    exact congrArg _ (funext fun d => (congrArg (mean · ind) (law_pure _)).trans (mean_pure _ _))
  have true' : (World.plain H expandA).Pr (do
      let a ← (World.plain H expandA).matrix; passTest (.plain H expandA) k msg a (image a.2 (← sample Stock.key))) =
      (World.plain H expandA).Pr (do
        let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
        pure ((← sign (World.plain H expandA).hash a.2 s k
          (← digest (World.plain H expandA).hash (.of a (image a.2 s)) msg)).2 ≠ none)) := by
    refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans (Eq.trans ?_ (mean_ind_true _)))
    refine (law_matrix H expandA _ _).trans (Eq.trans (congrArg _ (funext fun rho => ?_)) (law_matrix H expandA _ _).symm)
    refine (law_sample_mean _ _ _).trans (Eq.trans ?_ (law_sample_mean _ _ _).symm)
    refine (congrArg _ (funext fun s' => test rho _)).trans ((mean_comm _ _ _).trans (congrArg _ (funext fun s => ?_)))
    have := congrArg (mean · (P rho s)) (widens (expandA rho))
    simp only [mean_bind, mean_map] at this
    refine this.trans (Eq.symm ?_)
    refine (congrArg (mean · ind) (law_bind' (sign (fixedHash H) _ s k (mu rho s)) _)).trans ?_
    rw [mean_bind, mean_sign]
    refine congrArg _ (funext fun m => ?_)
    rw [mean_view]
    refine congrArg _ (funext fun d => ?_)
    dsimp only
    split_ifs with h
    · rw [ind_pos h]; exact ((congrArg (mean · ind) (law_pure _)).trans (mean_pure _ _)).trans (ind_pos (Option.some_ne_none _))
    · rw [ind_neg h]; exact ((congrArg (mean · ind) (law_pure _)).trans (mean_pure _ _)).trans (ind_neg (not_not.2 rfl))
  have flat' : (World.plain H expandA).Pr (do
      let a ← (World.plain H expandA).matrix; passTest (.plain H expandA) k msg a (← sample (unif _))) =
      (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif View) fun v =>
        ind (Passes k (expandA rho) (image (expandA rho) s) (cOf H (mu rho s) v.1) v)).toReal := by
    refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans ?_)
    refine (law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => (law_sample_mean _ _ _).trans ?_))
    refine (congrArg _ (funext fun b => test rho b)).trans ((mean_comm _ _ _).trans (congrArg _ (funext fun s => ?_)))
    refine (mean_comm _ _ _).trans ((congrArg _ (funext fun e => ?_)).trans (mean_const _ _))
    exact (mean_unif_equiv (Equiv.addRight (image (expandA rho) e)) (P rho s)).trans
      (flat_mean _ s k uniformView (fun v c => ind (Passes k (expandA rho) (image (expandA rho) s) c v)) (cOf H (mu rho s)))
  have share : (World.plain H expandA).Pr (do
      let a ← (World.plain H expandA).matrix; let s ← sample Stock.key; let w ← sample (unif (Vec 6 (ZMod 16)))
      pure (Typical (image a.2 s) (← challengeOf (World.plain H expandA).hash
        (← digest (World.plain H expandA).hash (.of a (image a.2 s)) msg) w).2)) =
      (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif View) fun v =>
        ind (Typical (image (expandA rho) s) (cOf H (mu rho s) v.1))).toReal := by
    refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans ?_)
    refine (law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => (law_sample_mean _ _ _).trans
      (congrArg _ (funext fun s => (law_sample_mean _ _ _).trans ?_))))
    rw [mean_unif_prod]
    simp only [mean_const]
    refine congrArg _ (funext fun w => ?_)
    change mean (law (challengeOf (fixedHash H) (mu rho s) w >>= fun x => pure (Typical (image (expandA rho) s) x.2))) ind = _
    rw [challengeOf_fixed, pure_bind, law_pure, mean_pure]
  have le : ENNReal.ofReal 0.16 * (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif View) fun v =>
        ind (Typical (image (expandA rho) s) (cOf H (mu rho s) v.1))) ≤
      mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif View) fun v =>
        ind (Passes k (expandA rho) (image (expandA rho) s) (cOf H (mu rho s) v.1) v) := by
    simp only [← mean_mul (unif Rho), ← mean_mul Stock.key]
    refine mean_mono _ fun rho _ => mean_mono _ fun s _ => ?_
    exact flat_le k _ _ (cOf H (mu rho s))
  have le' := ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at le'
  have split : (World.plain H expandA).mlwe65 (passTest (.plain H expandA) k msg) = _ := congrArg₂ (· - ·) true' flat'
  rw [split, share]
  linarith
end DealtWrap.Witness
