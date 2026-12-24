import Gyre.Band.Proof.Stops
/-! # An attempt is accepted often

For a challenge whose product with `t₀` has a typical size, uniform values pass all tests with chance above `1/6`. -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (View Short cOf offset offset_range)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- Unmasked values that pass all tests are accepted, if the band is within its cap. -/
theorem accepts_of_clear {d : Vec 6 Fq} {e : Vec 6 ℤ} {v : View} {m : Masks} (ok : Clear d e v)
    (cap : #(bandZ (cover v m)) + #(bandR d e (cover v m)) ≤ 120) :
    ∃ o ∈ opened d e (cover v m) m, Accepts d e (cover v m) o := by
  refine ⟨_, if_pos cap, ?_⟩
  have low (k) : verdict (d k) ((cover v m).1 k) (e k) ((cover v m).2.2 k - 16 *
      (((if k ∈ bandR d e (cover v m) then some (m.2 k) else none).getD 0).val : Fq)).val =
      verdict (d k) (v.1 k) (e k) (v.2.2 k).val := by
    split_ifs with hk
    · simp [cover]
    · rw [Option.getD_none, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]; exact verdict_of_not_mem hk
  unfold Accepts
  simp only [low]
  refine ⟨fun i => ?_, ok.2⟩
  split_ifs with hi
  · simpa [cover] using ok.1 i
  · have h : Inside (((cover v m).2.1 i).val - 8 * 32767) ∧ Inside ((cover v m).2.1 i).val :=
      by_contra fun c => hi (mem_filter.2 ⟨mem_univ _, c⟩)
    simpa using h.2

theorem mean_share (p : Fq → Prop) [DecidablePred p] : 𝔼 x : Fq, (if p x then 1 else 0 : ℝ) = #{x | p x} / q := by
  rw [expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card]
theorem mean_not (p : Fq → Prop) [DecidablePred p] :
    𝔼 x : Fq, (if p x then 0 else 1 : ℝ) = 1 - #{x | p x} / q := by
  rw [← mean_share, ← Fintype.expect_const (ι := Fq) (1 : ℝ), ← expect_sub_distrib]
  exact expect_congr rfl fun x _ => by rw [Fintype.expect_const]; split_ifs <;> norm_num

theorem pass_z : 1 - 3136 / q ≤ 𝔼 x : Fq, (if ¬ Inside x.val then 0 else 1 : ℝ) := by
  rw [mean_not]
  have := share_three (p := fun x : Fq => ¬ Inside x.val) (a := 1568) (b := q - 1568) (c := 0) (w := 0) (n := 3136)
    (by norm_num) (by omega) le_rfl (by omega) fun x hx => by unfold Inside at hx; omega
  push_cast at this
  linarith
theorem pass_r (d : Fq) (w : ZMod 16) (e : ℤ) :
    1 - 6416 / q ≤ 𝔼 x : Fq, (if verdict d w e x.val = none then 0 else 1 : ℝ) := by
  rw [mean_not]
  have o := offset_range d; have hw := ZMod.val_lt w
  have := share_three (p := fun x : Fq => verdict d w e x.val = none) (a := max (offset d + 3136) (3024 - w.val))
    (b := min (offset d + q - 3136) (8377152 - w.val)) (c := 0) (w := 0) (n := 6416) (by omega) (by omega) le_rfl
    (by simp only [q, Nat.cast_ofNat]; omega) fun x hx => by
      by_contra hn
      have : verdict d w e x.val = some (decide (Hints w (lowPart w x.val + e))) :=
        verdict_some.2 ⟨by simp only [lowPart, abs_lt]; omega, decide_eq_true_iff⟩
      rw [hx] at this; cases this
  push_cast at this
  linarith
theorem hint_r (d : Fq) (w : ZMod 16) (e : ℤ) :
    𝔼 x : Fq, (if verdict d w e x.val = some true then 1 else 0 : ℝ) ≤ 16 * ((|e| : ℤ) : ℝ) / q := by
  rw [mean_share]
  have hw := ZMod.val_lt w
  have := share_three (p := fun x : Fq => verdict d w e x.val = some true) (a := 0) (b := q)
    (c := if 0 ≤ e then 16 * (523769 - e) - w.val else 3024 - w.val) (w := 16 * |e|) (n := 16 * |e|) le_rfl le_rfl
    (by positivity) (by omega) fun x hx => by
      obtain ⟨⟨-, -, h⟩, h'⟩ := verdict_some.1 hx
      have h' := h'.1 rfl
      simp only [lowPart, abs_lt, Hints] at h h'
      refine Or.inr (Or.inr ?_)
      rcases abs_cases e with a | a <;> split_ifs at h' ⊢ <;> omega
  rw [Int.cast_mul, Int.cast_ofNat] at this
  exact this

/-- The weight of one coefficient of the low part: 0 if it fails, `4/3` if it takes a hint, and else 1. -/
def weightOf (o : Option Bool) : ℝ := if o = none then 0 else if o = some true then 4 / 3 else 1
theorem low_mark (f : Fin (6 * 256) → Option Bool) :
    (∏ k, if f k = none then 0 else 1 : ℝ) - (∏ k, weightOf (f k)) / (4 / 3) ^ 56 ≤
      if (∀ k, f k ≠ none) ∧ #{k | f k = some true} ≤ 55 then 1 else 0 := by
  have w0 : 0 ≤ (∏ k, weightOf (f k)) / (4 / 3 : ℝ) ^ 56 :=
    div_nonneg (prod_nonneg fun k _ => by unfold weightOf; split_ifs <;> norm_num) (by positivity)
  by_cases h : ∀ k, f k ≠ none
  · rw [prod_eq_one fun k _ => if_neg (h k)]
    split_ifs with c
    · linarith
    · have e : ∏ k, weightOf (f k) = (4 / 3) ^ #{k | f k = some true} := by
        rw [prod_congr rfl fun k _ => show weightOf (f k) = _ from if_neg (h k), prod_ite, prod_const, prod_const_one, mul_one]
      have : 56 ≤ #{k | f k = some true} := not_le.1 fun n => c ⟨h, n⟩
      rw [e, sub_nonpos]
      exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) this)
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [prod_eq_zero (f := fun k => if f k = none then (0 : ℝ) else 1) (mem_univ k) (if_pos (not_not.1 hk)),
      if_neg fun c => h c.1]
    linarith

set_option exponentiation.threshold 2000 in
theorem often_number : (1 / 6 : ℝ) ≤ (1 - 6416 / q) ^ 1536 * (1 - Real.exp 14 / (4 / 3) ^ 56) * (1 - 3136 / q) ^ 1280 := by
  have e : Real.exp 14 / (4 / 3) ^ 56 ≤ 1213 / 10000 := by
    rw [show (14 : ℝ) = (14 : ℕ) * 1 by norm_num, Real.exp_nat_mul, div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 14).trans (by norm_num)
  have : 1909 * (8380417 ^ 1536 * 8380417 ^ 1280) ≤ 8374001 ^ 1536 * 8377281 ^ 1280 * 10000 := by decide +kernel
  have p : (1909 / 10000 : ℝ) ≤ (1 - 6416 / q) ^ 1536 * (1 - 3136 / q) ^ 1280 := by
    rw [show (1 - 6416 / q : ℝ) = 8374001 / 8380417 by norm_num [q], show (1 - 3136 / q : ℝ) = 8377281 / 8380417 by norm_num [q],
      div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast this
  rw [mul_right_comm]
  generalize (1 - 6416 / q : ℝ) ^ 1536 * (1 - 3136 / q) ^ 1280 = x at *
  generalize Real.exp 14 / (4 / 3) ^ 56 = y at *
  nlinarith

theorem tilt_arith {p r y n : ℝ} (l : 999 / 1000 ≤ p) (h : r ≤ 16 * n / q) (a : 0 ≤ n)
    (x : n * (14 / (1536 * 14000)) + 1 ≤ y) : p + 1 / 3 * r ≤ p * y := by
  rw [show (q : ℝ) = 8380417 by norm_num [q]] at h
  nlinarith

/-- The low part passes, with at most 55 hints. -/
theorem low_often (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)) {e : Vec 6 ℤ} (he : ∑ k, |e k| ≤ 1536 * 14000) :
    (1 - 6416 / q) ^ 1536 * (1 - Real.exp 14 / (4 / 3) ^ 56) ≤ 𝔼 z : Vec 6 Fq,
      (if (∀ k, verdict (d k) (w k) (e k) (z k).val ≠ none) ∧ #{k | verdict (d k) (w k) (e k) (z k).val = some true} ≤ 55
        then 1 else 0 : ℝ) := by
  refine le_trans ?_ (expect_le_expect fun z _ => low_mark fun k => verdict (d k) (w k) (e k) (z k).val)
  rw [expect_sub_distrib, ← expect_div, expect_pi fun k (x : Fq) => if verdict (d k) (w k) (e k) x.val = none then (0 : ℝ) else 1,
    expect_pi fun k (x : Fq) => weightOf (verdict (d k) (w k) (e k) x.val)]
  have lo (k) := pass_r (d k) (w k) (e k)
  have q0 : (999 / 1000 : ℝ) ≤ 1 - 6416 / q := by norm_num [q]
  have one (k) : 𝔼 x : Fq, weightOf (verdict (d k) (w k) (e k) x.val) ≤
      (𝔼 x : Fq, (if verdict (d k) (w k) (e k) x.val = none then 0 else 1 : ℝ)) * Real.exp (((|e k| : ℤ) : ℝ) * (14 / (1536 * 14000))) := by
    have s : 𝔼 x : Fq, weightOf (verdict (d k) (w k) (e k) x.val) =
        (𝔼 x : Fq, (if verdict (d k) (w k) (e k) x.val = none then 0 else 1 : ℝ)) +
          1 / 3 * 𝔼 x : Fq, (if verdict (d k) (w k) (e k) x.val = some true then 1 else 0 : ℝ) := by
      rw [mul_expect, ← expect_add_distrib]
      refine expect_congr rfl fun x _ => ?_
      rcases verdict (d k) (w k) (e k) x.val with _ | _ | _ <;> simp [weightOf] <;> norm_num
    have h := hint_r (d k) (w k) (e k)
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
  have low := prod_le_prod₀ (s := (univ : Finset (Fin (6 * 256)))) (fun _ _ => le_trans (by norm_num) q0) fun k _ => lo k
  rw [prod_const, card_univ, Fintype.card_fin] at low
  have p0 : (0 : ℝ) ≤ (1 - 6416 / q) ^ (6 * 256) := pow_nonneg (le_trans (by norm_num) q0) _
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

/-- The challenge of these high bits is typical: `c t₀` has a mean size of at most 14,000, which is about 41 hints. -/
def Typical (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) (w : Vec 6 (ZMod 16)) : Prop :=
  ∑ k, |scale (cOf H mu w) (low t) k| ≤ 1536 * 14000

theorem clear_often (d : Vec 6 Fq) (e : Vec 6 (ZMod 16) → Vec 6 ℤ) (T : Vec 6 (ZMod 16) → Prop)
    (hT : ∀ w, T w → ∑ k, |e w k| ≤ 1536 * 14000) :
    (𝔼 w, if T w then 1 else 0 : ℝ) / 6 ≤ 𝔼 v : View, (if Clear d (e v.1) v then 1 else 0 : ℝ) := by
  let F (w : Vec 6 (ZMod 16)) (z : Vec 6 Fq) : ℝ := if (∀ k, verdict (d k) (w k) (e w k) (z k).val ≠ none) ∧
    #{k | verdict (d k) (w k) (e w k) (z k).val = some true} ≤ 55 then 1 else 0
  let G (y : Vec 5 Fq) : ℝ := ∏ i, if ¬ Inside (y i).val then 0 else 1
  have one (v : View) : F v.1 v.2.2 * G v.2.1 = if Clear d (e v.1) v then 1 else 0 := by
    by_cases h : ∀ i, Inside (v.2.1 i).val
    · rw [show G v.2.1 = 1 from prod_eq_one fun i _ => if_neg (not_not.2 (h i)), mul_one]
      exact if_congr ⟨fun c => ⟨h, c⟩, fun c => c.2⟩ rfl rfl
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [show G v.2.1 = 0 from prod_eq_zero (mem_univ i) (if_pos hi), mul_zero, if_neg fun c => h c.1]
  have g : (1 - 3136 / q : ℝ) ^ (5 * 256) ≤ 𝔼 y, G y := by
    rw [expect_pi fun _ (x : Fq) => if ¬ Inside x.val then (0 : ℝ) else 1, prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (by norm_num [q]) pass_z _
  have g0 : (0 : ℝ) ≤ (1 - 3136 / q) ^ (5 * 256) := pow_nonneg (by norm_num [q]) _
  have f0 (w) : 0 ≤ 𝔼 z, F w z := expect_nonneg fun z _ => by simp only [F]; split_ifs <;> norm_num
  rw [← expect_congr rfl fun v _ => one v, expect_three F G, expect_div]
  refine expect_le_expect fun w _ => ?_
  split_ifs with h
  · exact often_number.trans (mul_le_mul (low_often d w (hT w h)) g g0 (f0 w))
  · rw [zero_div]; exact mul_nonneg (f0 w) (g0.trans g)

theorem moved {α : Type} [Fintype α] (σ : α ≃ α) {f g h : α → ℝ} {a b : ℝ} (hf : a ≤ 𝔼 v, f v) (hg : 𝔼 v, g v ≤ b)
    (le : ∀ v, f v - g (σ v) ≤ h (σ v)) : a - b ≤ 𝔼 v, h v := by
  rw [← Fintype.expect_equiv σ _ g fun _ => rfl] at hg
  rw [← Fintype.expect_equiv σ _ h fun _ => rfl]
  refine (sub_le_sub hf hg).trans ?_
  rw [← expect_sub_distrib]
  exact expect_le_expect fun v _ => le v
theorem le_each {α : Type} {i : Fintype α} [Nonempty α] {f : α → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ (@univ α i).expect f :=
  le_expect univ_nonempty fun x _ => h x

attribute [local irreducible] bandZ bandR cOf in
/-- An attempt is accepted with at least a sixth of the share of typical challenges, less the chance of a stop and the
irregularity. -/
theorem often (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (hs : Short s) :
    (𝔼 w, if Typical H (image A s) mu w then 1 else 0 : ℝ) / 6 - 1 / 160 - irregular A ≤
      Env.closed.Pr ((fun r => Accepted H (image A s) d mu (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu) := by
  let e (w : Vec 6 (ZMod 16)) : Vec 6 ℤ := scale (cOf H mu w) (low (image A s))
  have flat' : (𝔼 w, if Typical H (image A s) mu w then 1 else 0 : ℝ) / 6 - 1 / 160 ≤
      ((law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu)).toOuterMeasure
        {b | Accepted H (image A s) d mu b}).toReal := by
    rw [flat_event, expect_comm]
    refine le_each fun m => moved (coverE m) (clear_often d e (Typical H (image A s) mu) fun _ h => h) (band_tail d e) fun v => ?_
    rw [show coverE m v = cover v m from rfl]
    split_ifs with c1 c2 c2
    · rw [ind_pos, ENNReal.toReal_one, sub_zero]
      exact accepts_of_clear c1 c2
    · rw [sub_self]; exact ENNReal.toReal_nonneg
    · rw [sub_self]; exact ENNReal.toReal_nonneg
    · exact le_trans (by norm_num) ENNReal.toReal_nonneg
  have gap := event_le_add_statDist (law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu))
    (law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu)) {b | Accepted H (image A s) d mu b}
  rw [statDist_comm] at gap
  rw [pr_event _ (fun r : Shown × Option Sig => (r.1.1, r.1.2.1)) (Accepted H (image A s) d mu)]
  exact sub_le_iff_le_add.2 (flat'.trans (gap.trans (add_le_add le_rfl (statDist_le_irregular H A s d mu hs))))
end Gyre.Band
