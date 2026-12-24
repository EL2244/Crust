import ExactSeeds.Statement.Further
import ExactSeeds.Proof.ValuesExact
import LowerBounds.Exact.Proof.Step
import Common.Tools.StatDist
/-! # A stock pass signs often if challenges are calm

A simulated view draws its low part uniformly. For each value of the high bits the places are independent, and a weight of
`4/3` on each hint bounds the chance of more than 55 hints. -/
noncomputable section
namespace ExactSeeds.Proof.Often
open Classical Further
open Common.Regularity hiding size_le_iff size_lt_iff
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law fixedHash cAt out flatMarks Passes View)
open scoped BigOperators

/-- The mark of a value in the cell `α`, under the coefficient `e` of `c t₀`: none if it lies outside the cell or fails. -/
def mark (α : ZMod 16) (e : ℤ) (x : Fq) : Option Bool := if hi x = α then lowMark 0 e x else none

theorem mark_ne_none {α : ZMod 16} {e : ℤ} {x : Fq} : mark α e x ≠ none ↔ |lo x| < 261888 - 196 ∧ hi x = α := by
  simp only [mark, lowMark, sub_zero]
  split_ifs with a b
  · exact ⟨fun _ => ⟨b, a⟩, fun _ => Option.some_ne_none _⟩
  · exact ⟨fun h => absurd rfl h, fun h => absurd h.1 b⟩
  · exact ⟨fun h => absurd rfl h, fun h => absurd h.2 a⟩
theorem mean_passes (α : ZMod 16) (e : ℤ) : 𝔼 x, (if mark α e x = none then 0 else 1 : ℝ) = 523383 / 8380417 := by
  have h := LowerBounds.Exact.count_cell α
  rw [filter_filter] at h
  rw [expect_congr rfl fun x _ => show (if mark α e x = none then 0 else 1 : ℝ) =
      if |lo x| < 261888 - 196 ∧ hi x = α then 1 else 0 from by rw [← ite_not]; exact if_congr mark_ne_none rfl rfl,
    LowerBounds.Exact.expect_ite, h, card_univ, ZMod.card]
  norm_num [q]
/-- At most `|e|` values of a cell pass and take a hint. -/
theorem mean_hints (α : ZMod 16) {e : ℤ} (he : |e| ≤ 200704) :
    𝔼 x, (if mark α e x = some true then 1 else 0 : ℝ) ≤ ((|e| : ℤ) : ℝ) / 8380417 := by
  let S : Finset ℤ := if 0 ≤ e then Ico 0 e else Ico (523776 + e) 523776
  have he' := abs_le.1 he
  have valid (k) (hk : k ∈ S) : Valid α k := by
    simp only [S] at hk
    split_ifs at hk <;> rw [mem_Ico] at hk <;> exact .inl (by omega)
  have size : (#S : ℤ) = |e| := by
    simp only [S]
    split_ifs with h
    · rw [Int.card_Ico, abs_of_nonneg h]; omega
    · rw [Int.card_Ico, abs_of_neg (not_le.1 h)]; omega
  have sub : #{x : Fq | mark α e x = some true} ≤ #S := by
    rw [← card_kappa α S valid]
    refine card_le_card fun x hx => ?_
    have hx := (mem_filter.1 hx).2
    obtain ⟨l, a⟩ := mark_ne_none.1 (hx ▸ Option.some_ne_none true)
    have l' := abs_lt.1 l
    obtain ⟨t, k⟩ := top_kappa_of_low (w := x) (by change _ < lo x; omega)
    simp only [mark, lowMark, sub_zero, if_pos a, if_pos l, hint, add_neg_cancel_right, Option.some.injEq,
      decide_eq_true_eq] at hx
    have r := (hintRule x e l he).2 hx
    refine mem_filter.2 ⟨mem_univ _, t.trans a, ?_⟩
    rw [← k] at r
    change _ = _ - lo x at k
    simp only [S, Hints, G] at r ⊢
    split_ifs at r ⊢ <;> rw [mem_Ico] <;> omega
  rw [LowerBounds.Exact.expect_ite, card_univ, ZMod.card, ← size, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sub) (by norm_num)

/-- The weight of one place: 0 if it fails, `4/3` if it takes a hint, and else 1. -/
def weightOf (o : Option Bool) : ℝ := if o = none then 0 else if o = some true then 4 / 3 else 1
theorem weightOf_nonneg (o : Option Bool) : 0 ≤ weightOf o := by unfold weightOf; split_ifs <;> norm_num
/-- All places pass, and at most 55 take a hint. -/
def Few (f : Vec 6 (Option Bool)) : Prop := (∀ k, f k ≠ none) ∧ #{k | f k = some true} ≤ 55
theorem few_ge (f : Vec 6 (Option Bool)) :
    (∏ k, if f k = none then 0 else 1 : ℝ) - (∏ k, weightOf (f k)) / (4 / 3) ^ 56 ≤ if Few f then 1 else 0 := by
  have w0 : 0 ≤ (∏ k, weightOf (f k)) / (4 / 3 : ℝ) ^ 56 :=
    div_nonneg (prod_nonneg fun k _ => weightOf_nonneg _) (by positivity)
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
theorem mean_weight (α : ZMod 16) {e : ℤ} (he : |e| ≤ 200704) :
    𝔼 x, weightOf (mark α e x) ≤ 523383 / 8380417 * Real.exp (((|e| : ℤ) : ℝ) / 1536 / 1022) := by
  have s : 𝔼 x, weightOf (mark α e x) = (𝔼 x, (if mark α e x = none then 0 else 1 : ℝ)) +
      1 / 3 * 𝔼 x, (if mark α e x = some true then 1 else 0 : ℝ) := by
    rw [mul_expect, ← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    rcases mark α e x with _ | _ | _ <;> simp [weightOf]
    norm_num
  have h := mean_hints α he
  have x := Real.add_one_le_exp (((|e| : ℤ) : ℝ) / 1536 / 1022)
  have a : (0 : ℝ) ≤ ((|e| : ℤ) : ℝ) := Int.cast_nonneg (abs_nonneg _)
  rw [s, mean_passes]
  linarith

theorem expect_places {α : Type} [Fintype α] {n : ℕ} (f : Fin n → α → ℝ) :
    𝔼 z : Fin n → α, ∏ i, f i (z i) = ∏ i, 𝔼 a, f i a := by
  simp only [expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem exp_le_pow : Real.exp 16.1 ≤ (4 / 3) ^ 56 := by
  have a : Real.exp 0.1 ≤ 1.106 := by
    refine (Real.exp_bound' (x := 0.1) (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  rw [show (16.1 : ℝ) = (16 : ℕ) * 1 + 0.1 by norm_num, Real.exp_add, Real.exp_nat_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 16) a (Real.exp_pos _).le
    (by positivity)).trans (by norm_num)
/-- The bound on the chance of at most 55 hints, from the shifts `e`. -/
def spare (e : Vec 6 ℤ) : ℝ := max 0 (1 - Real.exp (((∑ k, |e k| : ℤ) : ℝ) / 1536 / 1022 - 16.1))
/-- In the cells `a`, all places pass with at most 55 hints. -/
theorem mean_few (a : Tops) {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 200704) : (523383 / 8380417) ^ (6 * 256) * spare e ≤
    𝔼 u : Vec 6 Fq, (if Few fun k => mark (a k) (e k) (u k) then 1 else 0 : ℝ) := by
  have p0 : (0 : ℝ) ≤ (523383 / 8380417) ^ (6 * 256) := by positivity
  rw [spare, mul_max_of_nonneg _ _ p0, mul_zero]
  refine max_le (expect_nonneg fun _ _ => by split_ifs <;> norm_num) ?_
  refine le_trans ?_ (expect_le_expect fun u _ => few_ge fun k => mark (a k) (e k) (u k))
  rw [expect_sub_distrib, ← expect_div, expect_places fun k x => if mark (a k) (e k) x = none then (0 : ℝ) else 1,
    expect_places fun k x => weightOf (mark (a k) (e k) x)]
  have up := prod_le_prod₀ (s := univ) (fun k _ => expect_nonneg fun x _ => weightOf_nonneg _) fun k _ => mean_weight (a k) (he k)
  rw [prod_mul_distrib, ← Real.exp_sum, ← sum_div, ← sum_div, ← Int.cast_sum, prod_const, card_univ, Fintype.card_fin] at up
  simp only [mean_passes]
  rw [prod_const, card_univ, Fintype.card_fin, mul_sub, mul_one, Real.exp_sub, ← mul_div_assoc]
  exact sub_le_sub_left (div_le_div₀ (mul_nonneg p0 (Real.exp_pos _).le) up (Real.exp_pos _) exp_le_pow) _

/-- The low part passes with at most 55 hints, under shifts that read the high bits. -/
theorem mean_low {e : Tops → Vec 6 ℤ} (he : ∀ a k, |e a k| ≤ 200704) :
    (8374128 / 8380417) ^ (6 * 256) * 𝔼 a, spare (e a) ≤
      𝔼 u : Vec 6 Fq, (if Few fun k => lowMark 0 (e (highBits u) k) (u k) then 1 else 0 : ℝ) := by
  have one (u : Vec 6 Fq) : ∑ a : Tops, (if Few fun k => mark (a k) (e a k) (u k) then 1 else 0 : ℝ) =
      if Few fun k => lowMark 0 (e (highBits u) k) (u k) then 1 else 0 := by
    rw [sum_eq_single (highBits u) (fun a _ n => if_neg fun c => n (funext fun k => (mark_ne_none.1 (c.1 k)).2.symm))
      fun n => absurd (mem_univ _) n]
    simp only [mark, highBits_apply, if_true]
  have card : (Fintype.card Tops : ℝ) = 16 ^ (6 * 256) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← expect_congr rfl fun u _ => one u, expect_sum_comm, expect_eq_sum_div_card, card_univ, card,
    show (8374128 / 8380417 : ℝ) = 523383 / 8380417 * 16 by norm_num, mul_pow, mul_assoc,
    mul_div_cancel₀ _ (by positivity), mul_sum]
  exact sum_le_sum fun a _ => mean_few a (he a)

set_option exponentiation.threshold 2000 in
theorem both_pass : (0.1953 : ℝ) ≤ (1048183 / 1048576) ^ (5 * 256) * (8374128 / 8380417) ^ (6 * 256) := by norm_num

variable (H : Bytes → Out) (mu : Bytes)
/-- A simulated view passes often. -/
theorem simulate_often (t : Vec 6 Fq) : 0.1953 * 𝔼 a, spare (scale (cAt H mu a) (low t)) ≤
    ((law (LowerBounds.Exact.simulate (fixedHash H) t mu)).toOuterMeasure {v | Passes v.2.2}).toReal := by
  let gz : Fq → ℝ := fun x => if zMark 0 x = true then 1 else 0
  let gu : Vec 6 Fq → ℝ := fun u => if Few fun k => lowMark 0 (scale (cAt H mu (highBits u)) (low t) k : ℤ) (u k) then 1 else 0
  have point (y u) : (∏ i, gz (y i)) * gu u ≤
      if out H mu (flatMarks H t mu y u) ∈ {v : View | Passes v.2.2} then (1 : ℝ) else 0 := by
    simp only [gz, gu, prod_boole, mem_univ, forall_true_left]
    by_cases c : (∀ i, zMark 0 (y i) = true) ∧ Few fun k => lowMark 0 (scale (cAt H mu (highBits u)) (low t) k : ℤ) (u k)
    · have m (k) : (out H mu (flatMarks H t mu y u)).2.2.2 k =
          lowMark 0 (scale (cAt H mu (highBits u)) (low t) k : ℤ) (u k) := by rw [← scale_modq_apply]; rfl
      rw [if_pos c.1, if_pos c.2, one_mul, if_pos]
      refine ⟨c.1, fun k => m k ▸ c.2.1 k, le_trans (le_of_eq ?_) c.2.2⟩
      simp only [weight, LowerBounds.Exact.hintsOf, m, decide_eq_true_eq]
    · refine le_trans (le_of_eq ?_) (by split_ifs <;> norm_num : (0 : ℝ) ≤ _)
      split_ifs with a b
      · exact absurd ⟨a, b⟩ c
      all_goals simp
  have s0 : 0 ≤ 𝔼 a, spare (scale (cAt H mu a) (low t)) := expect_nonneg fun _ _ => le_max_left _ _
  rw [LowerBounds.Exact.law_simulate, LowerBounds.Exact.measure_box_bind fun y u => out H mu (flatMarks H t mu y u)]
  refine le_trans ?_ (expect_le_expect fun y _ => expect_le_expect fun u _ => point y u)
  simp only [← mul_expect, ← expect_mul, LowerBounds.Exact.expect_prod_piFinset]
  rw [show (𝔼 x ∈ span (-524287) 1048576, gz x) = 1048183 / 1048576 by
    simp only [gz]; rw [LowerBounds.Exact.expect_ite, LowerBounds.Exact.count_z, card_span _ (by norm_num [q])]; norm_num]
  refine (mul_le_mul_of_nonneg_right both_pass s0).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mean_low fun a k => abs_hint_shift _ t k) (by positivity)

/-- A stock pass signs exactly if the view of the ideal attempt passes. -/
theorem chance_eq (A : Mat) (s : Pair) : chance H A s mu =
    ((law (Prod.fst <$> LowerBounds.Exact.attempt (fixedHash H) A s mu)).toOuterMeasure {v | Passes v.2.2}).toReal := by
  rw [chance, ← LowerBounds.Exact.stockAttempt, LowerBounds.Exact.prog_map_eq, LowerBounds.Exact.prog_map_eq, LowerBounds.Exact.attempt_bind,
    LowerBounds.Exact.attempt_bind, ← mean_ind, ← mean_ind]
  simp only [LowerBounds.Exact.law_sample_bind, LowerBounds.Exact.law_pure, mean_bind, mean_pure]
  refine congrArg _ (congrArg _ (funext fun y => ind_congr ?_))
  simp only [LowerBounds.Exact.keyedOut]
  split_ifs with h <;> simp [h]
end ExactSeeds.Proof.Often

namespace ExactSeeds.Proof
open Common Common.Regularity Finset Further Often
open LowerBounds.Exact (fixedHash Passes)
open scoped BigOperators
/-- **A stock pass signs often** if challenges are calm. -/
theorem often : Further.Often := by
  intro H A s mu k1 k2
  have near := LowerBounds.Exact.oneAttempt_of Regularity.Main.pieces Regularity.sameSizes Regularity.Main.envY Regularity.Main.envF
    H A s mu k1 k2
  have gap := event_le_add_statDist (LowerBounds.Exact.law (LowerBounds.Exact.simulate (fixedHash H) (Common.image A s) mu))
    (LowerBounds.Exact.law (Prod.fst <$> LowerBounds.Exact.attempt (fixedHash H) A s mu)) {v | Passes v.2.2}
  rw [statDist_comm, ← chance_eq] at gap
  have first : 0.1953 * (𝔼 w1, max 0 (1 - Real.exp (spread H (Common.image A s) mu w1 / 1022 - 16.1))) - fine A / 2 ≤
      chance H A s mu := sub_le_iff_le_add.2 ((simulate_often H mu _).trans (gap.trans (add_le_add_right near _)))
  refine ⟨first, le_trans (sub_le_sub_right ?_ _) first⟩
  have tail : Real.exp (14000 / 1022 - 16.1) ≤ 0.0936 := by
    have a := Real.quadratic_le_exp_of_nonneg (x := 0.4) (by norm_num)
    have b := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
    rw [← Real.exp_nat_mul] at b
    have c := mul_le_mul b a (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at c
    refine (Real.exp_le_exp.2 (show _ ≤ -((2 : ℕ) * 1 + 0.4 : ℝ) by norm_num)).trans ?_
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) c).trans (by norm_num)
  rw [calm, mul_expect, mul_expect]
  refine expect_le_expect fun w1 _ => ?_
  split_ifs with h
  · have := Real.exp_le_exp.2 (show spread H (Common.image A s) mu w1 / 1022 - 16.1 ≤ 14000 / 1022 - 16.1 by linarith)
    linarith [le_max_right 0 (1 - Real.exp (spread H (Common.image A s) mu w1 / 1022 - 16.1))]
  · linarith [le_max_left 0 (1 - Real.exp (spread H (Common.image A s) mu w1 / 1022 - 16.1))]
end ExactSeeds.Proof
