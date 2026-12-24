import RimeCapped.Levers.Witness.Admit
import RimeCapped.Levers.Witness.ZeroPath
import RimeCapped.Levers.Proof.Rows.All
import RimeCapped.Witness.SampleOnto
/-! # Rows 33 to 36 are live, admit a pair and can sign -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Common Levers.Row
open RimeCapped.Wit (mem_ball mem_each log_le sample_onto)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem sum_byRow {ρ : Row} (hc : ρ.centred = true) (a b : ℝ) : ∑ p, ρ.byRow a b p = 1280 * a + 256 * b := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Row.byRow, hc, Negacyclic.divNat_pair, Scored, sum_const, card_univ, Fintype.card_fin, Fin.sum_univ_six]
  simp; ring
/-- Ω ≤ Ω₀ from the two parts, on a centred row with V₁° = V₁. -/
theorem admissible_of {s : ℝ} (hs : Under s) {ρ : Row} (hc : ρ.centred = true) (h0 : ρ.V0 = ρ.V1) {I : ρ.Places} (hI : ∀ p ∈ I.1, p.modNat.val < 34) {v1 v2 k1 k2 kW δ : ℝ}
    (σ1 : ρ.σ1 = √v1) (σ2 : ρ.σ2 = √v2) (e1 : k1 = ρ.χ * (1 - ρ.υ1) ^ 2 / ρ.V1) (e2 : k2 = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VA)
    (e3 : k2 + δ = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VB) (e4 : kW = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VW)
    (pos : 0 < ρ.V1 ∧ 0 < ρ.VA ∧ 0 < ρ.VB ∧ 0 < ρ.VW ∧ 0 ≤ v1 ∧ 0 ≤ v2 ∧ 0 ≤ k1 ∧ 0 ≤ kW ∧ kW ≤ k2 ∧ 0 ≤ δ)
    (L1 : 0 ≤ v1 * k1 * s + v1 * 0 * 66 - v1 * ρ.ϑ1 ∧ 2 * (v1 * k1 * s + v1 * 0 * 66 - v1 * ρ.ϑ1) < 1)
    (L2 : 0 ≤ v2 * k2 * s + v2 * δ * 66 - v2 * ρ.ϑ2 ∧ 2 * (v2 * k2 * s + v2 * δ * 66 - v2 * ρ.ϑ2) < 1)
    (sum : ρ.B + expo (v1 * k1) (v1 * 0) (v1 * ρ.ϑ1) 48 s 2764 66 2324 1280 0 (v1 * (1280 * k1)) +
      expo (v2 * k2) (v2 * δ) (v2 * ρ.ϑ2) 48 s 2764 66 2324 1536 (5 * ρ.m) (v2 * (1280 * k2 + 256 * kW + 5 * ρ.m * δ)) ≤ ρ.Ω0) : Admissible I flat := by
  obtain ⟨V1, VA, VB, VW, p1, p2, p3, p4, p5, p6⟩ := pos
  let d : Place → ℝ := fun p => ρ.byRow k2 kW p + if p ∈ I.1 then δ else 0
  have cI : (#I.1 : ℝ) = 5 * ρ.m := by rw [card_places, nR, hc]; simp
  have a := flat_part hs (n := 5) (J := ∅) (by simp) (d := fun _ => k1) p1 p3 le_rfl (fun _ => ⟨p3, by simp⟩) L1.1 L1.2
  have b := flat_part hs (n := 6) hI (d := d) p2 (p4.trans p5) p6 (fun p => by
    simp only [d, byRow]; split_ifs <;> constructor <;> linarith) L2.1 L2.2
  have sd : ∑ p, d p = 1280 * k2 + 256 * kW + 5 * ρ.m * δ := by
    rw [sum_add_distrib, sum_byRow hc, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, cI]
  rw [sd, cI] at b
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_empty] at a
  have e (x : Centre) : ENNReal.ofReal (exp (ρ.χ * nu I flat x ^ 2 - ρ.excess x)) = .ofReal (exp ρ.B) *
      (.ofReal (exp (∑ p, k1 * scale flat x.1 p ^ 2 - ρ.ϑ1 * energy x.1)) * .ofReal (exp (∑ p, d p * scale flat x.2 p ^ 2 - ρ.ϑ2 * energy x.2))) := by
    have v (p) : 0 < var I p := by unfold var byRow; split_ifs <;> assumption
    have v' (p) : ρ.var1 p = ρ.V1 := by unfold var1; rw [h0, ite_self]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, nu, Row.inner, sq_sqrt (add_nonneg
      (sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) (v' i ▸ V1.le)) (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (v p).le)),
      Row.excess, mul_add, mul_sum, mul_sum]
    have s1 : ∑ i, ρ.χ * ((ρ.shift flat x).1 i * (ρ.shift flat x).1 i / ρ.var1 i) = ∑ p, k1 * scale flat x.1 p ^ 2 := sum_congr rfl fun p _ => by
      simp only [shift, turn, Pi.smul_apply, smul_eq_mul, v', e1]; ring
    have s2 : ∑ p, ρ.χ * ((ρ.shift flat x).2 p * (ρ.shift flat x).2 p / var I p) = ∑ p, d p * scale flat x.2 p ^ 2 := sum_congr rfl fun p _ => by
      simp only [shift, turn, Pi.smul_apply, smul_eq_mul, var, d]
      by_cases hp : p ∈ I.1
      · rw [if_pos hp, if_pos hp, byRow_scored (scored_of_mem I hp), e3]; ring
      · rw [if_neg hp, if_neg hp]; unfold byRow; split_ifs
        · rw [e2]; ring
        · rw [e4]; ring
    rw [s1, s2]
    exact congrArg (fun t => ENNReal.ofReal (exp t)) (by ring)
  rw [Admissible, σ1, σ2]
  simp only [e]
  have : IsProbabilityMeasure (normal 6 √v2) := by unfold normal; infer_instance
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_mul (measurable_form (fun _ => k1) _).aemeasurable (measurable_form _ _).aemeasurable]
  refine (mul_le_mul_right (mul_le_mul' a b) _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← add_assoc]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_eq_of_le ?_ sum))
  norm_num

theorem flat_ball : (flat + fun i => if i = 0 then 1 else 0) ∈ Ball := mem_ball.2 (by decide +kernel)
theorem flat_fits (r : Ints) (off rate) : (r.row (widest r off rate)).Fits (flat + (r.row (widest r off rate)).fixed) := by
  refine ⟨fun i h => ?_, ?_⟩
  · obtain rfl : i = 0 := by simpa using h
    exact (show flat 0 + 1 = 1 by decide +kernel)
  · rw [add_sub_cancel_right]; exact ⟨flat_ball, flat_peak⟩
/-- The keys that count the places of a row. -/
def counting (r : Ints) (t : Programs r) : (r.row t).Keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩
theorem first_set {r} (hr : r ∈ rows) (t : Programs r) : ∃ I, places (ρ := r.row t) 0 0 (counting r t) = some I ∧ ∀ p, p ∈ I.1 ↔ p.divNat ≠ 0 ∧ p.modNat.val < r.m := by
  obtain ⟨-, -, hm, hA, hW⟩ := (Rows.plain r hr).1
  obtain ⟨I, e, k⟩ := places_first (ρ := r.row t) hm (o := 0) (x := 0) (keys := counting r t) (fun _ => rfl) (by simp [Ints.edge]) fun p => by
    rw [Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add,
      Nat.div_eq_of_lt (Nat.div_lt_self (dA_pos (divides ((Dvd.intro _ rfl).trans hA) hW) p) one_lt_two), Nat.cast_zero]
  exact ⟨I, e, fun p => (k p).trans (by simp [Scored])⟩
theorem admits_first {r} (hr : r ∈ rows) {I : (bare r).Places} (hI : ∀ p ∈ I.1, p.modNat.val < r.m) : Admissible (ρ := bare r) I flat := by
  have key (a : r.m ≤ 34 ∧ 0 < r.fm ∧ r.fm ≤ 2 ^ 16 ∧ 16 ≤ r.fe) := fun pos L1 L2 sum => admissible_of under_sums (ρ := bare r) rfl rfl (I := I)
    (fun p hp => (hI p hp).trans_le a.1) (v1 := r.X1 / 2 ^ 20) (v2 := r.X2 / 2 ^ 20)
    (δ := r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bB) - r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bA))
    rfl rfl rfl rfl (add_sub_cancel _ _) rfl pos L1 L2 (le_trans sum (sub_le_sub_left (log_le a.2.1 a.2.2.1 a.2.2.2) (r.nr / 2 ^ 16)))
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact key (by decide) (by norm_num [bare]) (by norm_num [bare]) (by norm_num [bare]) (by norm_num [bare, expo])
theorem rowsAdmit : RowsAdmit := fun r hr off rate => by
  obtain ⟨I, -, k⟩ := first_set hr (widest r off rate)
  exact ⟨flat_fits r off rate, I, k, admits_first hr fun p hp => ((k p).1 hp).2⟩

theorem widest_sound (h : FitShare) (r off rate) : (widest r off rate).Sound := by
  refine ⟨fun c k => ⟨sub_add_cancel c _ ▸ k.2.1, k.2.2⟩, ?_, fun _ _ h => h, fun _ _ h => ⟨h.1, fun z hz => by
    have := h.2 z hz
    convert this using 3
    exact Iff.rfl⟩⟩
  have := h (1, 0.013) (by simp) (fun i => if i = 0 then 1 else 0) (fun i => by split_ifs <;> simp) (by decide +kernel)
  refine le_trans (by norm_num) (this.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)))
  obtain ⟨b, a, -, p⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨b, a, (sub_add_cancel c _).symm ▸ b, fun v => (p v).trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v))⟩
theorem zero_mem_piece {r : Ints} {t : Programs r} {κ} (F : Fit (r.row t) κ) : 0 ∈ (r.row t).piece.support := by
  have s1 := F.pieces.1
  have s2 := F.pieces.2.1
  simp only [Row.piece, gauss₂, Bool.false_eq_true, if_false, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, 0, mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, rfl⟩
theorem not_over (r : Ints) (z) (y : (bare r).Places × Challenge) : ¬ (bare r).level z < nu (ρ := bare r) y.1 y.2 (real 0) := fun this => by
  rw [real_zero] at this
  simp [bare, nu, Row.inner, Row.shift, turn, scale_zero] at this
  exact absurd this (not_lt.2 (by positivity))
theorem excess_zero (r : Ints) : (bare r).excess (real 0) ≤ 0 := by rw [real_zero]; simp [bare, Row.excess, energy]; positivity
theorem widest_check (r off rate y) : (widest r off rate).check 0 fun _ => some y :=
  ⟨excess_zero r, fun z _ => le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ h => not_over r z y (h _ rfl).2))) (Nat.zero_le _)⟩
theorem widest_down (r off rate x s) (h : (widest r off rate).check x s) : (widest r off rate).check 0 s :=
  ⟨excess_zero r, fun z hz => le_trans (card_le_card fun _ hi => mem_filter.2 ⟨mem_univ _, fun y hy =>
    absurd ((mem_filter.1 hi).2 y hy).2 (not_over r z y)⟩) (h.2 z hz)⟩
theorem rows_room : ∀ r ∈ rows, ∀ t : Programs r, r.K ≤ r.Qa ∧ (Books.empty : Books (r.row t)).Holds r.ns := by
  intro r hr t
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, fun v => ?_, fun v => ?_⟩ <;>
    simp only [Books.empty, List.map_nil, List.sum_nil, zero_add, card_empty, Nat.cast_zero, Books.reserve1, Books.reserve2] <;>
    exact mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v)
theorem flat_mem (r : Ints) (off rate) : flat + (r.row (widest r off rate)).fixed ∈ fits (r.row (widest r off rate)) := mem_filter.2 ⟨flat_ball, flat_fits r off rate⟩
theorem rowsLive_of (h : FitShare) : RowsLive := fun r hr off rate => by
  obtain ⟨D, n, hp⟩ := samplers (r.row (widest r off rate)) (r.choice (1 / 2 ^ 60) 0) (by simp [Ints.choice]; positivity) (by simp [Ints.choice])
    (by simp [Ints.choice]) (by simp [Ints.choice])
  obtain ⟨I, -⟩ := first_set hr (widest r off rate)
  exact ⟨widest_sound h r off rate, by norm_num, ⟨D, n, hp 0 (zero_mem_piece (Rows.rowsFit r hr _ (widest_sound h r off rate) 0 0)) _
    (fun _ => ⟨(I, flat), Option.mem_def.2 rfl, flat_mem r off rate⟩) (widest_check r off rate _)⟩, rows_room r hr _⟩

/-- At a = 0 each move is 0 or -1, and at most 55 places move (the proof counts 8). -/
theorem moves_zero (I : Finset Place) (n : Fin 256) : (∀ p, Levers.moves I 0 n p ∈ ({0, -1} : Finset (ZMod 16))) ∧ #{p | Levers.moves I 0 n p ≠ 0} ≤ 55 := by
  refine ⟨fun p => by simp only [Levers.moves, within, Pi.zero_apply]; split_ifs with a b <;> simp at *, ?_⟩
  have lt {p p'} (hp : p ∈ I) (c : p < p') : nearer I 0 p < nearer I 0 p' :=
    card_lt_card ⟨fun x hx => by
      simp only [mem_filter, Pi.zero_apply, Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, true_and] at hx ⊢; exact ⟨hx.1, hx.2.trans c⟩,
      fun s => by simpa using s (mem_filter.2 ⟨hp, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, c⟩)⟩)⟩
  have mem {p} (hp : p ∈ ({p | Levers.moves I 0 n p ≠ 0} : Finset Place)) : p ∈ I ∧ n.val.testBit (nearer I 0 p) := by
    by_contra c; exact (mem_filter.1 hp).2 (if_neg c)
  refine (card_le_card_of_injOn (t := range 8) (nearer I 0) (fun p hp => mem_coe.2 (mem_range.2 ?_)) fun p hp p' hp' e => ?_).trans (by simp)
  · by_contra c
    have := (mem hp).2
    rw [Nat.testBit_lt_two_pow (n.2.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c) : 2 ^ 8 ≤ _))] at this
    cases this
  · rcases lt_trichotomy p p' with l | l | l
    exacts [absurd e (lt (mem hp).1 l).ne, l, absurd e (lt (mem hp').1 l).ne']
theorem rows_plain : ∀ r ∈ rows, 0 < r.Q ∧ r.lm ≤ 2 ^ 16 ∧ (r.ng.toPNat' : ℕ) ≤ 256 := by decide
theorem rowsSign_of (h : FitShare) : RowsSign := fun r hr off rate f short => by
  have F := Rows.rowsFit r hr _ (widest_sound h r off rate) (1 / 2 ^ 60) 0
  obtain ⟨I, e, k⟩ := first_set hr (widest r off rate)
  obtain ⟨o, ho⟩ := sample_onto flat_ball
  refine zero_signs F (by simp [Ints.choice]; positivity) (by simp [Ints.choice]) (by simp [Ints.choice]) (by simp [Ints.choice]) ?_
    (zero_mem_piece F) (fun _ => ⟨(I, flat), Option.mem_def.2 rfl, flat_mem r off rate⟩) (widest_check r off rate _) (widest_down r off rate)
    (o := o) (by norm_num) e (ho ▸ flat_fits r off rate) ?_ (rows_plain r hr).2.2 (moves_zero I.1) short
    ⟨(rows_room r hr (widest r off rate)).1, (rows_room r hr _).2, (rows_plain r hr).1⟩
  · have : (r.lm : ℝ) / 2 ^ 16 ≤ 1 := (div_le_one (by norm_num)).2 (by exact_mod_cast (rows_plain r hr).2.1)
    refine le_trans (show (1 / 2 ^ 57 : ℝ) ≤ (exp 1)⁻¹ from ?_) (inv_anti₀ (exp_pos _) (exp_le_exp.2 this))
    rw [one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
  · rw [ho, add_sub_cancel_right]; exact admits_first hr fun p hp => ((k p).1 hp).2
end RimeCapped.Levers.Wit
