import Glaze.Centred.Game.Proof.GridOne
import Glaze.Centred.Game.Statement.Grid
-- A copy of `Glaze.Game.Proof.GridRows` for lists of rows, files and three widths.
/-! # The budget and the figures of the map on the rows -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Gauss Common.Subgaussian Classical Real
open Rime.Estimates.Grid (keep keep_le_one one_sub_add one_sub_mul)
open Finset
open scoped ENNReal
variable {ρ : Row} (U : PieceSet ρ)

/-- The variance of the noise of a group of `k` parties, or 0. -/
def Row.bySize (ρ : Row) (k : ℕ) (x : ℚ) : ℚ :=
  if k = 0 then ρ.m * ρ.variance x (ρ.α₀.getD 0 / ρ.m) else ρ.variance x (ρ.groups[k - 1]?.getD 0)
theorem Row.var_eq (G : Finset (Party ρ)) (x : ℚ) : ρ.var G x = ρ.bySize #G x := by
  by_cases h : G = ∅ <;> simp [Row.var, Row.bySize, Row.noise, h]
theorem sum_holder (h : #U.1ᶜ = ρ.m) (x : ℚ) :
    ∑ G : Holder U, 1 / ρ.var G.1 x = ∑ k ∈ range (ρ.m + 1), ρ.m.choose k * (1 / ρ.bySize k x) := by
  rw [← sum_subtype (univ.filter (Holds U)) (by simp) fun G => 1 / ρ.var G x, sum_subset (s₂ := U.1ᶜ.powerset)
    (fun G hG => mem_powerset.2 (le_compl_iff_disjoint_left.2 (mem_filter.1 hG).2.1)) fun G hG no => ?_]
  · simp only [Row.var_eq]; rw [sum_powerset_apply_card fun k => 1 / ρ.bySize k x, h]; simp
  · have : ρ.noise G = none := by
      simpa [Holds, le_compl_iff_disjoint_left.1 (mem_powerset.1 hG)] using no
    simp [Row.var, Row.variance, this]
theorem rows_budget : Budget := fun ρ h x hx => by
  have := (by decide +kernel : ∀ ρ ∈ rows, ∀ x ∈ [ρ.width.1, ρ.width.2], ρ.budget x ≤ 1 ∧
    x ^ 2 * (1 / ρ.piece x + ∑ k ∈ range (ρ.m + 1), ρ.m.choose k * (1 / ρ.bySize k x)) = ρ.budget x) ρ h x hx
  obtain ⟨h0, h1, -⟩ := rows_sizes ρ h
  exact ⟨this.1, fun U => by rw [sum_holder U (card_compl_set U h0 h1), this.2]⟩

/-- What the map asks of one part of a row, in rational numbers. -/
def Row.Fine (ρ : Row) (x σ a : ℚ) : Prop := let v := x ^ 2 / ρ.budget x; let g := v - σ ^ 2
  0 < x ∧ 2⁻¹ ≤ σ ∧ 0 < a ∧ (1 / 500 ≤ g ∧ g ≤ 1) ∧ (2 ≤ v ∧ v + 2 ≤ ρ.piece x) ∧
    ∀ k ≤ ρ.groups.length, (k = 0 → ρ.α₀.isSome) → 4 ≤ ρ.bySize k x ∧ 1 / ρ.bySize k x + (v / ρ.bySize k x) ^ 2 / g ≤ 1 / a
theorem rows_fine : ∀ ρ ∈ rows, ρ.T < ρ.N → ρ.Fine ρ.width.1 ρ.grid.1 2 ∧ ρ.Fine ρ.width.2 ρ.grid.2 0.978 := by
  unfold Row.Fine; decide +kernel
/-- The variances of the noises on the piece of `U`, in a part where `ρ` is `x`. -/
abbrev noises (x : ℚ) (G : Holder U) : ℝ := ρ.var G.1 x
theorem Row.Fine.facts {x σ a : ℚ} (row : ρ ∈ rows) (part : x ∈ [ρ.width.1, ρ.width.2]) (h : ρ.Fine x σ a) :
    Grid.Facts (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) a := by
  obtain ⟨hx, -, ha, gap, post, each⟩ := h
  have mem (G : Holder U) := each #G.1 (by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 G.2.2
    unfold Row.noise at hb
    split at hb
    · simp [*]
    · have := (List.getElem?_eq_some_iff.1 hb).1; omega) fun z => by simpa [Row.noise, card_eq_zero.1 z] using G.2.2
  have c {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.2 h
  refine ⟨⟨by simpa using c gap.1, by simpa using c gap.2⟩, by exact_mod_cast post, ?_, fun G => by simpa [noises, Row.var_eq] using c (mem G).1,
    by exact_mod_cast ha, fun G => by simpa [noises, Row.var_eq] using c (mem G).2⟩
  have : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [← (rows_budget ρ row x part).2 U]; push_cast
  rw [one_div_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 this)]

theorem root (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : √(a * x ^ 2) = √a * x := by rw [sqrt_mul' _ (sq_nonneg x), sqrt_sq hx]
theorem trial_eq (x : ℚ) (σ : ℝ) (r : ℤ) :
    trial U x σ r = Grid.trial (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) r := by
  have seen : Grid.seen (ρ.piece x) (noises U x) = bare U x := by
    simp only [Grid.seen, Grid.joint, PMF.map_bind, PMF.map_comp, indep_eq_pi, bare]
    exact congrArg _ (funext fun s => (pi_map _ fun _ => (s + ·)).symm)
  simp only [Grid.trial, Grid.marked, seen, Grid.centre, mul_comm ((x : ℝ) ^ 2 / _), PMF.bind_bind, PMF.bind_map, trial]
  push_cast; rfl

/-! ## The factor -/
theorem delta_small : delta √2 ≤ 2⁻¹ ^ 55 ∧ delta √0.978 ≤ 1.19 * 2⁻¹ ^ 27 := by
  have h1 := pi_sq_gt
  have h2 := log_two_lt_d9
  refine ⟨(delta_le_rpow (k := 55) (by positivity) ?_ ?_).trans_eq ?_, (delta_le_rpow (k := 27 - 1 / 4) (by positivity) ?_ ?_).trans ?_⟩
  any_goals rw [sq_sqrt (by norm_num)]; nlinarith
  · rw [rpow_neg zero_le_two, show (55 : ℝ) = (55 : ℕ) by norm_num, rpow_natCast, inv_pow]
  · rw [neg_sub, rpow_sub two_pos, show (27 : ℝ) = (27 : ℕ) by norm_num, rpow_natCast, inv_pow, div_eq_mul_inv]
    gcongr
    exact (rpow_le_rpow zero_le_two (show (2 : ℝ) ≤ 1.19 ^ 4 by norm_num) (by norm_num)).trans_eq (by
      rw [one_div, show (4 : ℝ) = (4 : ℕ) by norm_num, pow_rpow_inv_natCast (by norm_num) (by norm_num)])
/-- The loss of one coefficient, for at most `2 ^ 22` sums at the variance 2 or more. -/
theorem keep_ge {a d : ℝ} (h : delta √a ≤ d) {n : ℕ} (hn : n ≤ 2 ^ 22) : .ofReal (1 - (d + 2⁻¹ ^ 33)) ≤ keep a * keep 2 ^ n := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((one_sub_add (delta_nonneg √a) (mul_nonneg n.cast_nonneg (delta_nonneg √2))).trans
    (mul_le_mul_right (one_sub_mul (delta_nonneg _) n) _))
  have : (n : ℝ) * delta √2 ≤ 2 ^ 22 * 2⁻¹ ^ 55 := mul_le_mul (by exact_mod_cast hn) delta_small.1 (delta_nonneg _) (by positivity)
  norm_num at this ⊢
  linarith
theorem card_holder (row : ρ ∈ rows) : 2 * Fintype.card (Holder U) + 6 ≤ 2 ^ 22 := by
  obtain ⟨h0, h1, h2⟩ := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.N ∧ ρ.m ≤ 9) ρ row
  have : Fintype.card (Holder U) ≤ #U.1ᶜ.powerset := by
    rw [Fintype.card_subtype]
    exact card_le_card fun G hG => mem_powerset.2 (le_compl_iff_disjoint_left.2 (mem_filter.1 hG).2.1)
  rw [card_powerset, card_compl_set U h0 h1] at this
  have := Nat.pow_le_pow_right two_pos h2
  omega

theorem trials_kept : Keeps := fun ρ row lt U r => by
  obtain ⟨f₁, f₂⟩ := rows_fine ρ row lt
  have n : 2 * Fintype.card (Holder U) + 3 ≤ 2 ^ 22 := by have := card_holder U row; omega
  have k₁ := Grid.keeps_one (f₁.facts U row (by simp)) (le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
    (keep_ge (delta_small.1.trans_eq' (by norm_num)) n)) r
  have k₂ := Grid.keeps_one (f₂.facts U row (by simp)) (le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
    (keep_ge (delta_small.2.trans_eq' (by norm_num)) n)) r
  rw [← trial_eq U] at k₁ k₂
  norm_num at k₁ k₂ ⊢
  exact ⟨k₁, k₂⟩

end Glaze.Game
