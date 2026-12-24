import RobustTables.Proof.Rate.PlanSigns
import SeedEngine.Proof.SharingTools
import Common.Tools.Ratio

/-! # The noise of all members is rarely wide, for all named points -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly Common.Gauss SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Real
open MoulinCores (bits ripple slight ripple_pow_le)
open MoulinCores.Rate (exp_le_inv)
open MoulinTables.Rate
open scoped ENNReal
namespace Tails
variable {α : Type} {N : ℕ}

/-- A Gaussian draw after a move of at most one half. -/
theorem moved {σ c δ θ : ℝ} (hσ : 3 ≤ σ) (hδ : |δ| ≤ 1 / 2) :
    mean (gauss σ (c + δ)) (fun z => .ofReal (exp (θ * (z - c)))) ≤ ripple * .ofReal (exp (θ ^ 2 * σ ^ 2 / 2 + |θ| / 2)) := by
  have e (z : ℤ) : ENNReal.ofReal (exp (θ * (z - c))) = .ofReal (exp (θ * δ)) * .ofReal (exp (θ * (z - (c + δ)))) := by
    rw [exp_mul_exp]; congr 2; ring
  have g : mean (gauss σ (c + δ)) (fun z => .ofReal (exp (θ * (z - (c + δ))))) ≤ ripple * .ofReal (exp (θ ^ 2 * σ ^ 2 / 2)) := by
    refine (mgf_le_centre (a := 3) (by norm_num) hσ _ _).trans_eq ?_
    have := delta_nonneg 3; have := delta_lt_one (a := 3) (by norm_num)
    rw [ripple, ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
  have b : θ * δ ≤ |θ| / 2 := (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg θ])
  simp only [e, mean_mul]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.2 b)) g).trans_eq ?_
  rw [mul_left_comm, exp_mul_exp, add_comm]
/-- The sum over a panel, around the sum of the centres. -/
theorem panel {σ v θ : ℝ} (hN : N ≤ 256) (S : Finset (Fin N)) (hv : #S * σ ^ 2 ≤ v) (P : Fin N → PMF α) (g : α → ℤ) (u : Fin N → ℝ)
    (h : ∀ j, mean (P j) (fun y => .ofReal (exp (θ * (g y - u j)))) ≤ ripple * .ofReal (exp (θ ^ 2 * σ ^ 2 / 2 + |θ| / 2))) :
    mean (each N P) (fun y => .ofReal (exp (θ * ((∑ j ∈ S, g (y j) : ℤ) - ∑ j ∈ S, u j)))) ≤ .ofReal 1.001 * .ofReal (exp (θ ^ 2 * v / 2 + 128 * |θ|)) := by
  have e (y : Fin N → α) : ENNReal.ofReal (exp (θ * ((∑ j ∈ S, g (y j) : ℤ) - ∑ j ∈ S, u j))) =
      ∏ j, if j ∈ S then .ofReal (exp (θ * (g (y j) - u j))) else 1 := by
    rw [prod_ite_mem, univ_inter, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum, sum_sub_distrib, Int.cast_sum]
  have n : #S ≤ 256 := (card_le_univ S).trans (by simpa using hN)
  simp only [e]
  rw [mean_each_prod P fun j y => if j ∈ S then .ofReal (exp (θ * (g y - u j))) else 1]
  refine (prod_le_prod' (g := fun j => if j ∈ S then ripple * .ofReal (exp (θ ^ 2 * σ ^ 2 / 2 + |θ| / 2)) else 1) fun j _ => ?_).trans ?_
  · split_ifs
    exacts [h j, (mean_const _ _).le]
  · rw [prod_ite_mem, univ_inter, prod_const, mul_pow, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    refine mul_le_mul' ((ripple_pow_le (by omega)).trans slight_le) (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    have : (#S : ℝ) ≤ 256 := by exact_mod_cast n
    nlinarith [abs_nonneg θ, sq_nonneg θ]
/-- A tail around a known shift. -/
theorem tail {μ : PMF α} {W : α → ℝ} {v θ a s : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ t, mean μ (fun y => .ofReal (exp (t * W y))) ≤ .ofReal 1.001 * .ofReal (exp (t ^ 2 * v / 2 + 128 * |t|))) :
    mean μ (fun y => ind (a ≤ |s + W y|)) ≤
      .ofReal 1.001 * .ofReal (exp (θ ^ 2 * v / 2 + 128 * θ - θ * a)) * (.ofReal (exp (θ * s)) + .ofReal (exp (-θ * s))) := by
  refine (mean_mono _ fun y _ => ind_abs_le hθ).trans ?_
  simp only [mul_add θ, mul_add (-θ), ← exp_mul_exp, mean_mul, mean_add]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right (h θ) _) (mul_le_mul_right (h (-θ)) _)) _).trans_eq ?_
  rw [neg_sq, abs_neg, abs_of_nonneg hθ, sub_eq_add_neg, ← exp_mul_exp (θ ^ 2 * v / 2 + 128 * θ)]
  ring
/-- The shares of a panel sum to the scaled value. -/
theorem shares_sum {p : Profile} {V P : Type} [CommRing V] [CommRing P] (G : Points p.Party P) (up : V →+* P) (pr : P →+ V)
    (lin : ∀ c y, pr (up c * y) = c * pr y) (one : pr 1 = 1) {s : P} (hs : G.Slot s) {C' O : Finset p.Party} (hO : #C' < #O) (k : ℕ) (x : ℤ) (y : p.Party → P) :
    ∑ j ∈ O, pr (G.weight s O j * k * G.fill s C' x y j) = ((k * x : ℤ) : V) := by
  have e : ∑ j ∈ O, G.weight s O j * G.fill s C' x y j = x := (Points.shares_fill hs Set.univ C' _ _).interpolate (Set.subset_univ _) hO
  rw [← map_sum, sum_congr rfl fun j _ => mul_right_comm _ _ _, ← sum_mul, e, ← mul_one ((k * x : ℤ) : V), ← one, ← lin]
  congr 1; simp only [map_intCast]; push_cast; ring

variable {p : Profile} {X : Firm p} {ε : ℝ} {C' : Finset p.Party} {μ : PMF Shift}
/-- The exact noises of all parties after their moves. -/
abbrev exactly (C' : Finset p.Party) (μ : PMF Shift) (m : Named X.R) (a : Name) (x : Pair) : PMF (p.Party → Pair) := each p.N fun j =>
  μ.bind (exactNoise 17 p.dev (fun i => some (m.share₁ C' a x.1 j i).val, fun i => some (m.share₂ C' a x.2 j i).val))
variable {w θ : ℝ} (ok : X.Ok ε) (hf : #C' = p.f) (pw : p.T₁ * p.dev.1 ^ 2 ≤ w ^ 2) (pn : p.T₂ * p.dev.2 ^ 2 ≤ 10500 ^ 2)
  (small : ∀ δ ∈ μ.support, (∀ i, |δ.1 i| ≤ 1 / 2) ∧ ∀ i, |δ.2 i| ≤ 1 / 2)
include ok hf small
include pw in
theorem wide_place (m : Named X.R) (a : Name) (x : Pair) (i) : ∃ M : ℤ, ∀ t, mean (exactly C' μ m a x) (fun y => .ofReal (exp (t *
    (((panelSum a y).1 i - q * M : ℤ) - Row.three.step₁ * x.1 i)))) ≤ .ofReal 1.001 * .ofReal (exp (t ^ 2 * w ^ 2 / 2 + 128 * |t|)) := by
  have c := (ok.profile.panels a).1 0
  have t₁ := ok.profile.sizes.2.2.1
  obtain ⟨M, hM⟩ := vals_sum (p.wide a 0) (fun j => m.share₁ C' a x.1 j i) (Row.three.k₁ * x.1 i) (by
    simp only [Named.share₁, (ok.panels a).1 i]
    exact shares_sum _ _ _ ok.rings.linear.1 ok.rings.linear.2.1 (ok.rings.slots _).2.1 (by omega) ..)
  refine ⟨M, fun t => le_trans (le_of_eq (mean_congr _ fun y _ => ?_)) (panel ok.profile.sizes.1 (p.wide a 0) (by rw [c]; exact pw) _ (·.1 i)
    (fun j => q * (m.share₁ C' a x.1 j i).val / 2 ^ 17) (θ := t) fun j => ?_)⟩
  · rw [hM]
    simp only [panelSum, Finset.sum_apply, Row.step₁, Row.n]
    congr 3; push_cast; ring
  · rw [mean_bind]
    refine mean_le _ fun δ hδ => ?_
    rw [exactNoise, mean_first _ _ i fun z => .ofReal (exp (t * (z - _)))]
    exact moved (dev_ge ok.profile).1 ((small δ hδ).1 i)
include pn in
theorem narrow_place (m : Named X.R) (a : Name) (x : Pair) (i) : ∃ M : ℤ, ∀ t, mean (exactly C' μ m a x) (fun y => .ofReal (exp (t *
    (((panelSum a y).2 i - q * M : ℤ) - Row.three.step₂ * x.2 i)))) ≤ .ofReal 1.001 * .ofReal (exp (t ^ 2 * 10500 ^ 2 / 2 + 128 * |t|)) := by
  have c := (ok.profile.panels a).2 0
  have t₂ := ok.profile.sizes.2.2.2
  obtain ⟨M, hM⟩ := vals_sum (p.narrow a 0) (fun j => m.share₂ C' a x.2 j i) (Row.three.k₂ * x.2 i) (by
    simp only [Named.share₂, (ok.panels a).2.1 i]
    exact shares_sum _ _ _ ok.rings.linear.2.2.1 ok.rings.linear.2.2.2 (ok.rings.slots _).2.2 (by omega) ..)
  refine ⟨M, fun t => le_trans (le_of_eq (mean_congr _ fun y _ => ?_)) (panel ok.profile.sizes.1 (p.narrow a 0) (by rw [c]; exact pn) _ (·.2 i)
    (fun j => q * (m.share₂ C' a x.2 j i).val / 2 ^ 16) (θ := t) fun j => ?_)⟩
  · rw [hM]
    simp only [panelSum, Finset.sum_apply, Row.step₂, Row.n]
    congr 3; push_cast; ring
  · rw [mean_bind]
    refine mean_le _ fun δ hδ => ?_
    rw [exactNoise, mean_second _ _ i fun z => .ofReal (exp (t * (z - _)))]
    exact moved (dev_ge ok.profile).2 ((small δ hδ).2 i)
omit ok hf small

/-- The bound at one place of the first part, for the summed deviation `w`, the tilt `θ` and the value `z` of the nonce. -/
def place (w θ : ℝ) (z : ℤ) : ℝ≥0∞ := .ofReal 1.001 * .ofReal (exp (θ ^ 2 * w ^ 2 / 2 + 128 * θ - θ * 523380)) *
  (.ofReal (exp (θ * (Row.three.step₁ * z))) + .ofReal (exp (-θ * (Row.three.step₁ * z))))
theorem mean_place {c b : ℝ} (e : exp (θ ^ 2 * w ^ 2 / 2 + 128 * θ - θ * 523380 + θ ^ 2 * (Row.three.step₁ ^ 2 * (8 / 3)) / 2) ≤ 1 / c)
    (hb : 2 * (1.001 * (1 / c)) ≤ b / 1280) (i) : mean Row.three.table (fun x => place w θ (x.1 i)) ≤ .ofReal (b / 1280) := by
  have t : Sub Row.three.table (fun x => x.1 i) (8 / 3) 1 := fun θ => (mean_first _ _ i fun x => .ofReal (exp (θ * x))).trans_le (wide_sub θ)
  simp only [place, mean_mul, mean_add]
  refine (mul_le_mul_right (add_le_add (t.scale _ _) (t.scale _ _)) _).trans ?_
  rw [one_mul, one_mul, neg_sq, ← two_mul, mul_left_comm, mul_assoc, exp_mul_exp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
/-- A tilt for each of the three caps. -/
theorem tilt (h : p.T₁ * p.dev.1 ^ 2 ≤ 100400 ^ 2) : ∃ w θ b : ℝ, 0 ≤ θ ∧ p.T₁ * p.dev.1 ^ 2 ≤ w ^ 2 ∧ 0 ≤ b ∧ b + 0.0028 ≤ wideLoss p ∧
    ∀ i, mean Row.three.table (fun x => place w θ (x.1 i)) ≤ .ofReal (b / 1280) := by
  unfold wideLoss
  split_ifs with a b
  · exact ⟨94000, 44585 / 10 ^ 9, 0.0223, by norm_num, a, by norm_num, by norm_num, mean_place (exp_le_inv 11 (f := 0.66) (c := 115000) (by norm_num)
      (by norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)) (by norm_num)⟩
  · exact ⟨98000, 41838 / 10 ^ 9, 0.0453, by norm_num, b, by norm_num, by norm_num, mean_place (exp_le_inv 10 (f := 0.945) (c := 56600) (by norm_num)
      (by norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)) (by norm_num)⟩
  · exact ⟨100400, 40304 / 10 ^ 9, 0.0677, by norm_num, h, by norm_num, by norm_num, mean_place (exp_le_inv 10 (f := 0.544) (c := 37900) (by norm_num)
      (by norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)) (by norm_num)⟩
include ok hf small
include pw in
theorem brief (hθ : 0 ≤ θ) (m : Named X.R) (a : Name) (x : Pair) : mean (exactly C' μ m a x) (fun y => ind ¬ Brief (panelSum a y)) ≤ ∑ i, place w θ (x.1 i) := by
  choose M hM using wide_place ok hf pw small m a x
  refine (mean_mono _ fun y _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (523380 : ℝ) ≤ |Row.three.step₁ * x.1 i +
    ((((panelSum a y).1 i - q * M i : ℤ) : ℝ) - Row.three.step₁ * x.1 i)|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine ⟨i, not_lt.1 fun b => hi ⟨(panelSum a y).1 i - q * M i, ?_, by rw [Int.cast_sub, q_mul, sub_zero]⟩⟩
    rw [add_sub_cancel] at b
    exact_mod_cast b
  · rw [mean_sum]
    exact sum_le_sum fun i _ => tail hθ (hM i)
include pn in
theorem tight (m : Named X.R) (a : Name) (x : Pair) : mean (exactly C' μ m a x) (fun y => ind ¬ Tight x (panelSum a y)) ≤ .ofReal 0.0028 := by
  choose M hM using narrow_place ok hf pn small m a x
  refine (mean_mono _ fun y _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (55600 : ℝ) ≤ |0 +
    ((((panelSum a y).2 i - q * M i : ℤ) : ℝ) - Row.three.step₂ * x.2 i)|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ⟨i, not_lt.1 fun b => hi ⟨M i, by rwa [zero_add] at b⟩⟩
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ (.ofReal (0.0028 / 1536)) fun i _ => (tail (θ := 503 / 10 ^ 6) (by norm_num) (hM i)).trans ?_).trans_eq ?_
    · have e := exp_le_inv 13 (f := 0.95) (c := 1100000) (x := (503 / 10 ^ 6) ^ 2 * 10500 ^ 2 / 2 + 128 * (503 / 10 ^ 6) - 503 / 10 ^ 6 * 55600)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [mul_zero, mul_zero, exp_zero, ← ENNReal.ofReal_add zero_le_one zero_le_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      norm_num
end Tails
open Tails

theorem noiseTails : NoiseTails := by
  intro p X ε F C' ν ok hf ⟨pr, μ, under, small⟩
  obtain ⟨w, θ, b, hθ, pw, b0, hb, each⟩ := tilt pr.1
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (under default).one_le)
  refine ⟨fun x => .ofReal F ^ p.N * (∑ i, place w θ (x.1 i) + .ofReal 0.0028), ?_, fun m a x => ?_⟩
  · rw [mean_mul, mean_add_const, mean_sum, mul_comm (wideLoss p), ENNReal.ofReal_mul (pow_nonneg F0 _), ENNReal.ofReal_pow F0]
    refine mul_le_mul_right ((add_le_add_left (sum_le_card_nsmul _ _ _ fun i _ => each i) _).trans ?_) _
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  · refine ((ratioLe_each_pow p.N fun j => under _).mean_le _).trans (mul_le_mul_right ?_ _)
    refine le_trans ?_ (add_le_add (brief ok hf pw small hθ m a x) (tight ok hf pr.2.1 small m a x))
    rw [← mean_add]
    exact mean_mono _ fun y _ => (ind_mono not_and_or.1).trans (ind_or_le _ _)

end RobustTables.Rate
