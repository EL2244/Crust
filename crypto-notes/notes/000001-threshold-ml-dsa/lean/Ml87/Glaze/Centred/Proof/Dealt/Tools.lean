import Common.OracleGames.Proof.CountLaw
import Ml87.Glaze.Centred.Statement.Dealt
-- A copy of `Glaze.Centred.Proof.Dealt.Tools` at the constants of ML-DSA-87.
/-! # The centred row: tools and figures for the joins -/
noncomputable section
namespace Glaze.Game.Joins
open Common hiding Vec
open Common.Threshold JointTest Real
open Finset hiding image
variable {ρ : Row} {Γ : Setting}
set_option exponentiation.threshold 600

theorem few (row : ρ ∈ rows) {C : Finset (Party ρ)} {U : PieceSet ρ} (sub : C ⊆ U.1) : #C < ρ.T := by
  have := card_le_card sub
  have := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  have := U.2; omega
theorem honest_le (row : Γ.ρ ∈ rows) (C : Finset (Party Γ.ρ)) : honest C ≤ 25 :=
  (min_le_right ..).trans ((Nat.sub_le ..).trans ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ row))
theorem calls_le {n : Numbers} (h : n.extracted.realized.AtCaps) :
    n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa ≤ n.total + 2 ^ 22 * n.Qa := by
  have := Nat.mul_le_mul_right n.Qa (show 64 * (n.L + 1) + 2 ≤ 2 ^ 22 + 2 ^ 18 by have : n.L ≤ 2 ^ 16 := h.counts.2.2.2.1; omega)
  simp only [Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
theorem redrawn_mono (N : ℕ) (ε d : ℝ) {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) : redrawn N ε 16384 d x ≤ redrawn N ε 16384 d y := by
  unfold redrawn; gcongr
theorem price_nonneg (e : ℝ) : 0 ≤ price e := by unfold price; positivity

/-! ## The written setting -/
theorem finer : (2 : ℝ) ^ (-44.4 : ℝ) ≤ 2⁻¹ ^ 44 := by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem code_meets (h : CodeMeets) {Δ : Dealer ρ} (sized : Δ.OnRows) {reciprocal root} (start : Starts reciprocal root) {e : ℝ}
    (l : 2 ^ (-44.4 : ℝ) ≤ e) : (Δ.code reciprocal root).Meets e := fun t _ =>
  let m := h _ (sized t) _ _ start
  ⟨m.direction, m.radius, m.base, fun x κ p => (m.keyed x κ p).imp fun _ k => ⟨k.1, fun z ω s hs u g =>
    ⟨fun n hn r => ⟨((k.2 z ω s hs u g).1 n hn r).1, ((k.2 z ω s hs u g).1 n hn r).2.trans (pow_le_pow_left₀ (by positivity) l 2)⟩, (k.2 z ω s hs u g).2⟩⟩⟩
theorem one_le_rate {p : PMF (Deal ρ)} {s : Set (Deal ρ)} {R : ℝ} (e : (p.toOuterMeasure s).toReal * R = 1) : 1 ≤ R := by
  generalize hx : (p.toOuterMeasure s).toReal = x at e
  have le : x ≤ 1 := by
    rw [← hx]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)
  have ge : 0 ≤ x := hx ▸ ENNReal.toReal_nonneg
  by_contra! c
  obtain rfl : x = 1 := le.antisymm (by nlinarith)
  linarith
/-- The setting of a list meets the premises, at the rate of its own check. -/
theorem specified (hL : Centred.ListSound) (hH : Heavy.Specifies) (row : ρ ∈ rows) (L : Listing ρ) (cut) {R : ℝ} {Qa Qs q qM : ℕ}
    (rate : ((deal ρ).toOuterMeasure {d | (L.dealer cut).pass d}).toReal * R = 1) (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64)
    (cap : (Numbers.proved R Qa Qs q qM).total ≤ 2 ^ 180) : (L.setting cut).Specified (.proved R Qa Qs q qM) := by
  obtain ⟨sized, checks, -⟩ := hL ρ row L cut
  refine hH ρ row _ _ _ _ le_rfl sized ⟨fun d p S r c l i hi => checks r _ (p S r c l i hi), rate⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, a, s, ?_, ?_, ?_, one_le_rate rate⟩ le_rfl
  · show 57000 ≤ 2 ^ 16 - 2; norm_num
  · show 2 ^ 16 - 2 ≤ 2 ^ 16; norm_num
  · simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls] at cap ⊢; omega

/-! ## Figures -/
theorem root_eq {x : ℝ} {n k : ℕ} (e : x * n = k) : ((2 : ℝ) ^ x) ^ n = 2 ^ k := by rw [← rpow_natCast, ← rpow_mul zero_le_two, e, rpow_natCast]
theorem root_le {x y : ℝ} (n k : ℕ) (hn : n ≠ 0) (hy : 0 ≤ y) (e : x * n = k) (h : 2 ^ k ≤ y ^ n) : (2 : ℝ) ^ x ≤ y :=
  le_of_pow_le_pow_left₀ hn hy (root_eq e ▸ h)
theorem le_root {x y : ℝ} (n k : ℕ) (hn : n ≠ 0) (e : x * n = k) (h : y ^ n ≤ 2 ^ k) : y ≤ (2 : ℝ) ^ x :=
  le_of_pow_le_pow_left₀ hn (by positivity) (root_eq e ▸ h)
theorem power_le {z : ℝ} (h : 2⁻¹ ^ 192 ≤ z) : z ^ (1 - 1 / 16384 : ℝ) ≤ z * 1.008157 := by
  have p : 0 < z := lt_of_lt_of_le (by positivity) h
  rw [rpow_sub p, rpow_one, div_eq_mul_inv, ← rpow_neg p.le]
  refine mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)).trans ?_) p.le
  rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two]
  exact root_le 256 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem price_le : price (2 ^ (-44.4 : ℝ)) ≤ 0.53017 * 2⁻¹ ^ 80 := by
  have split (x : ℝ) (k : ℕ) : (2 : ℝ) ^ (x - k) = 2 ^ x * 2⁻¹ ^ k := by rw [rpow_sub two_pos, rpow_natCast, inv_pow, div_eq_mul_inv]
  have a := root_le (x := 0.6) (y := 1.515717) 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a' := root_le (x := 0.65) (y := 1.569169) 20 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := root_le (x := 0.47) (y := 1.38511) 100 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [price, show (-47.35 : ℝ) = 0.65 - (48 : ℕ) by norm_num, show (-81.53 : ℝ) = 0.47 - (82 : ℕ) by norm_num,
    show (-44.4 : ℝ) = 0.6 - (45 : ℕ) by norm_num, split, split, split]
  exact le_trans (b := 1.004 * 64 * (1.515717 * 2⁻¹ ^ 45 + 1.569169 * 2⁻¹ ^ 48) ^ 2 + 1.38511 * 2⁻¹ ^ 82) (by gcongr) (by norm_num)
theorem exp_le {N : ℕ} (h : N ≤ 2 ^ 72 * 25) : exp (N * price (2 ^ (-44.4 : ℝ))) ≤ 1.05315 := by
  have h : (N : ℝ) ≤ 2 ^ 72 * 25 := by exact_mod_cast h
  refine (exp_le_exp.2 ((mul_le_mul h price_le (price_nonneg _) (by positivity)).trans (by norm_num : _ ≤ (0.051775 : ℝ)))).trans ?_
  have := (abs_le.1 (Real.exp_bound (x := 0.051775) (by norm_num [abs_of_pos]) (n := 3) (by norm_num))).2
  simp only [sum_range_succ, range_zero, sum_empty, abs_of_pos (show (0 : ℝ) < 0.051775 by norm_num)] at this
  norm_num [Nat.factorial] at this ⊢
  linarith
/-- The bound with the programs of the code, at the caps. -/
theorem redrawn_le {n : Numbers} {h Qr : ℕ} (x : ℝ) (few : h ≤ 25) (tot : n.total ≤ 2 ^ 128) (qa : n.Qa ≤ 2 ^ 72) (qr : Qr ≤ 2 ^ 64) (one : 1 ≤ n.R)
    (spill : n.spill = 2⁻¹ ^ 272) : redrawn (n.Qa * h) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.4 : ℝ))) (n.inPrint Qr x) ≤
      0.72 / 2 ^ 63 + 1.4108 * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) := by
  have N := Nat.mul_le_mul qa few
  have f := exp_le N
  replace N : ((n.Qa * h : ℕ) : ℝ) ≤ 2 ^ 72 * 25 := by exact_mod_cast N
  replace tot : (n.total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  replace qa : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast qa
  replace qr : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast qr
  have a := le_root (x := 191.8) (y := 1.74 * 2 ^ 191) 5 959 (by norm_num) (by norm_num) (by
    rw [mul_pow, ← pow_mul, show 959 = 4 + 191 * 5 from rfl, pow_add]; gcongr; norm_num)
  have b := le_root (x := 130.7) (y := 1.62 * 2 ^ 130) 10 1307 (by norm_num) (by norm_num) (by
    rw [mul_pow, ← pow_mul, show 1307 = 7 + 130 * 10 from rfl, pow_add]; gcongr; norm_num)
  have c := root_le (x := 0.41) (y := 1.32869) 100 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 : 1 ≤ (2 : ℝ) ^ (0.41 : ℝ) := one_le_rpow one_le_two (by norm_num)
  have s : (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 : ℝ) ≤ 0.66 / 2 ^ 63 :=
    le_trans (b := 2 ^ 128 / (1.74 * 2 ^ 191) + 2 ^ 64 / (1.62 * 2 ^ 130) + 2 ^ 72 / 2 ^ 165) (by gcongr) (by norm_num)
  have s0 : (0 : ℝ) ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 := by positivity
  have inner : x + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ x + 2⁻¹ ^ 199 := by
    rw [spill, add_assoc]
    exact add_le_add_right (le_trans (b := 2 ^ 72 * 2⁻¹ ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513) (by gcongr) (by norm_num)) _
  have y := max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner
  have y0 := le_max_left ((2 : ℝ)⁻¹ ^ 192) (x + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
  have p : (0 : ℝ) < 2⁻¹ ^ 192 := by positivity
  unfold redrawn Numbers.inPrint
  generalize max _ (x + n.Qa * n.spill + _) = v at *
  generalize max _ (x + _) = w at *
  generalize (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 : ℝ) = t at *
  have v0 : 0 ≤ v := p.le.trans y0
  have low : 2⁻¹ ^ 192 ≤ t + 2 ^ (0.41 : ℝ) * n.R * v :=
    le_add_of_nonneg_of_le s0 (y0.trans (le_mul_of_one_le_left v0 (one_le_mul_of_one_le_of_one_le c1 one)))
  have R0 := zero_le_one.trans one
  have top : exp ((n.Qa * h : ℕ) * price (2 ^ (-44.4 : ℝ))) * (t + 2 ^ (0.41 : ℝ) * n.R * v) ^ (1 - 1 / 16384 : ℝ) ≤
      1.05315 * ((0.66 / 2 ^ 63 + 1.32869 * n.R * w) * 1.008157) :=
    mul_le_mul f ((power_le low).trans (by gcongr)) (rpow_nonneg (p.le.trans low) _) (by norm_num)
  have small : (2⁻¹ ^ 290 + (n.Qa * h : ℕ) * 2⁻¹ ^ 209 : ℝ) ≤ 0.001 / 2 ^ 63 :=
    le_trans (b := 2⁻¹ ^ 290 + 2 ^ 72 * 25 * 2⁻¹ ^ 209) (by gcongr) (by norm_num)
  have Rw : 0 ≤ n.R * w := mul_nonneg R0 (v0.trans y)
  refine (add_le_add small top).trans ?_
  simp only [mul_assoc] at Rw ⊢
  generalize n.R * w = u at *
  norm_num
  linarith
theorem factor_le : (1 + 2⁻¹ ^ 53) * 1.4108 ≤ (2 : ℝ) ^ (0.5 : ℝ) :=
  le_trans (by norm_num) (le_root (y := 1.4109) 2 1 (by norm_num) (by norm_num) (by norm_num))
theorem nameLoss_le {n : Numbers} (tot : n.unnamed.total ≤ 2 ^ 128) : Named.nameLoss n ≤ 1 / 2 ^ 256 := by
  have : n.q + 2 * n.qM ≤ 2 ^ 128 := le_trans (by simp only [Numbers.unnamed, Numbers.total]; omega) tot
  have : (n.q + 2 * n.qM : ℝ) ≤ 2 ^ 128 := by exact_mod_cast this
  exact le_trans (b := (2 ^ 128) ^ 2 / 2 ^ 512) (by unfold Named.nameLoss; gcongr) (by norm_num)

end Glaze.Game.Joins
