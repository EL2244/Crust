import MoulinCores.Proof.Tests.One
import MoulinTables.Proof.Tests.Total

/-! # One test: the far end and the moment -/
noncomputable section
namespace MoulinTables
open Common Classical
open MoulinCores (Chal bits)
open MoulinCores.Tests (bits_pos bits_le le_bits bits_anti tsum_mean tsum_shift between_mass scaled_term)
open scoped ENNReal

namespace Tests
variable (F : Form) (s : Pair) (r : F.Cover) (φ : F.Face) (c : Chal) (D : F.M) (v : Moves)
/-- The far end. -/
def Far (ν x : Pair) : Prop := logRatio F.row ν x < -F.row.farEnd F.widest
variable {F s r φ c D}
theorem mean_trueTest (one : ∀ x, F.chance s x r φ c D ≤ 1) (g : Prop × Option Pair → ℝ≥0∞) :
    mean (trueTest F s r φ c D v) g = mean F.row.table fun x =>
      F.chance s x r φ c D * mean (smoothed F.row v.offset x) (fun z => g (Far F (shift c s) x, some (z + shift c s))) +
        (1 - F.chance s x r φ c D) * g (Far F (shift c s) x, none) := by
  simp only [trueTest, bind, mean_bind, mean_biased, min_eq_left (one _), if_true, PMF.monad_map_eq_map, mean_map,
    Bool.false_eq_true, if_false]
  exact congrArg _ (funext fun x => congrArg (_ + _ * ·) (mean_pure ..))
theorem trueTest_far (one : ∀ x, F.chance s x r φ c D ≤ 1) :
    (trueTest F s r φ c D v).toOuterMeasure {y | y.1} = F.row.table.toOuterMeasure {x | Far F (shift c s) x} := by
  rw [← mean_ind, ← mean_ind, mean_trueTest v one]
  refine congrArg _ (funext fun x => ?_)
  dsimp only
  rw [mean_const, ← add_mul, add_tsub_cancel_of_le (one x), one_mul]
theorem trueTest_some (one : ∀ x, F.chance s x r φ c D ≤ 1) (z : Pair) : trueTest F s r φ c D v (False, some z) = mean F.row.table fun x =>
    F.chance s x r φ c D * ind (¬ Far F (shift c s) x) * smoothed F.row v.offset x (z - shift c s) := by
  rw [← mean_ind_eq, mean_trueTest v one]
  refine congrArg _ (funext fun x => ?_)
  rw [ind_neg (p := (_, none) = _) (by simp), mul_zero, add_zero, mul_assoc, ← mean_ind_eq, ← mean_mul _ (ind _)]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  rw [← ind_and]
  exact ind_congr (by simp [eq_sub_iff_add_eq])
/-- The far end, a refusal and the passes have the total mass 1. -/
theorem total {β : Type} (T : PMF (Prop × Option β)) : T.toOuterMeasure {y | y.1} + T (False, none) + ∑' z, T (False, some z) = 1 := by
  rw [add_assoc, ← tsum_option fun y => T (False, y), ← mean_ind_add_not T fun y => y.1, mean_ind]
  congr 1
  rw [mean, ENNReal.tsum_prod', tsum_eq_single False fun b hb => ?_]
  · simp [ind]
  · have : b := by by_contra h; exact hb (eq_false h)
    simp [ind, this]
theorem mean_coinTest (g : Option Pair → ℝ≥0∞) (p1 : ENNReal.ofReal (F.rate r φ c D) ≤ 1) :
    mean (coinTest F r φ c D v) g = .ofReal (F.rate r φ c D) * mean F.row.table (fun x => mean (smoothed F.row v.offset x) fun z => g (some z)) +
      (1 - .ofReal (F.rate r φ c D)) * g none := by
  simp only [coinTest, bind, mean_bind, mean_biased, min_eq_left p1, if_true, PMF.monad_map_eq_map, mean_map, Bool.false_eq_true, if_false]
  exact congrArg (_ + _ * ·) (mean_pure ..)
theorem coinTest_none (p1 : ENNReal.ofReal (F.rate r φ c D) ≤ 1) : coinTest F r φ c D v none = 1 - .ofReal (F.rate r φ c D) := by
  rw [← mean_ind_eq, mean_coinTest v _ p1]
  simp [ind, mean_const]
theorem coinTest_some (p1 : ENNReal.ofReal (F.rate r φ c D) ≤ 1) (z : Pair) :
    coinTest F r φ c D v (some z) = .ofReal (F.rate r φ c D) * plainMass F.row v.offset z := by
  rw [← mean_ind_eq, mean_coinTest v _ p1, ind_neg (by simp), mul_zero, add_zero, plainMass]
  simp only [Option.some.injEq, mean_ind_eq]

variable (F) in
/-- The integrand of the lack. -/
def lackAt (ν x : Pair) : ℝ≥0∞ :=
  .ofReal (Real.exp (logRatio F.row ν x) - Real.exp (F.row.level - bits 14)) +
    if -F.row.farEnd F.widest ≤ logRatio F.row ν x ∧ logRatio F.row ν x ≤ F.row.topEnd then 0 else .ofReal (Real.exp (logRatio F.row ν x))
/-- Lemma 5, in the form that the moment reads. -/
theorem pass_between (ok : F.Ok) (fit : Fit c) (short : ShortShift (shift c s)) (s₁ : F.Small₁ r c) (s₂ : F.Small₂ φ) (x : Pair) :
    let p := F.rate r φ c D; let θ := logRatio F.row (shift c s) x; let ε := bits F.row.testBits
    let b := F.chance s x r φ c D * ind (¬ Far F (shift c s) x)
    b ≤ .ofReal (1 + ε) * (.ofReal p * .ofReal (Real.exp θ)) ∧
      .ofReal (1 - ε) * (.ofReal p * .ofReal (Real.exp θ)) ≤ b + .ofReal p * lackAt F (shift c s) x := by
  intro p θ ε b
  obtain ⟨one, ⟨lo, -⟩, rest⟩ := ok.verdict s x r φ c D fit short s₁ s₂
  have p0 : 0 < p := (Real.exp_pos _).trans_le lo
  have e0 : 0 < ε := bits_pos _
  have e1 : ε ≤ 1 := (test_le _).trans (by norm_num)
  have bt : F.chance s x r φ c D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top one
  have et := Real.exp_pos θ
  have whole (out : ¬ (-F.row.farEnd F.widest ≤ θ ∧ θ ≤ F.row.topEnd)) (y : ℝ≥0∞) :
      ENNReal.ofReal ((1 - ε) * (p * Real.exp θ)) ≤ y + .ofReal p * lackAt F (shift c s) x := by
    simp only [lackAt]
    rw [if_neg out, mul_add, ← ENNReal.ofReal_mul p0.le (q := Real.exp θ), ← add_assoc]
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (by linarith))).trans le_add_self
  rw [← ENNReal.ofReal_mul p0.le, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  by_cases far : Far F (shift c s) x
  · refine ⟨?_, whole (fun h => not_le.2 far h.1) _⟩
    simp only [b, ind_neg (not_not.2 far), mul_zero, zero_le]
  obtain ⟨up, low, top⟩ := rest (not_lt.1 far)
  simp only [b, ind_pos far, mul_one]
  refine ⟨(ENNReal.le_ofReal_iff_toReal_le bt (by positivity)).2 (up.trans_eq (mul_comm ..)), ?_⟩
  by_cases h15 : θ ≤ F.row.level - bits 15
  · refine le_trans ?_ le_self_add
    exact ENNReal.ofReal_le_of_le_toReal ((mul_comm ..).trans_le (low h15))
  by_cases hi : θ ≤ F.row.topEnd
  · have lo' : p * Real.exp (F.row.level - bits 14) * (1 - ε) ≤ _ := top (not_le.1 h15).le hi
    have m0 : 0 ≤ Real.exp θ - Real.exp (F.row.level - bits 14) := by
      have := bits_anti (show (14 : ℝ) ≤ 15 by norm_num)
      exact sub_nonneg.2 (Real.exp_le_exp.2 (by linarith [not_le.1 h15]))
    rw [← ENNReal.ofReal_toReal bt]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right le_self_add _) _)
    rw [← ENNReal.ofReal_mul p0.le, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg e0.le (mul_nonneg p0.le m0)
    nlinarith
  · exact whole (fun h => hi h.2) _
/-- The moment from bounds on masses: `t` is the tilted mass, `g` the plain one and `w` that of the lack. -/
theorem moment {β : Type} (T : PMF (Prop × Option β)) (t g w : β → ℝ≥0∞) {α p p₀ ε N ξ : ℝ} (hα : α = 256) (p0 : 0 < p) (top : p ≤ p₀)
    (t1 : 1 / 2 ≤ p₀) (t2 : p₀ ≤ 0.93) (e0 : 0 < ε) (e39 : ε ≤ 1 / 2 ^ 39) (X0 : 0 ≤ ξ) (hX : ξ ≤ bits 59.4) (hN : |N - 1| ≤ bits 52)
    (sumT : ∑' z, t z = .ofReal N) (sumG : ∑' z, g z = 1) (hl : ∑' z, w z ≤ .ofReal (bits 68.1))
    (far : T.toOuterMeasure {y | y.1} ≤ .ofReal (bits 160)) (M : ∑' z, t z ^ α / g z ^ (α - 1) ≤ .ofReal (1 + α * (N - 1) + ξ))
    (up : ∀ z, T (False, some z) ≤ .ofReal (1 + ε) * (.ofReal p * t z))
    (dn : ∀ z, .ofReal (1 - ε) * (.ofReal p * t z) ≤ T (False, some z) + .ofReal p * w z) {W : ℝ}
    (hW : W = 1 + 256 * (1.005 * p₀ * (2 * ξ / 256 + bits 68.1 + 256 * (ε + bits 52 + 2 * bits 68.1 + bits 100) ^ 2 * (1 + p₀ / (2 * (1 - p₀)))))) :
    T (False, none) ^ α / (1 - .ofReal p) ^ (α - 1) + ∑' z, T (False, some z) ^ α / (.ofReal p * g z) ^ (α - 1) ≤ .ofReal W := by
  have total := total T
  have a1 : 1 < α := by rw [hα]; norm_num
  have a0 : 0 < α := by linarith
  have n52 : bits 52 ≤ 1 / 2 ^ 52 := bits_le 52 (by norm_num)
  have m0 : 0 ≤ 1 + α * (N - 1) + ξ := by rw [hα]; linarith [(abs_le.1 hN).1]
  have Npos : 0 < N := by linarith [(abs_le.1 hN).1]
  have e1 : 0 ≤ 1 - ε := by linarith
  have q0 : 0 < 1 - p := by linarith
  have f0 := bits_pos 160
  have l0 := bits_pos 68.1
  have P0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
  have each (z) := between_mass a1 e0.le (by linarith) (T.apply_ne_top (False, some z))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum z).trans_eq sumT)))
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := p)) (ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum z).trans_eq sumG)))
    (up z) (dn z)
  have all := ENNReal.tsum_le_tsum each
  have upS := ENNReal.tsum_le_tsum up
  have dnS := ENNReal.tsum_le_tsum dn
  simp only [scaled_term P0 ENNReal.ofReal_ne_top a1.le, ENNReal.tsum_add, ENNReal.tsum_mul_left, sumT, sumG, mul_one] at all upS dnS
  clear each up dn sumT sumG
  generalize (∑' z, T (False, some z) ^ α / (ENNReal.ofReal p * g z) ^ (α - 1)) = P at *
  generalize (∑' z, t z ^ α / g z ^ (α - 1)) = S at *
  generalize (∑' z, T (False, some z)) = A at *
  generalize T (False, none) = R at *
  generalize T.toOuterMeasure {y | y.1} = G at *
  generalize (∑' z, w z) = L at *
  have c0 : 0 ≤ (1 + ε) ^ α + (1 - ε) ^ α := add_nonneg (by positivity) (Real.rpow_nonneg e1 _)
  have all' := all.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_right (mul_le_mul_right M _) _) _) _) _)
  have At : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq total)
  have Rt : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_self.trans le_self_add).trans_eq total)
  have Ft : G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top far
  have Lt : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have Pt : P ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) ((le_self_add.trans le_self_add).trans all')
  lift A to NNReal using At
  lift R to NNReal using Rt
  lift G to NNReal using Ft
  lift L to NNReal using Lt
  lift P to NNReal using Pt
  simp only [← ENNReal.ofReal_coe_nnreal] at all' upS dnS total far hl ⊢
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p0.le, ENNReal.ofReal_rpow_of_nonneg R.coe_nonneg a0.le,
    ENNReal.ofReal_rpow_of_pos q0, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at all' upS dnS far hl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_eq_one] at total
  have l68 : bits 68.1 ≤ 1 / 2 ^ 68 := bits_le 68 (by norm_num)
  have l69 : 1 / 2 ^ 69 ≤ bits 68.1 := le_bits 69 (by norm_num)
  have f160 : bits 160 ≤ 1 / 2 ^ 160 := bits_le 160 (by norm_num)
  have b100 : bits 100 ≤ 1 / 2 ^ 100 := bits_le 100 (by norm_num)
  have n0 := bits_pos 52
  have k1 : ε + bits 52 + 2 * bits 68.1 ≤ ε + bits 52 + 2 * bits 68.1 + bits 100 := le_add_of_nonneg_right (bits_pos _).le
  have k2 : ε + bits 52 + 2 * bits 68.1 + bits 100 ≤ 1 / 2 ^ 38 := by linarith only [e39, n52, l68, b100]
  have k3 : ε * bits 52 ≤ bits 68.1 := (mul_le_mul e39 n52 n0.le (by norm_num)).trans (le_trans (by norm_num) l69)
  have k4 : 2 * bits 160 ≤ bits 68.1 := by linarith only [f160, l69]
  subst hα hW
  exact total_core p0 top t1 t2 e0.le n0.le l0.le X0 k1 k2 k3 k4 (hX.trans (bits_le 59 (by norm_num))) n52
    hN hl G.coe_nonneg far R.coe_nonneg total upS dnS all'
end Tests
open Tests

theorem oneTest (ht : TableBounds) : OneTest := by
  intro F s r φ c D v ok fit short s₁ s₂
  obtain ⟨hN, hM, hX, hl, hf⟩ := ht F.row (shift c s) F.widest short ok.wide
  have one (x) := (ok.verdict s x r φ c D fit short s₁ s₂).1
  obtain ⟨lo, top⟩ := (ok.verdict s 0 r φ c D fit short s₁ s₂).2.1
  have far := (trueTest_far v one).trans_le hf
  refine ⟨far, ?_⟩
  replace far := far.trans (ENNReal.ofReal_le_ofReal (show bits F.row.farBits ≤ bits 160 from
    Real.rpow_le_rpow_of_exponent_le one_le_two (by cases F.row <;> norm_num [Row.farBits])))
  have btw := pass_between (D := D) ok fit short s₁ s₂
  obtain ⟨t1, t2⟩ := rate_mem F.row
  have p0 : 0 < F.rate r φ c D := (Real.exp_pos _).trans_le lo
  have P1 : ENNReal.ofReal (F.rate r φ c D) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have Npos : 0 < tiltTotal F.row (shift c s) := by linarith only [(abs_le.1 hN).1, bits_le 1 (x := 52) (by norm_num)]
  have e : (255 : ℝ) = 256 - 1 := by norm_num
  rw [tsum_option, coinTest_none v P1, e]
  simp only [coinTest_some v P1]
  refine moment _ (tiltedMass F.row (shift c s) v.offset) _
    (fun z => mean F.row.table fun x => lackAt F (shift c s) x * smoothed F.row v.offset x (z - shift c s)) rfl p0 top t1 t2 (bits_pos _)
    (test_le _) (excess_nonneg _) hX hN ?_ ?_ (le_of_eq_of_le ?_ hl) far (e ▸ hM v.offset) (fun z => ?_) (fun z => ?_) rfl
  · simp only [tiltedMass, tsum_mean, ENNReal.tsum_mul_left, tsum_shift, mul_one]
    exact (ENNReal.ofReal_toReal fun h => Npos.ne' (by rw [tiltTotal, h]; rfl)).symm
  · simp only [plainMass, tsum_mean, PMF.tsum_coe, mean_const]
  · simp only [tsum_mean, ENNReal.tsum_mul_left, tsum_shift, mul_one, lack, lackAt]
  · rw [trueTest_some v one, tiltedMass, ← mean_mul, ← mean_mul]
    exact mean_mono _ fun x _ => (mul_le_mul_left (btw x).1 _).trans_eq (by ring)
  · rw [trueTest_some v one, tiltedMass, ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add]
    exact mean_mono _ fun x _ => le_of_eq_of_le (by ring)
      ((mul_le_mul_left (btw x).2 (smoothed F.row v.offset x (z - shift c s))).trans_eq (by ring))

end MoulinTables
