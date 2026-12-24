import Graupel.Witness.Builds.Halves
import Graupel.Witness.Builds.RoundingLaw
import Graupel.Witness.Builds.Run
import Graupel.Witness.Correct
open Graupel.Proof
/-! # Graupel: the claims on builds that round in another way -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Graupel.Control Graupel.Live
open Graupel.Proof.Two.Actual (within_red norm_le symm_eq q6_eq join_up)
set_option maxRecDepth 100000
variable {E : Evaluator} {κ : Keys}

theorem within_mono {n : ℕ} {x : Fin n → ZQ} {a b : ℝ} (h : Within x 0 a) (pos : 0 ≤ a) (le : a ≤ b) : Within x 0 b :=
  let ⟨e, he, u⟩ := h; ⟨e, he.trans (pow_le_pow_left₀ pos le 2), u⟩
theorem within_sub {n : ℕ} {x y : Fin n → ZQ} {a b : ℝ} (h : Within x 0 a) (h' : Within y 0 b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    Within (x - y) 0 (a + b) := by
  obtain ⟨e, he, u⟩ := h'
  have neg : Within (-y) 0 b := ⟨-e, by simpa using he, fun i => by
    have := u i
    simp only [EqModOne, Pi.zero_apply, zero_add, Pi.neg_apply, map_neg, AddCircle.coe_neg] at this ⊢
    rw [this]⟩
  simpa only [add_zero, ← sub_eq_add_neg] using Two.Up.Sums.within_add h neg a0 b0
/-- The opening key is ternary, and the errors of the lock's rows are short. -/
def Brief (κ : Keys) : Prop :=
  (∀ i, |κ.ok i| ≤ 1) ∧ ∀ r, ∑ i, Two.Rows.locks (Two.Up.Held.error κ.below κ.below.table) r i ^ 2 ≤ 42200 ^ 2
theorem brief_rare : keyGenDist.toOuterMeasure {κ | ¬ Brief κ} ≤ .ofReal (2 ^ (-1248 : ℝ)) := by
  have b := Two.Actual.sizes _ _ _ inClear.host 1 1 ∅ (rosters inClear 1 1 ∅) rfl
  rw [← keyGenLaw_below, chance, PMF.toOuterMeasure_map_apply] at b
  refine le_trans (PMF.toOuterMeasure_mono _ fun κ m (good : (rosters inClear 1 1 ∅).Short κ.below κ.below.table) =>
    m.1 ⟨?_, good.2⟩) b
  exact law_sure Oracle.dist (fun _ => sure_short) κ (Out.law_random Oracle.dist keyGen ▸ m.2)
theorem holds (κ : Keys) (k : Fin 5) : Two.Rows.Holds κ.ok (fun _ => lockInRows (κ.g k)) κ.table.bodiesOk κ.table.halvesOk k
    fun j => Two.Rows.locks (Two.Up.Held.error κ.below κ.below.table) ⟨4 * k + j, by omega⟩ := fun j => by
  have := (Two.Rows.payloads_held engine κ.below.x κ.below.k κ.below.x').1 k ⟨j / 2, by omega⟩ ⟨j % 2, by omega⟩
  rw [show (⟨4 * k + 2 * (j / 2) + j % 2, by omega⟩ : Fin 20) = ⟨4 * k + j, by omega⟩ from Fin.ext (by dsimp only; omega)] at this
  exact join_up this (Two.Rows.cut8_centred ((Two.Up.Held.error κ.below κ.below.table).2.2.2 ⟨4 * k + j, by omega⟩))
theorem near_of {a b : Vec 60 ZQ} {D : Coefficients} {ct : Ciphertext} {cap : ℝ} (h : ∃ u, Bind.norm u ≤ cap * Q ∧
      Two.Rows.ring a + Two.Rows.ring b * ringElement κ.ok = ringElement D * Two.Rows.ring (coefficients ct.1) +
        ringElement D * (Two.Rows.ring (coefficients ct.2) * ringElement κ.ok) + ringElement u) :
    Within (coefficients (phase κ.ok (coefficients.symm a, coefficients.symm b) - ringElement D * phase κ.ok ct)) 0 cap := by
  obtain ⟨u, small, law⟩ := h
  have back (x : RQ) : Two.Rows.ring (coefficients x) = x := (symm_eq _).symm.trans (coefficients.symm_apply_apply x)
  rw [back, back] at law
  rw [show phase κ.ok (coefficients.symm a, coefficients.symm b) - ringElement D * phase κ.ok ct = ringElement u by
    simp only [phase, symm_eq]; linear_combination law]
  exact within_red (small.trans_eq (congrArg _ q6_eq.symm))
theorem exact_near (h : Brief κ) (j ct) : Within (coefficients (phase κ.ok (κ.table.timesLockSecret j ct) -
    ringElement (lockInRows (κ.g j)) * phase κ.ok ct)) 0 (2 ^ (-110.09 : ℝ)) :=
  near_of (Two.Rows.switch_law h.1 (fun _ => norm_le (b := 42200) (h.2 _)) (holds κ j) (coefficients ct.1, coefficients ct.2))
theorem rough_near (h : Brief κ) (j ct) : Within (coefficients (phase κ.ok (roughProduct κ.table j ct) -
    ringElement (lockInRows (κ.g j)) * phase κ.ok ct)) 0 (2 ^ (-109 : ℝ)) :=
  near_of (Two.Rows.rough_law h.1 (fun _ => norm_le (b := 42200) (h.2 _)) (holds κ j) (coefficients ct.1, coefficients ct.2))
theorem two_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem near : Near := fun E δ runs pos far => by
  refine (MeasureTheory.measure_mono fun κ bad => ?_).trans ((MeasureTheory.measure_union_le _ _).trans
    ((add_le_add ((MeasureTheory.measure_union_le _ _).trans (add_le_add Evaluator.fine_rare brief_rare)) far).trans_eq ?_))
  · by_contra no
    obtain ⟨no, mul⟩ := not_or.1 no
    obtain ⟨zero, brief⟩ := not_or.1 no
    have kept i := Evaluator.promises (runs i) (not_not.1 zero)
    refine bad ⟨(kept 0).cert, fun α k c i hp hc => ?_, fun α k c v' i j _ _ => ?_⟩
    · have := (kept i).const α k c hp hc
      rw [← q6] at this
      exact this
    generalize E.lockInput i κ.table (E.eval κ.table α) k c v' j = ct
    have := within_sub (not_not.1 mul i j ct) (exact_near (not_not.1 brief) j ct) (by positivity) (by positivity)
    rw [← map_sub, sub_sub_sub_cancel_right] at this
    refine within_mono this (by positivity) ((add_le_add le_rfl (two_le (b := -108) (by norm_num))).trans_eq ?_)
    rw [← two_mul, show (-107 : ℝ) = 1 + -108 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  · rw [ENNReal.ofReal_add (by positivity) pos, ENNReal.ofReal_add (by positivity) (by positivity)]
theorem rough_holds : Rough := fun E D => by
  refine le_trans (MeasureTheory.measure_mono fun κ bad (brief : Brief κ) => bad fun i j ct => ?_) brief_rare
  rw [show (rough E D).switch i = if i ∈ D then roughProduct else Table.timesLockSecret from rfl]
  split_ifs
  exacts [rough_near brief j ct, within_mono (exact_near brief j ct) (by positivity) (two_le (by norm_num))]
theorem mixed : Mixed := fun E D runs => by
  have := near (rough E D) (2 ^ (-1248 : ℝ)) (fun i => let ⟨v, a, C, b, f, w⟩ := runs i; ⟨v, a, C, b, f, w⟩) (by positivity)
    (le_trans (MeasureTheory.measure_mono fun κ bad (good : Multiplies (rough E D) (2 ^ (-109 : ℝ)) κ) => bad fun i j ct =>
      within_mono (good i j ct) (by positivity) (two_le (by norm_num))) (rough_holds E D))
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have small := two_le (a := -1248) (b := -130.91 + -10) (by norm_num)
  have step : (1.002 : ℝ) ≤ 2 ^ (0.01 : ℝ) := by
    have := Real.add_one_le_exp (Real.log 2 * 0.01)
    rw [Real.rpow_def_of_pos two_pos]
    linarith [Real.log_two_gt_d9]
  rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 by
    rw [Real.rpow_neg zero_le_two, show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]; norm_num] at small
  rw [show (-130.9 : ℝ) = -130.91 + 0.01 by norm_num, Real.rpow_add two_pos]
  have pos : (0 : ℝ) < 2 ^ (-130.91 : ℝ) := by positivity
  nlinarith
theorem other : Other := by
  obtain ⟨κ, -⟩ := keyGenDist.support_nonempty
  let side (r : Fin 20) : LockRing := if r = 0 then (lockSpecial : ℤ) else 0
  let c : Vec 60 ZQ := fun _ => -1
  refine ⟨{ κ.table with halvesOk := (κ.table.halvesOk.1, κ.table.halvesOk.2.1, κ.table.halvesOk.2.2.1, side) }, 0,
    (coefficients.symm c, 0), fun e => ?_⟩
  have one (d : Fin 4 → Coefficients) : ∑ j : Fin 4, LockRing.element (d j) * side ⟨4 * (0 : Fin 5) + j, by omega⟩ =
      LockRing.element ((lockSpecial : ℤ) • d 0) := by
    rw [Fin.sum_univ_four, Two.Rows.cut8_smul, mul_comm ((lockSpecial : ℤ) : LockRing)]
    simp [side]
  simp only [roughProduct, Table.timesLockSecret, gswProduct, plainGather, gswGather, one, symm_eq, Two.Rows.ring_floor,
    Two.Rows.ring_down] at e
  have := (ringElement_eq_iff ..).1 e 0
  simp only [Two.Rows.floored, Two.Rows.quot, lowSpecial, Two.Rows.centred_cut8, ← symm_eq, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, plainDigit, gswDigit, c, Fin.val_zero, Nat.zero_div, if_true] at this
  exact absurd this (by decide +kernel)
def wide : Coefficients := Pi.single 0 (2 ^ 165)
def offBy (E : Evaluator) : Evaluator := { E with switch := fun i T j ct => E.switch i T j ct + (ringElement wide, 0) }
theorem far : Far := by
  obtain ⟨E, ⟨value, agree, C, bounds, fits, follows⟩, alike, passes, -⟩ := Evaluator.met
  refine ⟨offBy E, fun i => ⟨value, fun T b k c g => (agree T b k c g).trans (by rw [← alike.value i]; rfl), C, bounds, fits,
    by have := alike.reject i; dsimp only [offBy]; rw [this]; exact follows⟩, passes, fun κ h => ?_⟩
  obtain ⟨α, p⟩ := passes κ.table
  have w := h.product α 0 _ 0 0 0 p Sign.cok_chal
  dsimp only at w
  generalize (offBy E).lockInput 0 κ.table ((offBy E).eval κ.table α) 0 _ 0 0 = ct at w
  have e : (offBy E).switch 0 κ.table 0 ct = κ.table.timesLockSecret 0 ct + (ringElement wide, 0) := by rw [← alike.switch 0]; rfl
  rw [e] at w
  generalize κ.table.timesLockSecret 0 ct = y at w
  rw [show phase κ.ok (y + (ringElement wide, 0)) - phase κ.ok y = ringElement wide by
    simp only [phase, Prod.fst_add, Prod.snd_add]; ring, Actual.coef_red] at w
  obtain ⟨d, small, aim⟩ := Actual.Wit.Within.«at» w (by positivity) 0
  have v : ((wide 0 : ℤ) : ZQ).val = 2 ^ 165 := by
    simp only [wide, Pi.single_eq_same]
    decide +kernel
  obtain ⟨z, hz⟩ := (Up.aims_val ((wide 0 : ℤ) : ZQ)).differ aim
  rw [v, Pi.zero_apply, zero_add] at hz
  have tiny : (2 : ℝ) ^ (-107 : ℝ) ≤ 1 / 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-107 : ℝ) ≤ -3 by norm_num)).trans_eq ?_
    rw [Real.rpow_neg zero_le_two, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have lo : (1 / 5 : ℝ) ≤ ((2 ^ 165 : ℕ) : ℝ) / realQ := by norm_num [realQ]
  have hi : ((2 ^ 165 : ℕ) : ℝ) / realQ ≤ 1 / 2 := by norm_num [realQ]
  rw [abs_le] at small
  rw [hz] at lo hi
  generalize (2 : ℝ) ^ (-107 : ℝ) = t at small tiny
  clear hz w aim
  have a : (0 : ℝ) < z := by linarith [small.2]
  have b : (z : ℝ) < 1 := by linarith [small.1]
  have a' : 0 < z := by exact_mod_cast a
  have b' : z < 1 := by exact_mod_cast b
  omega
theorem holds_junk {ok ct r cap B} (h : HoldsConstant (phase ok ct) r cap B) (i : Party) :
    HoldsConstant (phase ok (ct + if i = 1 then (junk (Pi.single 0 1), 0) else 0)) r cap B := by
  split_ifs
  · obtain ⟨v, J, e, eq, rest⟩ := h
    refine ⟨v, J + Pi.single 0 1, e, ?_, rest⟩
    rw [Noise.Walk.junk_add, show phase ok (ct + (junk (Pi.single 0 1), 0)) = phase ok ct + junk (Pi.single 0 1) by
      simp only [phase, Prod.fst_add, Prod.snd_add]; ring, eq]
    ring
  · rwa [add_zero]
theorem junk_ne : junk (Pi.single 0 1) ≠ 0 := fun e => by
  have x : junk (Pi.single 0 1) = Ideal.Quotient.mk _ (RingOk.X ^ 16) := by
    rw [junk, Finset.sum_eq_single 0 (fun n _ ne => by rw [Pi.single_eq_of_ne ne, zero_smul]) (by simp)]; simp
  have one : (1 : RQ) = 0 := by
    have := congrArg (· ^ 16) (x.symm.trans e)
    rw [← map_pow, ← pow_mul, show RingOk.X ^ (16 * 16) = -1 from RingOk.X_half, map_neg, map_one, zero_pow (by decide)] at this
    exact neg_eq_zero.1 this
  have := Actual.coef_one
  rw [one, map_zero] at this
  exact absurd this (by decide +kernel)
theorem junked_holds : Junked := fun E ε alike right => by
  refine ⟨le_trans (MeasureTheory.measure_mono fun κ bad (h : E.Right κ) => bad ⟨h.nonce, fun α k c i p g =>
    ⟨holds_junk (h.test α k c i p g).1 i, fun j => holds_junk ((h.test α k c i p g).2 j) i⟩, fun _ _ _ _ _ _ _ _ => alike.product ..⟩) right,
    fun T b k c e => junk_ne ?_⟩
  have := congrArg Prod.fst e
  simpa [junked, alike.value] using this
theorem rounding : Rounding := ⟨near, rough_holds, mixed, other, far, junked_holds, halves⟩
end Graupel.Builds
