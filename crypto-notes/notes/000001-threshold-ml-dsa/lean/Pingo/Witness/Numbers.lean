import Pingo.Game.Numbers
import Pingo.Bound.Witness.Figures

/-! # Pingo: the bound in numbers at the caps, and controls

The counts at the caps meet the premises on each row. Controls show that the loss needs the bound on the lack, and how far the
figures are from the values at the caps. -/
set_option exponentiation.threshold 800
noncomputable section
namespace Pingo.Witness
open Real
open Common Coin JointTest Game
open Glaze.Proof (bits_eq_exp bits_lit bits_pow)
open Bound (Printed lines kappaSum)
open Bound.Proof (inv_range bits_up bits_low kappaSum_nonneg eps_eq)
open Scores (cutFactor cut figures)

/-- The counts at the caps. -/
def atCaps (h p : ℕ) : Budget :=
  { q := 2 ^ 128, m := 2 ^ 80, n := h * 2 ^ 62, w := 2 ^ 77, a := 2 ^ 72, s := p * 2 ^ 64, r := h * 2 ^ 64 }
/-- `Z` and `t` at the caps of a line. -/
def capZ (x : Row × Printed) : ℝ := 1 + (x.2.lack3 + 0.5) / 1000 / 2 ^ 72
def capTail (x : Row × Printed) : ℝ := 1 / 2 ^ 350 + x.1.f * 2 ^ (-169.9 : ℝ)

/-- The counts and figures at the caps meet the premises, on each line and for both sets of caps. -/
theorem capsMet (x : Row × Printed) (h p : ℕ) : (atCaps h p).Within x h p (capZ x) (capTail x) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    ⟨le_add_of_nonneg_right (by positivity), by simp only [atCaps, capZ]; push_cast; linarith⟩, by unfold capTail; positivity, le_rfl⟩

/-! ## The loss from below -/

lemma carried_ge (N : Budget) {ρ : Row} (ha : ρ.active ≤ 17) (t : ℝ) {Z α α' y z : ℝ} (a1 : 1 < α) (a2 : 1 < α') (y0 : 0 < y)
    (hz : exp z ≤ (Z * signerFactor ^ ρ.active) ^ N.a) :
    exp (N.masks ρ α + (z + 0.51 * α' * eps ^ 2 * N.r + log y * (1 - 1 / α')) * (1 - 1 / α)) ≤ N.carried ρ 1 Z t α α' (2 ^ 18) y := by
  have l : 1 ≤ loopFactor (figures ρ Z α' t) (2 ^ 18) ^ N.a := one_le_pow₀ (loop_range ρ Z α' t ha).1
  have g : y ≤ loopFactor (figures ρ Z α' t) (2 ^ 18) ^ N.a * 1 *
      (y + ((N.calls : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * N.acts + 4) ^ 2 / 2 ^ 513) := by
    rw [mul_one]; exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) l)
  have f := rpow_le_rpow y0.le g (inv_range a2).1
  rw [rpow_def_of_pos y0] at f
  rw [exp_add, exp_mul, exp_add, exp_add, ← moment_eq ρ Z t (show α' ≠ 0 by linarith)]
  have M : 0 ≤ (figures ρ Z α' t).M ^ ((N.r : ℝ) / α') := rpow_nonneg (exp_pos _).le _
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right hz M) f (exp_pos _).le
    (mul_nonneg ((exp_pos _).le.trans hz) M)) (inv_range a1).1) (exp_pos _).le

lemma tilt_ge (ρ : Row) {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    exp (z - 1 / 2 ^ 72 + ρ.active / 2 ^ 14) ≤ ((1 + z / 2 ^ 72) * signerFactor ^ ρ.active) ^ 2 ^ 72 := by
  have e : (ρ.active : ℝ) / 2 ^ 14 ≤ ((2 ^ 72 : ℕ) : ℝ) * (ρ.active * (1 / 2 ^ 86)) := by push_cast; linarith
  have a : exp (z - 1 / 2 ^ 72) ≤ (1 + z / 2 ^ 72) ^ 2 ^ 72 := Bound.Witness.exp_le_Z ρ z0 z1 le_rfl 0 0 0 0 0
  have k : exp (1 / 2 ^ 86) ≤ signerFactor := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by
    rw [signerFactor, cutFactor, cut, smoothFactor]; norm_num)
  have b := pow_le_pow_left₀ (pow_nonneg (exp_pos _).le _) (pow_le_pow_left₀ (exp_pos _).le k ρ.active) (2 ^ 72)
  rw [← exp_nat_mul, ← exp_nat_mul] at b
  rw [mul_pow, exp_add]
  exact mul_le_mul a (le_trans (exp_le_exp.2 e) b) (exp_pos _).le ((exp_pos _).le.trans a)

/-- Control: at `a (Z - 1) = 1` the loss passes 1.44 bits, on each row, at all orders and for each sum `y ≤ 1/4` of advantages. At
`y = 2⁻⁶⁴` the whole bound passes the figures of both sets of caps. -/
theorem lackNeeded : ∀ x ∈ lines, ∀ (h p : ℕ) (t α α' : ℝ), 0 ≤ t → 1 < α → 1 < α' →
    let N := atCaps h p; let Z : ℝ := 1 + 1 / 2 ^ 72
    N.a * (Z - 1) = 1 ∧ (∀ y, 0 < y → y ≤ 1 / 4 → 2 ^ (1.44 : ℝ) * y < N.carried x.1 1 Z t α α' (2 ^ 18) y) ∧
      2 ^ (-90.8 : ℝ) + 2 ^ (0.688 : ℝ) * (1 / 2 ^ 64) < N.bound x.1 1 Z t α α' (2 ^ 18) (1 / 2 ^ 64) := by
  intro x hx h p t α α' t0 a1 a2 N Z
  have key (y : ℝ) (y0 : 0 < y) (y1 : y ≤ 1 / 4) : 2 ^ (1.44 : ℝ) * y < N.carried x.1 1 Z t α α' (2 ^ 18) y := by
    have z : exp (1 - 1 / 2 ^ 72) ≤ (Z * signerFactor ^ x.1.active) ^ N.a :=
      le_trans (exp_le_exp.2 (le_add_of_nonneg_right (by positivity))) (tilt_ge x.1 zero_le_one le_rfl)
    refine lt_of_lt_of_le ?_ (carried_ge N (sizes x hx).2.1 t a1 a2 y0 z)
    have l : log y ≤ -2 * log 2 := by
      rw [log_le_iff_le_exp y0, ← bits_eq_exp, bits_lit]; linarith
    obtain ⟨i0, i1⟩ := inv_range a1
    obtain ⟨j0, j1⟩ := inv_range a2
    have c : 0 ≤ 0.51 * α' * eps ^ 2 * N.r := by have : 0 ≤ α' := by linarith
                                                 positivity
    have m := masks_nonneg N x.1 (show 0 ≤ α by linarith)
    rw [rpow_def_of_pos two_pos]
    conv_lhs => rw [← exp_log y0, ← exp_add]
    rw [exp_lt_exp]
    have := log_two_gt_d9; have := log_two_lt_d9
    generalize 1 - 1 / α = i at *
    generalize 1 - 1 / α' = j at *
    generalize 0.51 * α' * eps ^ 2 * N.r = c' at *
    have p1 : 0 ≤ (c' + -log y * (1 - j)) * i := mul_nonneg (add_nonneg c (mul_nonneg (by linarith) (by linarith))) i0
    have p2 : 0 ≤ (-log y - (1 - 1 / 2 ^ 72)) * (1 - i) := mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨by simp only [N, Z, atCaps]; norm_num, key, lt_of_lt_of_le (lt_of_le_of_lt ?_ (key _ (by positivity) (by norm_num)))
    (twoParts N _ _ _ _ _ _ _ _ zero_le_one (by positivity) t0 a1 (by positivity)).2.1⟩
  have a : (2 : ℝ) ^ (-90.8 : ℝ) ≤ 1 / 2 ^ 90 := Bound.Proof.bits_floor 90 (by norm_num)
  have b : (2 : ℝ) ^ (0.688 : ℝ) * 2 ^ (0.5 : ℝ) ≤ 2 ^ (1.44 : ℝ) := by
    rw [← rpow_add two_pos]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have c : 1.4 ≤ (2 : ℝ) ^ (0.5 : ℝ) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two]; norm_num
  have d : 1 ≤ (2 : ℝ) ^ (0.688 : ℝ) := one_le_rpow one_le_two (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left c (zero_le_one.trans d)]

/-- The price of the masks at the caps, from below. -/
def maskLow (ρ : Row) (h p α : ℝ) : ℝ :=
  α * (0.51 * (1 / 7.9885) * ((p * 2 ^ 64 * 305 + h * 2 ^ 62 * ρ.active * kappaSum ρ) / 4 ^ 43)) +
    (p * 2 ^ 64 * 311 + h * 2 ^ 62 * ρ.active * 128) * (0.5358 / 2 ^ 86)

lemma masks_ge (ρ : Row) (h p : ℕ) {α : ℝ} (a0 : 0 ≤ α) : maskLow ρ h p α ≤ (atCaps h p).masks ρ α := by
  have e : 0.5358 / 2 ^ 86 ≤ (2 : ℝ) ^ (-86.9 : ℝ) := bits_low 86 10 9 (by norm_num) (by norm_num) (by norm_num)
  have := Masks.jValue.1.le; have := kappaSum_nonneg ρ
  simp only [maskLow, Budget.masks, atCaps]
  push_cast
  gcongr <;> norm_num

lemma loss_ge {x : Row × Printed} (hx : x ∈ lines) (h p : ℕ) (t : ℝ) {α' m B : ℝ} (a2 : 1 < α') (B0 : 0 ≤ B)
    (hm : m ≤ α' * (h * (0.51 * 0.7578 / 2 ^ 21)) + 133.08 * (1 / α'))
    (b : B * 0.6931471808 < maskLow x.1 h p x.2.order +
      ((x.2.lack3 + 0.5) / 1000 - 1 / 2 ^ 72 + x.1.active / 2 ^ 14 + m) * (1 - 1 / x.2.order) + 133.08 * (1 / x.2.order)) :
    2 ^ B * (1 / 2 ^ 192) < (atCaps h p).carried x.1 1 (capZ x) t x.2.order α' (2 ^ 18) (1 / 2 ^ 192) := by
  obtain ⟨-, ha, -, o, -⟩ := sizes x hx
  have o : (2 : ℝ) ≤ x.2.order := by exact_mod_cast o
  have k : (x.2.lack3 : ℝ) ≤ 261 := by exact_mod_cast (show ∀ x ∈ lines, x.2.lack3 ≤ 261 by decide) x hx
  have e : 0.7578 / 2 ^ 85 ≤ eps ^ 2 := by
    rw [eps_eq, bits_pow]; exact bits_low 85 5 2 (by norm_num) (by norm_num) (by norm_num)
  have c : α' * (h * (0.51 * 0.7578 / 2 ^ 21)) ≤ 0.51 * α' * eps ^ 2 * (atCaps h p).r := by
    have := mul_le_mul_of_nonneg_left e (mul_nonneg (show 0 ≤ α' by linarith) (h.cast_nonneg (α := ℝ)))
    simp only [atCaps]; push_cast; linarith
  refine lt_of_lt_of_le ?_ (carried_ge (atCaps h p) ha t (by linarith) a2 (by positivity)
    (tilt_ge x.1 (z := (x.2.lack3 + 0.5) / 1000) (by positivity) (by linarith)))
  rw [← bits_lit 192, bits_eq_exp, log_exp, rpow_def_of_pos two_pos, ← exp_add, exp_lt_exp]
  have s := masks_ge x.1 h p (show (0 : ℝ) ≤ x.2.order by linarith)
  obtain ⟨i0, i1⟩ := inv_range (show (1 : ℝ) < x.2.order by linarith)
  have j0 : 0 ≤ 1 / α' := by positivity
  have l1 := log_two_gt_d9
  have l2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le B0
  generalize 0.51 * α' * eps ^ 2 * (atCaps h p).r = c' at *
  generalize 1 / α' = j at *
  generalize 1 / (x.2.order : ℝ) = i at *
  have g : 0 ≤ (192 * log 2 - 133.08) * j := mul_nonneg (by linarith) j0
  have p1 : 0 ≤ (c' + 192 * log 2 * j - m) * (1 - i) := mul_nonneg (by linarith) i0
  have p2 : 0 ≤ (192 * log 2 - 133.08) * i := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The last row, 9 of 13 on a covering, and the row 17 of 25. -/
def last : Row × Printed := (⟨.covering, 9, 13, 4, 9, 112500, 23250, 1015, 286, 17, 614186, 1057, 3273, 6144,
  17547092835400645384, 17071521860464952937, 52⟩, ⟨261, 154, 59, 2370⟩)
def large : Row × Printed := (Bound.Witness.large, ⟨196, 145, 56, 1750⟩)
lemma last_mem : last ∈ lines := by simp [last, lines, rows]
lemma large_mem : large ∈ lines := by simp [large, Bound.Witness.large, lines, rows]

/-- Control: on the last row at the caps, the loss at `2⁻¹⁹²` passes 0.587 bit at each order `α'`, and 0.598 bit at the order 26,900
of `Pingo.Bound`. -/
theorem lossTight : last ∈ lines ∧ (atCaps 5 5).OnLine last (capZ last) (capTail last) ∧
    (∀ α', 1 < α' → 2 ^ (0.587 : ℝ) * (1 / 2 ^ 192) <
      (atCaps 5 5).carried last.1 1 (capZ last) (capTail last) last.2.order α' (2 ^ 18) (1 / 2 ^ 192)) ∧
    2 ^ (0.598 : ℝ) * (1 / 2 ^ 192) <
      (atCaps 5 5).carried last.1 1 (capZ last) (capTail last) last.2.order 26900 (2 ^ 18) (1 / 2 ^ 192) :=
  ⟨last_mem, capsMet last 5 5, fun α' a => loss_ge last_mem 5 5 _ (m := 0.02214) a (by norm_num)
    (Bound.Witness.amgm (by linarith) (by norm_num) (by norm_num) (by norm_num)) (by norm_num [maskLow, kappaSum, last]),
    loss_ge last_mem 5 5 _ (m := 0.02973) (by norm_num) (by norm_num) (by norm_num) (by norm_num [maskLow, kappaSum, last])⟩

/-- Control: on the row 17 of 25 at the wide caps, the loss passes 0.675 bit at each order `α'`, and 0.687 bit at 12,000. -/
theorem wideCosts : large ∈ lines ∧ (atCaps 17 17).Wide large (capZ large) (capTail large) ∧
    (∀ α', 1 < α' → 2 ^ (0.675 : ℝ) * (1 / 2 ^ 192) <
      (atCaps 17 17).carried large.1 1 (capZ large) (capTail large) large.2.order α' (2 ^ 18) (1 / 2 ^ 192)) ∧
    2 ^ (0.687 : ℝ) * (1 / 2 ^ 192) < (atCaps 17 17).carriedAt large 1 (capZ large) (capTail large) (1 / 2 ^ 192) :=
  ⟨large_mem, capsMet large 17 17, fun α' a => loss_ge large_mem 17 17 _ (m := 0.04083) a (by norm_num)
    (Bound.Witness.amgm (by linarith) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [maskLow, kappaSum, large, Bound.Witness.large]),
    loss_ge large_mem 17 17 _ (m := 0.04868) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [maskLow, kappaSum, large, Bound.Witness.large])⟩

/-! ## The part with no advantage from below -/

lemma free_ge (h p : ℕ) : (p + 1.07) / 2 ^ 95 ≤ (atCaps h p).freeAt large (capZ large) (capTail large) := by
  have s : p / 2 ^ 95 ≤ (atCaps h p).small := by
    have : (p : ℝ) / 2 ^ 95 = (atCaps h p).s / 2 ^ 159 := by simp only [atCaps]; push_cast; ring
    have : 0 ≤ ((atCaps h p).n : ℝ) ^ 2 / 2 ^ 257 + 4 * ((atCaps h p).calls : ℝ) ^ 2 / 2 ^ 512 + (atCaps h p).calls / 2 ^ 251 := by
      positivity
    unfold Budget.small; linarith
  have t : 1.07 / 2 ^ 167 ≤ capTail large := by
    have : 0.5358 / 2 ^ 169 ≤ (2 : ℝ) ^ (-169.9 : ℝ) := bits_low 169 10 9 (by norm_num) (by norm_num) (by norm_num)
    simp only [capTail, large, Bound.Witness.large]; push_cast; linarith
  have k : 1 ≤ signerFactor ^ large.1.active := one_le_pow₀ one_le_k
  have f := rest_nonneg (atCaps h p) large.1 (capZ large) 12000 (2 ^ 18) le_rfl
  have u : 1.07 / 2 ^ 95 ≤ 1 / 2 ^ 219 + freshTerm (figures large.1 (capZ large) 12000 (capTail large))
      ⟨(atCaps h p).a, (atCaps h p).r, 2 ^ 18⟩ (atCaps h p).calls (atCaps h p).acts +
      (atCaps h p).a * signerFactor ^ large.1.active * capTail large := by
    have a : ((atCaps h p).a : ℝ) = 2 ^ 72 := by simp only [atCaps]; norm_num
    have := mul_le_mul k t (by norm_num) (zero_le_one.trans k)
    rw [mul_zero, add_zero] at f
    rw [mul_assoc, a]
    exact le_trans (by linarith) (le_add_of_nonneg_left f)
  obtain ⟨i0, i1⟩ := inv_range (show (1 : ℝ) < large.2.order by norm_num [large])
  have v := (rpow_le_rpow_of_exponent_ge (x := 1.07 / 2 ^ 95) (by norm_num) (by norm_num) i1).trans (rpow_le_rpow (by norm_num) u i0)
  rw [rpow_one] at v
  rw [add_div]
  exact add_le_add s (v.trans (le_mul_of_one_le_left (le_trans (by norm_num) v) (one_le_exp (masks_nonneg _ _ (by positivity)))))

/-- Control: on the row 17 of 25, the part with no advantage passes `2^{-91.7}` at the caps and `2^{-90.9}` at the wide caps. -/
theorem freeTight : (atCaps 9 9).OnLine large (capZ large) (capTail large) ∧
    2 ^ (-91.7 : ℝ) < (atCaps 9 9).freeAt large (capZ large) (capTail large) ∧
    2 ^ (-90.9 : ℝ) < (atCaps 17 17).freeAt large (capZ large) (capTail large) :=
  ⟨capsMet large 9 9,
    ((bits_up (c := 0.6156) 91 10 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)).trans_le
      (free_ge 9 9),
    ((bits_up (c := 0.5359) 90 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)).trans_le
      (free_ge 17 17)⟩

end Pingo.Witness
