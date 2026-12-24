import Ml87.Glaze.Centred.Game.Proof.Figures.FailsMgf
import Ml87.Glaze.Centred.Game.Proof.Figures.Derived
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
-- A copy of `Glaze.Centred.Game.Proof.Figures.FailsGap` at the constants of ML-DSA-87.
/-! # Honest failure: a small gap between the sent and the proved score gives a proof -/
noncomputable section
namespace Glaze.Game.Qty.Gap
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open Pingo.Squares (err)
open Prem (partyAt entryOf radiusOf latentOf)
open scoped ENNReal RealInnerProductSpace
variable {R : Rotation} {ρ : Row} {κ : Fin 128 → ℤ} {c : Chal}

/-! ## The rows -/
structure Scaled (ρ : Row) : Prop where
  m : (3 : ℝ) ≤ ρ.m₀ ∧ (ρ.m₀ : ℝ) ≤ 12
  S : 383142 ≤ ρ.scale ∧ ρ.scale ≤ 1534000
  B : 0 ≤ ρ.B ∧ ρ.B ≤ 0.129
  b : ρ.scale * ρ.B ≤ 65000
  unit : ρ.m₀ * unit * (2 ^ 36 * ρ.scale) = 9 ^ 6
theorem scaled (h : ρ ∈ rows) : Scaled ρ := by
  obtain ⟨m1, m2, b⟩ := (by decide +kernel : ∀ ρ ∈ rows, 3 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 12 ∧ bAt ρ lnHi ≤ 65000) ρ h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m1 : (3 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  have s0 := (Prem.rowFacts h).scale
  refine ⟨⟨m1, m2⟩, ⟨?_, ?_⟩, ⟨le_trans (by norm_num) (B_range h).1, (B_range h).2.trans (by norm_num)⟩, ?_, ?_⟩
  · rw [Row.scale, le_div_iff₀ (by positivity)]; nlinarith
  · rw [Row.scale, div_le_iff₀ (by positivity)]; nlinarith
  · rw [Row.B, mul_div_cancel₀ _ s0.ne', b_eq h]; exact_mod_cast b
  · have : log 2 ≠ 0 := by positivity
    have : (ρ.m₀ : ℝ) ≠ 0 := by positivity
    rw [Row.scale, Glaze.unit]; field_simp; ring

/-! ## The key vector -/
/-- `(κ c, ς)` in integers, and on the real scale. -/
def keyInt (ρ : Row) (κ : Fin 128 → ℤ) (c : Chal) : Fin 257 → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint κ) c) (ρ.b ^ 2 - ∑ t, polyMul (selfAdjoint κ) c t ^ 2).sqrt
def cutKey (ρ : Row) (κ : Fin 128 → ℤ) (c : Chal) : Vec 257 := WithLp.toLp 2 fun i => keyInt ρ κ c i / ρ.scale
theorem kc_apply (t : Fin 256) : (partyAt ρ 0 κ c).kc t = (polyMul (selfAdjoint κ) c t : ℤ) / ρ.scale := by
  show Matrix.mulVec (times (ρ.checked 0 κ).kappa) (fun k => (c k : ℝ)) t = _
  simp only [polyMul, times, Matrix.mulVec, dotProduct, Row.checked]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring
theorem cutKey_norm (h : ρ ∈ rows) (room : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2) :
    ‖cutKey ρ κ c‖ ≤ ρ.B ∧ ‖cutKey ρ κ c - (partyAt ρ 0 κ c).key‖ ≤ 2.61 / 10 ^ 6 := by
  obtain ⟨-, ⟨s1, -⟩, ⟨b0, b1⟩, -⟩ := scaled h
  have s0 : 0 < ρ.scale := by linarith
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 room)
  have hn' : (ρ.b : ℝ) ^ 2 - ∑ t, ((polyMul (selfAdjoint κ) c t : ℤ) : ℝ) ^ 2 = n := by exact_mod_cast hn
  have a1 := nat_sqrt_le_real_sqrt (a := n)
  have a2 := real_sqrt_le_nat_sqrt_succ (a := n)
  have c1 (t : Fin 256) : cutKey ρ κ c t.castSucc = (polyMul (selfAdjoint κ) c t : ℤ) / ρ.scale := by
    simp only [cutKey, keyInt, Fin.snoc_castSucc]
  have c2 : cutKey ρ κ c (Fin.last 256) = Nat.sqrt n / ρ.scale := by
    simp only [cutKey, keyInt, Fin.snoc_last, hn, Int.sqrt_natCast, Int.cast_natCast]
  have k1 (t : Fin 256) : (partyAt ρ 0 κ c).key t.castSucc = (polyMul (selfAdjoint κ) c t : ℤ) / ρ.scale := by
    simp only [Party.key, Fin.snoc_castSucc, kc_apply]
  have k2 : (partyAt ρ 0 κ c).key (Fin.last 256) = √n / ρ.scale := by
    simp only [Party.key, Fin.snoc_last, Party.pad, EuclideanSpace.real_norm_sq_eq, kc_apply, div_pow, ← sum_div]
    rw [show (partyAt ρ 0 κ c).len = ρ.b / ρ.scale from rfl, div_pow, ← sub_div, hn', sqrt_div (Nat.cast_nonneg n), sqrt_sq s0.le]
  constructor <;> refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2 <;> rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  · simp only [c1, c2, div_pow, ← sum_div, Row.B, ← add_div]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) a1 2
    rw [sq_sqrt (Nat.cast_nonneg n)] at this
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp only [PiLp.sub_apply, c1, c2, k1, k2, sub_self, ← sub_div, div_pow]
    rw [sum_eq_zero fun _ _ => by simp, zero_add, div_le_iff₀ (by positivity)]
    nlinarith

/-! ## The matrix -/
/-- The transpose of `O°`. -/
def back (R : Rotation) (ω : R.Word) (k : Vec 257) : Vec 257 := WithLp.toLp 2 fun j => ∑ i, (R.computed ω i j : ℝ) / 2 ^ 40 * k i
theorem inner_back (ω : R.Word) (k y : Vec 257) : ⟪back R ω k, y⟫ = ⟪k, R.mean ω y⟫ := by
  simp only [inner_vec, back, Rotation.mean, dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
/-- The word is not the exception. -/
def Near (R : Rotation) (ω : R.Word) : Prop := ∀ y, ‖R.mean ω y - R.exact ω y‖ ≤ 1.33 / 10 ^ 5 * ‖y‖
theorem back_near {ω : R.Word} (h : Near R ω) (k : Vec 257) : ‖back R ω k - (R.exact ω).symm k‖ ≤ 1.33 / 10 ^ 5 * ‖k‖ := by
  set z := back R ω k - (R.exact ω).symm k with hz
  have e : ‖z‖ * ‖z‖ = ⟪k, R.mean ω z - R.exact ω z⟫ := by
    rw [inner_sub_right, ← inner_back, ← (R.exact ω).symm.inner_map_map k, LinearIsometryEquiv.symm_apply_apply, ← inner_sub_left,
      ← hz, real_inner_self_eq_norm_mul_norm]
  have b := (real_inner_le_norm k _).trans (mul_le_mul_of_nonneg_left (h z) (norm_nonneg k))
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · rw [← z0]; positivity
  · exact le_of_mul_le_mul_right (by rw [e]; linarith) z0
theorem norm_back {ω : R.Word} (h : Near R ω) (k : Vec 257) : ‖back R ω k‖ ≤ 1.0000133 * ‖k‖ := by
  have := norm_le_norm_sub_add (back R ω k) ((R.exact ω).symm k)
  rw [LinearIsometryEquiv.norm_map] at this
  linarith [back_near h k]

/-- An integer vector as a real one. -/
def real (a : Fin 257 → ℤ) : Vec 257 := WithLp.toLp 2 fun t => a t
/-- What the coins add to `⟨k, Õ a⟩`. -/
def spill (w : Twist R) (k : Vec 257) (a : Fin 257 → ℤ) : ℝ := ∑ i, ∑ t, k i * a t * err (2 ^ 26) (R.computed w.word i t) (w.coins i t)
/-- `⟨k, Õ a⟩ / 2²⁶`. -/
def proved (w : Twist R) (k : Vec 257) (a : Fin 257 → ℤ) : ℝ := ⟪back R w.word k, real a⟫ / 2 ^ 12 + spill w k a / 2 ^ 26
theorem proved_eq (S : 0 < ρ.scale) (w : Twist R) (a : Fin 257 → ℤ) :
    ((∑ i, keyInt ρ κ c i * ∑ t, w.rounded i t * a t : ℤ) : ℝ) = 2 ^ 26 * ρ.scale * proved w (cutKey ρ κ c) a := by
  have e (i t) : (w.rounded i t : ℝ) = err (2 ^ 26) (R.computed w.word i t) (w.coins i t) + R.computed w.word i t / 2 ^ 26 := by
    rw [err, Twist.rounded, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, sub_add_cancel]
  rw [proved, inner_back, spill]
  simp only [Int.cast_sum, Int.cast_mul, e, inner_vec, Rotation.mean, dotProduct, cutKey, real, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp; ring
theorem abs_proved {w : Twist R} (h : Near R w.word) {k : Vec 257} {B : ℝ} (hk : ‖k‖ ≤ B) (hB : B ≤ 0.129) {a : Fin 257 → ℤ}
    (ha : ∑ t, a t ^ 2 ≤ 4101 ^ 2) : |proved w k a| ≤ 1.002 * B + 0.003 := by
  have a2 : ∑ t, (a t : ℝ) ^ 2 ≤ 4101 ^ 2 := by exact_mod_cast ha
  have a1 : ‖real a‖ ≤ 4101 := (abs_le_of_sq_le_sq' ((EuclideanSpace.real_norm_sq_eq _).trans_le a2) (by norm_num)).2
  have k2 : ∑ i, k i ^ 2 ≤ 0.129 ^ 2 := (EuclideanSpace.real_norm_sq_eq k).ge.trans (pow_le_pow_left₀ (norm_nonneg k) (hk.trans hB) 2)
  have B0 := (norm_nonneg k).trans hk
  have p : |⟪back R w.word k, real a⟫| ≤ 1.0000133 * B * 4101 := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((norm_back h k).trans (by linarith)) a1 (norm_nonneg _) (by positivity))
  have s : |spill w k a| ≤ ∑ i : Fin 257, ∑ t : Fin 257, (13000 * k i ^ 2 + (a t : ℝ) ^ 2 / 52000) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (abs_err_le _ _)).trans (abs_le.2 ⟨?_, ?_⟩)
      · nlinarith [sq_nonneg (26000 * k i + a t)]
      · nlinarith [sq_nonneg (26000 * k i - a t)]))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_div] at s
  rw [abs_le] at p s
  rw [proved, abs_le]
  push_cast at s
  constructor <;> linarith [p.1, p.2, s.1, s.2]

/-! ## The radius -/
theorem ends_le {s : ℕ} (h : s < 63) : 8 ≤ endAt s ∧ endAt (s + 1) ≤ 25 := by
  have mono : ∀ k ≤ 63, ∀ j ≤ k, endAt j ≤ endAt k := fun k hk j hj => by
    induction k, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (Prem.endAt_lt (by omega)).le
  exact ⟨Prem.ends_mem.1.trans (mono s h.le 0 s.zero_le), (mono 63 le_rfl _ h).trans Prem.ends_mem.2⟩
theorem round_mem (T : Tables) {s : ℕ} (h : s < 63) {r : ℝ} (hr : r ∈ Set.Ico (endAt s) (endAt (s + 1))) :
    round (2 ^ 10 * r) - lowEnd s ∈ Set.Icc 0 6560 ∧ highEnd s - round (2 ^ 10 * r) ∈ Set.Icc 0 6560 := by
  have w : highEnd s - lowEnd s ≤ 6560 := by
    rw [(T s h).1, (T s h).2]
    exact (by decide +kernel : ∀ s < 63, (highTable.getD s 0 : ℤ) - lowTable.getD s 0 ≤ 6560) s h
  have a : lowEnd s ≤ round (2 ^ 10 * r) := by
    rw [round_eq, lowEnd]; exact Int.floor_le_floor (by linarith [hr.1])
  have b : round (2 ^ 10 * r) ≤ highEnd s := by
    have : 2 ^ 10 * endAt (s + 1) ≤ highEnd s := Int.le_ceil _
    rw [round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
    push_cast; linarith [hr.2]
  simp only [Set.mem_Icc]; omega

theorem gap_arith {n H p x : ℤ} {m S z b : ℝ} (m1 : 3 ≤ m) (m2 : m ≤ 12)
    (mu : m * unit * (2 ^ 36 * S) = 9 ^ 6) (X : (x : ℝ) = 2 ^ 26 * S * z) (z1 : |S * z| ≤ 70000) (hH : |b / unit - H| ≤ 1 / 2)
    (q1 : (0 : ℝ) ≤ p) (q2 : (p : ℝ) ≤ 25601) (gap : |n * unit + b + 2⁻¹ ^ 29 + p / 2 ^ 10 * z| ≤ 0.0035997) :
    |(x + 265720) / 9 ^ 6| ≤ 21523360 ∧ |n + (H + m * p * ((x + 265720) / 9 ^ 6 : ℤ))| ≤ 2141450960 := by
  obtain ⟨u1, u2⟩ := unit_mem
  have u0 : 0 < unit := lt_of_lt_of_le (by norm_num) u1
  generalize t : (x + 265720) / 9 ^ 6 = y
  have t1 : (9 : ℝ) ^ 6 * y ≤ x + 265720 := by exact_mod_cast (by omega : 9 ^ 6 * y ≤ x + 265720)
  have t2 : (x : ℝ) - 265720 ≤ 9 ^ 6 * y := by exact_mod_cast (by omega : x - 265720 ≤ 9 ^ 6 * y)
  constructor
  · rw [abs_le] at z1
    rw [mul_assoc] at X
    have : |(y : ℝ)| ≤ 21523360 := abs_le.2 ⟨by linarith [z1.1], by linarith [z1.2]⟩
    exact_mod_cast this
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' * unit := ⟨_, (div_mul_cancel₀ _ u0.ne').symm⟩
    rw [mul_div_cancel_right₀ _ u0.ne', abs_sub_comm] at hH
    have g : (n + (H + m * p * y)) * unit = n * unit + b * unit + 2⁻¹ ^ 29 + p / 2 ^ 10 * z - 2⁻¹ ^ 29 + (H - b) * unit +
        m * unit * p * (9 ^ 6 * y - x) / 9 ^ 6 := by
      rw [X]; linear_combination (p * z / (9 ^ 6 * 2 ^ 10)) * mu
    have k0 : 0 ≤ m * unit * p := by positivity
    have k1 : m * unit * p ≤ 12 * (1.6812 / 10 ^ 12) * 25601 := by gcongr
    have k2 : |m * unit * p * (9 ^ 6 * y - x)| ≤ 12 * (1.6812 / 10 ^ 12) * 25601 * 265720 := by
      rw [abs_mul, abs_of_nonneg k0]; exact mul_le_mul k1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
    have k3 : |(H - b) * unit| ≤ 1 / 2 * (1.6812 / 10 ^ 12) := by
      rw [abs_mul, abs_of_pos u0]; exact mul_le_mul hH u2 u0.le (by norm_num)
    rw [abs_le] at gap k2 k3
    rw [← mul_le_mul_iff_left₀ u0, ← abs_of_pos u0, ← abs_mul, abs_of_pos u0, g, abs_le]
    constructor <;> linarith [gap.1, gap.2, k2.1, k2.2, k3.1, k3.2]

/-- **A small gap gives a proof.** -/
theorem proves_of_gap (T : Tables) (h : ρ ∈ rows) (short : Short κ) (room : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2)
    {w : Twist R} (near : Near R w.word) (e : Entry) (he : e.κ = κ) (fits : e.Fits) (norm : ∑ t, e.a t ^ 2 ≤ 4101 ^ 2)
    {r : ℝ} (hr : r ∈ Set.Ico (endAt (e.shell w)) (endAt (e.shell w + 1))) (n : ℤ)
    (gap : |n * unit + ρ.B ^ 2 / 2 + 2⁻¹ ^ 29 + round (2 ^ 10 * r) / 2 ^ 10 * proved w (cutKey ρ κ c) e.a| ≤ 0.0035997) :
    e.Proves ρ w c (round (2 ^ 10 * r)) n := by
  subst he
  have s : e.shell w < 63 := Prem.shell_lt _ _
  have q : (0 : ℝ) ≤ round (2 ^ 10 * r) ∧ (round (2 ^ 10 * r) : ℝ) ≤ 25601 := by
    clear gap norm room
    obtain ⟨r1, r2⟩ := ends_le s
    have q := abs_le.1 (show |2 ^ 10 * r - round (2 ^ 10 * r)| ≤ 1 / 2 from abs_sub_round _)
    generalize round (2 ^ 10 * r) = p at q ⊢
    exact ⟨by linarith [hr.1, q.2], by linarith [hr.2, q.1]⟩
  have S := (Prem.rowFacts h).scale
  obtain ⟨a, b⟩ := gap_arith (H := ρ.half) (scaled h).m.1 (scaled h).m.2 (scaled h).unit (proved_eq (κ := e.κ) (c := c) S w e.a) (by
    rw [abs_mul, abs_of_pos S]
    linarith [mul_le_mul_of_nonneg_left (abs_proved near (cutKey_norm h room).1 (scaled h).B.2 norm) S.le, (scaled h).b, (scaled h).S.2])
    (abs_sub_round _) q.1 q.2 gap
  refine ⟨⟨fits, short, norm, sub_nonneg.2 room, a⟩, (round_mem T s hr).1, (round_mem T s hr).2,
    n + (ρ.half + ρ.m₀ * round (2 ^ 10 * r) * e.top ρ w c), ?_, (Int.cast_add ..).symm⟩
  have t : e.top ρ w c = (∑ i, keyInt ρ e.κ c i * ∑ t, w.rounded i t * e.a t + 265720) / 9 ^ 6 := rfl
  rw [← t] at b
  rw [slack]
  exact_mod_cast b

end Glaze.Game.Qty.Gap
