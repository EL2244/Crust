import Ogive.Proof.Rows.Normal
import RimeCapped.Proof.Rows.Num
/-! # The normal integral in fixed point -/
noncomputable section
namespace Ogive.Ints.Normal
open Real Finset
open Common.Smoothing (force force_eq)
open RimeCapped.Num (fix fix_eq)

/-- One step of Horner's rule in the unit 2^-640, at y = Y / 2^641. -/
def hornerStep (Y n h : ℕ) : ℕ :=
  Nat.sub (Nat.div (Nat.pow 2 640) (Nat.succ (Nat.mul 2 n))) (Nat.div (Nat.shiftRight (Nat.mul Y h) 641) (Nat.succ n))
/-- n steps from h. The value 0 tells that a step gave no positive number. -/
def horner (Y n : ℕ) : ℕ → ℕ := Nat.rec (fun h => h) (fun n ih h => Nat.rec 0 (fun m _ => ih m.succ) (hornerStep Y n h)) n
theorem horner_succ (Y n h : ℕ) : horner Y (n + 1) h = if hornerStep Y n h = 0 then 0 else horner Y n (hornerStep Y n h) := by
  change Nat.rec (motive := fun _ => ℕ) 0 (fun m _ => horner Y n m.succ) (hornerStep Y n h) = _
  cases hornerStep Y n h <;> rfl
theorem div_near (a : ℕ) {d : ℕ} (hd : 0 < d) : ((a / d : ℕ) : ℝ) ≤ a / d ∧ (a : ℝ) / d - 1 ≤ (a / d : ℕ) := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have : (a : ℝ) ≤ (a / d : ℕ) * d + d := by exact_mod_cast (Nat.lt_div_mul_add hd).le
  rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hd)]
  linarith
theorem step_near (Y n h : ℕ) (pos : hornerStep Y n h ≠ 0) :
    |(hornerStep Y n h : ℝ) - (2 ^ 640 / (2 * n + 1) - Y / 2 ^ 641 * h / (n + 1))| ≤ 1 := by
  have e : hornerStep Y n h = 2 ^ 640 / (2 * n + 1) - Y * h / (2 ^ 641 * (n + 1)) := by
    rw [← Nat.div_div_eq_div_mul, ← Nat.shiftRight_eq_div_pow]; rfl
  rw [e] at pos ⊢
  obtain ⟨a1, a2⟩ := div_near (2 ^ 640) (d := 2 * n + 1) (by omega)
  obtain ⟨b1, b2⟩ := div_near (Y * h) (d := 2 ^ 641 * (n + 1)) (by positivity)
  rw [Nat.cast_sub (Nat.sub_ne_zero_iff_lt.1 pos).le]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at a1 a2 b1 b2
  rw [show (Y : ℝ) / 2 ^ 641 * h / (n + 1) = Y * h / (2 ^ 641 * (n + 1)) by rw [div_mul_eq_mul_div, div_div]]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem horner_near (Y : ℕ) (y : ℝ) (hy : y = Y / 2 ^ 641) : ∀ n h, horner Y n h ≠ 0 →
    |(horner Y n h : ℝ) - (2 ^ 640 * series y n + (-y) ^ n / n.factorial * h)| ≤ ∑ j ∈ range n, y ^ j / j.factorial
  | 0, h, _ => by simp [horner, series]
  | n + 1, h, pos => by
    rw [horner_succ] at pos ⊢
    split_ifs at pos ⊢ with z
    · exact absurd rfl pos
    have ih := horner_near Y y hy n _ pos
    have st := step_near Y n h z
    rw [← hy] at st
    have y0 : 0 ≤ y := by rw [hy]; positivity
    rw [sum_range_succ, series, sum_range_succ, ← series, Nat.factorial_succ]
    generalize (hornerStep Y n h : ℝ) = s at *
    generalize (2 : ℝ) ^ 640 = P at *
    have e : P * (series y n + (-y) ^ n / (n.factorial * (2 * n + 1))) + (-y) ^ (n + 1) / ((n + 1) * n.factorial : ℕ) * h =
        P * series y n + (-y) ^ n / n.factorial * s - (-y) ^ n / n.factorial * (s - (P / (2 * n + 1) - y * h / (n + 1))) := by
      push_cast; field_simp; ring
    rw [e, sub_sub_eq_add_sub, add_sub_right_comm]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg y0, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) st

theorem rest_small : (221 : ℝ) ^ 800 / (800 : ℕ).factorial * 2 * 21 ≤ 1 / 2 ^ 320 := by
  have : (221 : ℚ) ^ 800 / (800 : ℕ).factorial * 2 * 21 ≤ 1 / 2 ^ 320 := by decide +kernel
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
theorem exp_small : exp 221 ≤ 2 ^ 320 := by
  have : RimeCapped.Num.expUp 221 ≤ 2 ^ 320 := by decide +kernel
  refine (RimeCapped.Num.exp_le_of_le (x := 221) (by norm_num) (by norm_num)).trans ?_
  simpa only [Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 this
theorem join_errors {A x S H P : ℝ} (hP : 0 < P) (hx : |x| ≤ 21) (h1 : |A - x * S| ≤ 1 / P) (h2 : |H - P * P * S| ≤ P) :
    |A - x * (H / (P * P))| ≤ 22 * (1 / P) := by
  have h3 : |S - H / (P * P)| ≤ 1 / P := by
    rw [abs_sub_comm, show H / (P * P) - S = (H - P * P * S) / (P * P) by field_simp, abs_div, abs_of_pos (mul_pos hP hP),
      div_le_div_iff₀ (by positivity) hP, one_mul]
    gcongr
  have h4 : |x * S - x * (H / (P * P))| ≤ 21 * (1 / P) := by rw [← mul_sub, abs_mul]; gcongr
  linarith [abs_sub_le A (x * S) (x * (H / (P * P)))]
theorem sum_small {x : ℝ} (h : |x| ≤ 21) (n : ℕ) : ∑ j ∈ range n, (x ^ 2 / 2) ^ j / j.factorial ≤ 2 ^ 320 :=
  (sum_le_exp_of_nonneg (by positivity) n).trans ((exp_le_exp.2 (by nlinarith [sq_abs x, abs_nonneg x])).trans exp_small)
theorem unit_pos (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity
/-- The value at the point p / 2^320. -/
theorem area_point (p : ℤ) (hp : p.natAbs ≤ 21 * 2 ^ 320) (pos : horner (p.natAbs * p.natAbs) 800 0 ≠ 0) :
    |area (p / 2 ^ 320) - p * horner (p.natAbs * p.natAbs) 800 0 / 2 ^ 960| ≤ 22 * (1 / 2 ^ 320) := by
  have a : |(p : ℝ) / 2 ^ 320| ≤ 21 := by
    rw [abs_div, abs_of_pos (unit_pos _), div_le_iff₀ (unit_pos _), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 hp
  have y : ((p : ℝ) / 2 ^ 320) ^ 2 / 2 = (p.natAbs * p.natAbs : ℕ) / 2 ^ 641 := by
    rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, abs_mul_abs_self, div_pow, div_div, ← pow_mul, ← pow_succ, sq]
  have h2 := (horner_near _ _ y 800 0 pos).trans (sum_small a _)
  have e : (2 : ℝ) ^ 640 = 2 ^ 320 * 2 ^ 320 := by rw [← pow_add]
  rw [Nat.cast_zero, mul_zero, add_zero, e] at h2
  rw [show (2 : ℝ) ^ 960 = 2 ^ 320 * (2 ^ 320 * 2 ^ 320) by rw [← pow_add, ← pow_add], ← div_mul_div_comm]
  exact join_errors (unit_pos _) a ((area_series 800 (by norm_num) a).trans rest_small) h2

def forceZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => force n fun n => k (.ofNat n)
  | .negSucc n => force n fun n => k (.negSucc n)
theorem forceZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceZ x k = k x := by cases x <;> simp only [forceZ, force_eq]
/-- Passes on a number near the area at each point near x. -/
def withArea (x : ℚ) (k : ℚ → Bool) : Bool :=
  forceZ (x * 2 ^ 320).floor fun p => force (p.natAbs * p.natAbs) fun Y => force (horner Y 800 0) fun h =>
    decide (p.natAbs ≤ 21 * 2 ^ 320 ∧ h ≠ 0) && fix (mkRat (p * h) (2 ^ 960)) k
theorem floor_near (x P : ℚ) (hP : 0 < P) : |(x : ℝ) - (x * P).floor / P| ≤ 1 / P := by
  have lo : (((x * P).floor : ℤ) : ℝ) ≤ x * P := by exact_mod_cast Rat.floor_le (x * P)
  have hi : (x : ℝ) * P ≤ ((x * P).floor : ℤ) + 1 := by exact_mod_cast (Rat.lt_floor_add_one (x * P)).le
  have p : (0 : ℝ) < P := by exact_mod_cast hP
  rw [show (x : ℝ) - (x * P).floor / P = (x * P - (x * P).floor) / P by field_simp, abs_div, abs_of_pos p]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem withArea_spec {x : ℚ} {k : ℚ → Bool} (h : withArea x k = true) :
    ∃ v : ℚ, k v = true ∧ ∀ z : ℝ, |z - x| ≤ 1 / 2 ^ 305 → |area z - v| ≤ 1 / 2 ^ 300 := by
  simp only [withArea, forceZ_eq, force_eq, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨_, h.2, fun z hz => ?_⟩
  have h1 := area_point _ h.1.1 h.1.2
  have h2 := floor_near x (2 ^ 320) (pow_pos two_pos _)
  generalize (x * 2 ^ 320).floor = p at *
  rw [Rat.mkRat_eq_div]
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat] at h2 ⊢
  have h3 := (area_lip (p / 2 ^ 320) z).trans (abs_sub_le z x _)
  have h5 : (1 : ℝ) / 2 ^ 305 + 1 / 2 ^ 320 + 22 * (1 / 2 ^ 320) ≤ 1 / 2 ^ 300 := by
    have : (1 : ℚ) / 2 ^ 305 + 1 / 2 ^ 320 + 22 * (1 / 2 ^ 320) ≤ 1 / 2 ^ 300 := by decide +kernel
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  exact (abs_sub_le _ (area (p / 2 ^ 320)) _).trans ((add_le_add (h3.trans (add_le_add hz h2)) h1).trans h5)
end Ogive.Ints.Normal
