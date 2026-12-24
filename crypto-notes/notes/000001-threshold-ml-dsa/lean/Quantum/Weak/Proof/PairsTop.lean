import Quantum.Weak.Proof.PairsTable
import Quantum.Weak.Proof.PairsReal
import Quantum.Weak.Proof.PairsLift
/-! # Pairwise, Last and Walk -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr ind ind_le pr_nonneg)
open scoped ENNReal
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}

/-- A tested run with a weight on its verdict. -/
def pterm (L : Layer I R α I' R' α') (A : Attacker I Q R α) (i : I') (hit stop : L.σ → Q → Prop) (w : ℝ)
    (φ : Verdict α' → ℝ≥0∞) : Term R' L.V := ⟨(tested L A hit stop w).shadow i, φ⟩
/-- The weight of an event on the verdict. -/
def evw (P : Verdict α' → Prop) : Verdict α' → ℝ≥0∞ := ind P
theorem evw_le (P : Verdict α' → Prop) (v) : evw P v ≤ 1 := ind_le _ _
theorem evw_found {P : Verdict α' → Prop} (hP : ¬ P (.found true)) : evw P (.found true) = 0 := by simp [evw, ind, hP]

theorem wsum3 {ι : Type} (f : ι → ℝ≥0∞) (X Y Z X' Y' Z' : ι → ℝ≥0∞) (a1 a2 a3 b1 b2 b3 : ℝ≥0∞)
    (h : ∀ r, a1 * X r + a2 * Y r + a3 * Z r ≤ b1 * X' r + b2 * Y' r + b3 * Z' r) :
    a1 * ∑' r, f r * X r + a2 * ∑' r, f r * Y r + a3 * ∑' r, f r * Z r ≤
      b1 * ∑' r, f r * X' r + b2 * ∑' r, f r * Y' r + b3 * ∑' r, f r * Z' r := by
  simp only [← wsum_mul, ← wsum_add]
  exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (h r) (f r)

variable {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'} {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool}
  {k q d n : ℕ}
theorem at_pterm (hs : Sits L E A o c a k q d n) (hit stop : L.σ → Q → Prop) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (φ g e) :
    (pterm L A i hit stop w φ).at E g e = ∑' r, first L E i g e r *
      fm (tab E g) (sure E g) (weak L.host L.last hit stop w (A.tree r.1.1) r.1.2) φ A.start r.2 :=
  at_after hs (fun y => caps_weak L.host L.last hit stop hw hw1 (hs.counts.2 y.1) (fun f s u => served hs.pointwise f s u) y.2) φ g e
theorem val_pterm (hit stop : L.σ → Q → Prop) (w : ℝ) (P : Verdict α' → Prop) :
    (pterm L A i hit stop w (ind P)).val E L.ν = .ofReal (chance L E i (tested L A hit stop w) P) := val_pr E L.ν _ P

/-- The linear bound for two passes, on chances. -/
theorem chance_pair (F : Fits L E A o c a k q d n) (hit stop : L.σ → Q → Prop) {w w' : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hw' : 0 ≤ w')
    (hw1' : w' < 1) {P : Verdict α' → Prop} (hP : ¬ P (.found true)) {τ lam : ℝ} (hτ : 0 < τ) (hl : 0 < lam) :
    outcome L E i A hit stop w P + (1 + 1 / τ) * (found L E i A hit stop w + found L E i A hit stop w') ≤
      (1 + τ) * outcome L E i A hit stop w' P + (1 + 1 / τ) * ((1 - w * w') *
        (lam / (1 - w ^ 2) * found L E i A hit stop w + 1 / (lam * (1 - w' ^ 2)) * found L E i A hit stop w')) := by
  have a2 : 0 < 1 - w ^ 2 := by nlinarith
  have b2 : 0 < 1 - w' ^ 2 := by nlinarith
  have c0 : 0 < 1 - w * w' := by nlinarith
  set c1 : ℝ := (1 + 1 / τ) * ((1 - w * w') * (lam / (1 - w ^ 2)))
  set c2 : ℝ := (1 + 1 / τ) * ((1 - w * w') * (1 / (lam * (1 - w' ^ 2))))
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have li := F.lift33 ![pterm L A i hit stop w (evw P), pterm L A i hit stop w (isFound true), pterm L A i hit stop w' (isFound true)]
    ![pterm L A i hit stop w' (evw P), pterm L A i hit stop w (isFound true), pterm L A i hit stop w' (isFound true)]
    ![1, .ofReal (1 + 1 / τ), .ofReal (1 + 1 / τ)] ![.ofReal (1 + τ), .ofReal c1, .ofReal c2] fun E' hs g e => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, at_pterm hs hit stop hw hw1.le, at_pterm hs hit stop hw' hw1'.le]
      exact wsum3 _ _ _ _ _ _ _ _ _ _ _ _ _ fun r => by
        simpa only [one_mul] using pair_table (tab E' g) (sure E' g) L.host L.last hit stop hw hw1 hw' hw1' hτ hl (evw_le P)
          (evw_found hP) (hs.counts.2 r.1.1) A.start r.1.2 r.2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul] at li
  rw [show pterm L A i hit stop w (evw P) = pterm L A i hit stop w (ind _) from rfl, val_pterm,
    show pterm L A i hit stop w' (evw P) = pterm L A i hit stop w' (ind _) from rfl, val_pterm,
    show pterm L A i hit stop w (isFound true) = pterm L A i hit stop w (ind _) from rfl, val_pterm,
    show pterm L A i hit stop w' (isFound true) = pterm L A i hit stop w' (ind _) from rfl, val_pterm] at li
  have p0 := pr_nonneg (E.law (aside L.ν ((tested L A hit stop w).shadow i))) P
  have p1 := pr_nonneg (E.law (aside L.ν ((tested L A hit stop w').shadow i))) P
  have f0 := pr_nonneg (E.law (aside L.ν ((tested L A hit stop w).shadow i))) (· = .found true)
  have f1 := pr_nonneg (E.law (aside L.ν ((tested L A hit stop w').shadow i))) (· = .found true)
  simp only [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / τ), ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + τ),
    ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2] at li
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at li
  unfold outcome found
  simp only [c1, c2] at li
  linarith [li]

/-- The linear bound between no test and the pass w, on chances, both ways. -/
theorem chance_last (F : Fits L E A o c a k q d n) (hit stop : L.σ → Q → Prop) {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)
    {P : Verdict α' → Prop} (hP : ¬ P (.found true))
    {τ b : ℝ} (hτ : 0 < τ) (hb : (d : ℝ) < b) (back : Bool) :
    outcome L E i A hit stop (if back then w else 1) P ≤ (1 + τ) * outcome L E i A hit stop (if back then 1 else w) P +
      (1 + 1 / τ) * (b * ((1 - w) ^ 2 / (1 - w ^ 2))) * found L E i A hit stop w := by
  have a2 : 0 < 1 - w ^ 2 := by nlinarith
  have b0 : 0 < b := lt_of_le_of_lt (Nat.cast_nonneg d) hb
  set c1 : ℝ := (1 + 1 / τ) * (b * ((1 - w) ^ 2 / (1 - w ^ 2)))
  have hc1 : 0 ≤ c1 := by positivity
  have pass (x : Bool) : 0 ≤ (if x then w else 1) ∧ (if x then w else 1) ≤ 1 := by cases x <;> simp [hw, hw1.le]
  have pass' (x : Bool) : 0 ≤ (if x then 1 else w) ∧ (if x then 1 else w) ≤ 1 := by cases x <;> simp [hw, hw1.le]
  have li := F.lift33 ![pterm L A i hit stop (if back then w else 1) (evw P), pterm L A i hit stop w (isFound true),
      pterm L A i hit stop w (isFound true)]
    ![pterm L A i hit stop (if back then 1 else w) (evw P), pterm L A i hit stop w (isFound true), pterm L A i hit stop w (isFound true)]
    ![1, 0, 0] ![.ofReal (1 + τ), .ofReal c1, 0] fun E' hs g e => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, at_pterm hs hit stop (pass back).1 (pass back).2, at_pterm hs hit stop (pass' back).1 (pass' back).2,
        at_pterm hs hit stop hw hw1.le]
      exact wsum3 _ _ _ _ _ _ _ _ _ _ _ _ _ fun r => by
        simpa only [one_mul, zero_mul, add_zero] using last_table (tab E' g) (sure E' g) L.host L.last hit stop hw hw1 hτ
          (hs.counts.2 r.1.1) hb (evw_le P) (evw_found hP) A.start r.1.2 r.2 back
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul, zero_mul, add_zero] at li
  rw [show pterm L A i hit stop (if back then w else 1) (evw P) = pterm L A i hit stop _ (ind _) from rfl, val_pterm,
    show pterm L A i hit stop (if back then 1 else w) (evw P) = pterm L A i hit stop _ (ind _) from rfl, val_pterm,
    show pterm L A i hit stop w (isFound true) = pterm L A i hit stop w (ind _) from rfl, val_pterm] at li
  have p1 := pr_nonneg (E.law (aside L.ν ((tested L A hit stop (if back then 1 else w)).shadow i))) P
  have f0 := pr_nonneg (E.law (aside L.ν ((tested L A hit stop w).shadow i))) (· = .found true)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at li
  unfold outcome found
  exact li

theorem sqrt_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) : √(√x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
theorem bound_eq (y y' : ℝ) {F F' : ℝ} (hF : 0 ≤ F) (hF' : 0 ≤ F') :
    √(2 * ((1 - Real.tanh y * Real.tanh y') / √((1 - Real.tanh y ^ 2) * (1 - Real.tanh y' ^ 2)) - 1) * √(F * F')) =
      2 * Real.sinh (|y - y'| / 2) * (F * F') ^ (1 / 4 : ℝ) := by
  have s0 : 0 ≤ 2 * Real.sinh (|y - y'| / 2) := by
    have : 0 ≤ Real.sinh (|y - y'| / 2) := Real.sinh_nonneg_iff.2 (by positivity)
    positivity
  rw [tanh_ratio, cosh_sub_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq s0, sqrt_sqrt_rpow (mul_nonneg hF hF')]

theorem chance_le_one {β} (B : Over L β) (P : β → Prop) : Puncture.chance L E i B P ≤ 1 := pr_le_one _ _
theorem chance_nonneg {β} (B : Over L β) (P : β → Prop) : 0 ≤ Puncture.chance L E i B P := pr_nonneg _ _

theorem pairwise : Pairwise := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop y y' P hP hy hy'
  have w0 := tanh_nonneg_p hy; have w1 := tanh_lt_one_p y
  have w0' := tanh_nonneg_p hy'; have w1' := tanh_lt_one_p y'
  set Fy := Puncture.chance L E i (tested L A hit stop (Real.tanh y)) (· = .found true) with hFy
  set Fy' := Puncture.chance L E i (tested L A hit stop (Real.tanh y')) (· = .found true) with hFy'
  have F0 : 0 ≤ Fy := chance_nonneg _ _
  have F0' : 0 ≤ Fy' := chance_nonneg _ _
  have one := pair_real (chance_nonneg _ _) F0 F0' w0 w1 w0' w1' fun τ hτ lam hl =>
    chance_pair F hit stop w0 w1 w0' w1' hP hτ hl
  have two := pair_real (chance_nonneg _ _) F0' F0 w0' w1' w0 w1 fun τ hτ lam hl =>
    chance_pair F hit stop w0' w1' w0 w1 hP hτ hl
  rw [bound_eq y y' F0 F0'] at one
  rw [bound_eq y' y F0' F0, abs_sub_comm, mul_comm Fy' Fy] at two
  exact near2_of (chance_nonneg _ _) (chance_le_one _ _) (chance_nonneg _ _) (chance_le_one _ _) one two

theorem last : Last := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop y P hP hy
  have w0 := tanh_nonneg_p hy; have w1 := tanh_lt_one_p y
  have F0 := chance_nonneg (L := L) (E := E) (i := i) (tested L A hit stop (Real.tanh y)) (· = .found true)
  have cr := exp_ratio y
  have c0 : 0 ≤ (1 - Real.tanh y) ^ 2 / (1 - Real.tanh y ^ 2) := by rw [cr]; positivity
  have root (back : Bool) : √(outcome L E i A hit stop (if back then Real.tanh y else 1) P) ≤
      √(outcome L E i A hit stop (if back then 1 else Real.tanh y) P) +
        √(d * ((1 - Real.tanh y) ^ 2 / (1 - Real.tanh y ^ 2)) * found L E i A hit stop (Real.tanh y)) :=
    last_real (chance_nonneg _ _) c0 F0 fun τ hτ b hb => by
    have := chance_last (i := i) F hit stop w0 w1 hP hτ hb back
    rw [mul_assoc] at this; exact this
  have e : √(d * ((1 - Real.tanh y) ^ 2 / (1 - Real.tanh y ^ 2)) * found L E i A hit stop (Real.tanh y)) =
      √d * Real.exp (-y) * √(found L E i A hit stop (Real.tanh y)) := by
    rw [cr, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
      show Real.exp (-(2 * y)) = Real.exp (-y) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf, Real.sqrt_sq (Real.exp_pos _).le]
  have r1 := root false
  have r2 := root true
  simp only [Bool.false_eq_true, if_false, if_true] at r1 r2
  rw [e] at r1 r2
  exact near2_of (chance_nonneg _ _) (chance_le_one _ _) (chance_nonneg _ _) (chance_le_one _ _) r1 r2

theorem near2_trans' {a b c x y : ℝ} (h : Near2 a b x) (h' : Near2 b c y) : Near2 a c (y + x) := by
  rw [add_comm]; exact near2_trans h h'
theorem walk : Walk := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop s J P hP hs
  have chain : ∀ m : ℕ, Near2 (outcome L E i A hit stop (Real.tanh (m * s)) P) (outcome L E i A hit stop 0 P)
      (∑ j ∈ Finset.range m, 2 * Real.sinh (s / 2) *
        (found L E i A hit stop (Real.tanh ((j + 1 : ℕ) * s)) * found L E i A hit stop (Real.tanh (j * s))) ^ (1 / 4 : ℝ)) := by
    intro m
    induction m with
    | zero => simpa using near2_refl (outcome L E i A hit stop 0 P)
    | succ m ih =>
      have step := pairwise I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop ((m + 1 : ℕ) * s) (m * s) P hP (by positivity)
        (by positivity)
      have ab : |((m + 1 : ℕ) : ℝ) * s - m * s| / 2 = s / 2 := by
        rw [show ((m + 1 : ℕ) : ℝ) * s - m * s = s by push_cast; ring, abs_of_pos hs]
      rw [ab] at step
      rw [Finset.sum_range_succ]
      exact near2_trans' step ih
  have l := last I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop (J * s) P hP (by positivity)
  exact near2_trans' l (chain J)
end Quantum.Weak
