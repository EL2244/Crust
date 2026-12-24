import NistP.Models.Vartime.P384Ifma128
import NistP.Protocol.Decides

/-!
# P-384, IFMA on two lanes, variable time: when the sum of a list of steps gives up

The model of `NistP.Models.Vartime.P384Ifma128` returns `Z = 0` only for the empty list, for more than 120 steps, or at an
exceptional addition.
-/
namespace NistP.Models.Vartime.P384Ifma128
open NistP.Formulas NistP.Vartime

open private Zero sgn_odd sgn_sq step_sign rising_le six_ne from NistP.Models.Vartime.P384Ifma128

/-- An ordinary addition gives a state. -/
private theorem add_ordinary {A E : P384.Point} {s : List P384.F} {f : P384.F} {q} (h : IsState A s f)
    (hE : IsEntry E q f) (neg : Bool) (hne : A ≠ -(sgn neg • E) ∧ A ≠ - -(sgn neg • E)) :
    IsState (A - sgn neg • E) (add s q neg) f := by
  obtain ⟨m, v, z, a, W, rfl, x, y, r, hz, hf, e₁, e₂, -⟩ := h
  obtain ⟨third, ht⟩ := exists_inv' three_ne384
  obtain ⟨m', v', z', a', W', e⟩ := madd_six_unlagged.shape m v z q.1 (if neg then -q.2 else q.2)
  have hA : Rep.jac A (4 * m * third) (-(2 * v)) (2 * f * z) :=
    ⟨x, y, r, mul_ne_zero (mul_ne_zero two_ne384 hf) hz,
      by linear_combination third * e₁ + x * (2 * f * z) ^ 2 * ht, by linear_combination -e₂⟩
  have hT : Rep.jac (-(sgn neg • E)) (6 * q.1) (-(6 * if neg then -q.2 else q.2)) (6 * f) := by
    obtain ⟨x', y', r', hZ, ex, ey⟩ := hE
    cases neg
    · exact ⟨x', -y', by simpa [sgn] using r'.neg, hZ, ex, by simp [ey]⟩
    · exact ⟨x', y', by simpa [sgn] using r', hZ, ex, by simp [ey]⟩
  exact ⟨_, _, _, _, _, e, sub_eq_add_neg A _ ▸
    madd_six_unlagged.correct two_ne384 three_ne384 ht hA hT hf hz e hne.1 hne.2⟩

private theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

private theorem unit_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a * b = 1 ∨ a * b = -1) ∧ (-(a * b) = 1 ∨ -(a * b) = -1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Multiples by units of two points are equal or opposite only if the points are. -/
private theorem units_ne {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) {X Y : P384.Point}
    (h : X ≠ Y ∧ X ≠ -Y) : u • X ≠ -(v • Y) ∧ u • X ≠ - -(v • Y) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [one_smul, neg_smul, neg_neg] <;>
    refine ⟨fun e => ?_, fun e => ?_⟩
  all_goals first | exact h.1 (by simpa using e) | exact h.2 (by simpa using e) |
    exact h.1 (neg_injective (by simpa using e)) | exact h.2 (by rw [← neg_neg X]; exact congrArg Neg.neg (by simpa using e))

/-- STATUS: P-384, IFMA on two lanes: the loop of the model with entries that are right gives `Z ≠ 0` for every rising, non-empty list
of steps without an exceptional addition. -/
theorem run_decides {third quarter f : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1) {T : ℕ → P384.Point}
    {steps : List PosStep} (hr : rising steps) (hne : steps ≠ []) {q : ℕ → P384.F × P384.F}
    (hq : ∀ i < steps.length, IsEntry (sgn (steps.getD i default).neg • (steps.getD i default).operand T) (q i) f)
    (hf : f ≠ 0) (hx : ¬ Exceptional T steps) : (run third quarter f q steps).2.2 ≠ 0 := by
  have hl := List.length_pos_iff.2 hne
  have ho := ordinary_of_not_exceptional hr hx
  set flip := parity (steps.getD (steps.length - 1) default) with hflip
  set col := fun i => (steps.getD i default).operand T
  set acc := accBefore T steps
  have key : ∀ m < steps.length, Ordinary (stepGap steps) col acc m → ∀ s,
      IsState (-(sgn flip * sgn ((steps.getD m default).pos % 2 == 1)) • (acc m + col m)) s f →
      IsState (-(sgn flip * sgn ((steps.getD 0 default).pos % 2 == 1)) • (acc 0 + col 0))
        (loop (stepGap steps) q (fun i => parity (steps.getD i default) ^^ flip) m s) f := by
    intro m
    induction m with
    | zero => exact fun _ _ _ h => h
    | succ m ih =>
      intro hm hom s h
      have hd := doublings_ok h (stepGap steps m)
      have e := sgn_odd (steps.getD m default).pos (stepGap steps m)
      rw [show (steps.getD m default).pos + stepGap steps m = (steps.getD (m + 1) default).pos by
        have := rising_le hr m hm; unfold stepGap; omega] at e
      have hacc : (-2 : ℤ) ^ stepGap steps m • -(sgn flip * sgn ((steps.getD (m + 1) default).pos % 2 == 1)) •
          (acc (m + 1) + col (m + 1)) = -(sgn flip * sgn ((steps.getD m default).pos % 2 == 1)) • acc m := by
        have e' : (-2 : ℤ) ^ stepGap steps m * -(sgn flip * sgn ((steps.getD (m + 1) default).pos % 2 == 1)) =
            -(sgn flip * sgn ((steps.getD m default).pos % 2 == 1)) * 2 ^ stepGap steps m := by
          linear_combination (-sgn flip) * e
        rw [hom.next m (by omega), smul_smul, smul_smul, e']
      rw [hacc] at hd
      have hu := (unit_mul (sgn_cases flip) (sgn_cases ((steps.getD m default).pos % 2 == 1))).2
      have hv := (unit_mul (sgn_cases (parity (steps.getD m default) ^^ flip)) (sgn_cases (steps.getD m default).neg)).1
      have o := add_ordinary hd (hq m (by omega)) (parity (steps.getD m default) ^^ flip) (by
        simpa only [smul_smul] using units_ne hu hv (hom.ne m (by omega)))
      refine ih (by omega) hom.mono _ ?_
      have eq : -(sgn flip * sgn ((steps.getD m default).pos % 2 == 1)) • (acc m + col m) =
          -(sgn flip * sgn ((steps.getD m default).pos % 2 == 1)) • acc m -
            sgn (parity (steps.getD m default) ^^ flip) • sgn (steps.getD m default).neg •
              (steps.getD m default).operand T := by
        have hs := sgn_sq (steps.getD m default).neg
        simp only [col, parity, sgn_xor]
        linear_combination (norm := module)
          (sgn flip * sgn ((steps.getD m default).pos % 2 == 1) * hs) • (steps.getD m default).operand T
      rw [eq]; exact o
  have start_ok : IsState (-(sgn flip * sgn ((steps.getD (steps.length - 1) default).pos % 2 == 1)) •
      (acc (steps.length - 1) + col (steps.length - 1))) (start (q (steps.length - 1)) f) f := by
    obtain ⟨x, y, a, -, ex, ey⟩ := hq _ (Nat.sub_lt hl one_pos)
    have ex' : (q (steps.length - 1)).1 = 6 * x * f ^ 2 := mul_left_cancel₀ six_ne (by linear_combination ex)
    have ey' : (q (steps.length - 1)).2 = 36 * y * f ^ 3 := mul_left_cancel₀ six_ne (by linear_combination ey)
    refine ⟨_, _, _, _, _, rfl, x, -y, ?_, six_ne, hf, by rw [ex']; ring, by rw [ey']; ring, by rw [ex']; ring⟩
    have h0 : acc (steps.length - 1) = 0 := accBefore_last T steps
    rw [h0, zero_add, hflip, parity, sgn_xor, mul_assoc, sgn_sq, mul_one, neg_smul]
    exact a.neg
  obtain ⟨m, v, z, a, W, e, x, y, p, hz, -⟩ := doublings_ok (key _ (Nat.sub_lt hl one_pos) ho _ start_ok)
    (steps.getD 0 default).pos
  simp only [run, ← hflip, e, List.getD_cons_zero, List.getD_cons_succ]
  exact mul_ne_zero hf hz

variable {two : Bool} {p₀ p₁ : P384.F × P384.F} {g h : ℕ → P384.F × P384.F} {P₀ P₁ : P384.Point}

/-- STATUS: P-384, IFMA on two lanes, variable time: if the constant tables are right, then for finite points and a list of at
most 120 steps that passes the check, is not empty and has no exceptional addition, the field-level model gives `Z ≠ 0`. -/
theorem coreSum_decides {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1)
    (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) (hc : Constants g h) {steps : List PosStep}
    {ks : List ℤ} (hs : checkSteps [32, if two then 32 else 0, 256, 128] ks steps) (hne : steps ≠ [])
    (hl : steps.length ≤ 120) (hx : ¬ Exceptional (tables 192 P₀ P₁) steps) :
    (coreSum two p₀ p₁ g h third quarter steps).2.2 ≠ 0 := by
  have hr : rising steps := by
    simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.1.1.2
  simp only [coreSum, hne, show ¬ 120 < steps.length by omega, or_false, ite_false]
  refine run_decides h3 h4 hr hne (fun i hi => ?_) ?_ hx
  · have hmem : steps.getD i default ∈ steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have := entry_ok h₀ h₁ hc ((runSteps_of_check hs hne (tables 192 P₀ P₁)).1 _ hmem).2
    generalize steps.getD i default = s at *
    convert this using 1
    rw [PosStep.operand, PosStep.digit, smul_smul]
    cases s.neg <;> simp [sgn]
  · exact right_ne_zero_of_mul (entry_ok h₀ h₁ hc (t := 0) (i := 0) (by simp)).over.2

end NistP.Models.Vartime.P384Ifma128
