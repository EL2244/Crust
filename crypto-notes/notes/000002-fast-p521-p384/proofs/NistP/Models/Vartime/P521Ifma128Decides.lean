import NistP.Models.Vartime.P521Ifma128
import NistP.Protocol.Decides

/-!
# P-521, IFMA-128 design, variable time: when the sum of a list of steps gives up

The model of `NistP.Models.Vartime.P521Ifma128` returns `Z = 0` only for the empty list, for more than 176 steps, or at an
exceptional addition. Like that model, this has the values of the method where its guesses of carries are right.
-/
set_option exponentiation.threshold 300

namespace NistP.Models.Vartime.P521Ifma128
open NistP.Formulas NistP.Vartime

open private two three from NistP.Models.Vartime.P521Ifma128

/-- An ordinary addition gives a state. -/
private theorem add_ordinary {A E : P521.Point} {s : List F} {q} (h : IsState A s) (hE : IsEntry E q) (neg : Bool)
    (hne : A ≠ sgn neg • E ∧ A ≠ -(sgn neg • E)) : IsState (-A - sgn neg • E) (add s (signed neg q)) := by
  obtain ⟨w, v, z, ρ, W, rfl, x, y, r, hz, e₁, e₂, -⟩ := h
  obtain ⟨a, b, r', rfl⟩ := hE
  obtain ⟨w', v', z', ρ', E', _, e⟩ := madd_two_lane_scaled_9m3s.shape w v z (6 * a) (if neg then -(36 * b) else 36 * b)
  have hT : Rep.aff (sgn neg • E) a (if neg then -b else b) := by
    cases neg
    · exact ⟨a, b, by simpa [sgn] using r', rfl, rfl⟩
    · exact ⟨a, -b, by simpa [sgn] using r'.neg, rfl, rfl⟩
  have hy : (if neg then -(36 * b) else 36 * b) = 36 * if neg then -b else b := by cases neg <;> simp
  exact ⟨_, _, _, _, _, congrArg (List.take 5) e,
    (madd_two_lane_scaled_9m3s.correct two three ⟨x, y, r, hz, e₁, e₂⟩ hT rfl hy e hne.1 hne.2).1⟩

private theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

/-- Multiples by units of two points are equal or opposite only if the points are. -/
private theorem units_ne {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) {X Y : P521.Point}
    (h : X ≠ Y ∧ X ≠ -Y) : u • X ≠ v • Y ∧ u • X ≠ -(v • Y) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [one_smul, neg_smul, neg_neg] <;>
    refine ⟨fun e => ?_, fun e => ?_⟩
  all_goals first | exact h.1 (by simpa using e) | exact h.2 (by simpa using e) |
    exact h.1 (neg_injective (by simpa using e)) | exact h.2 (by rw [← neg_neg X]; exact congrArg Neg.neg (by simpa using e))

private theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

private theorem unit3 (a b : Bool) : sgn a * sgn b * sgn a = 1 ∨ sgn a * sgn b * sgn a = -1 := by
  cases a <;> cases b <;> simp [sgn]

/-- STATUS: P-521, IFMA-128 design: the loop of the model with entries that are right gives `Z ≠ 0` for every rising, non-empty list
of steps without an exceptional addition. The model has the method's values where its guesses of carries are right. -/
theorem run_decides {c : F} (hc : 18 * c = 1) {T : ℕ → P521.Point} {steps : List PosStep} (hr : rising steps)
    (hne : steps ≠ []) {q : ℕ → F × F}
    (hq : ∀ i < steps.length, IsEntry (sgn (steps.getD i default).neg • (steps.getD i default).operand T) (q i))
    (hx : ¬ Exceptional T steps) : (run c q steps).2.2 ≠ 0 := by
  have hl := List.length_pos_iff.2 hne
  have ho := ordinary_of_not_exceptional hr hx
  set col := fun i => (steps.getD i default).operand T
  set acc := accBefore T steps
  have key : ∀ m < steps.length, Ordinary (stepGap steps) col acc m → ∀ s : List F × Bool,
      IsState (sgn s.2 • (acc m + col m)) s.1 →
      let o := loop (stepGap steps) q (fun i => (steps.getD i default).neg) m s
      IsState (sgn o.2 • (acc 0 + col 0)) o.1 := by
    intro m
    induction m with
    | zero => exact fun _ _ _ h => h
    | succ m ih =>
      intro hm hom s h
      have hd := double_ok h (stepGap steps m)
      rw [smul_comm, ← hom.next m (by omega)] at hd
      have o := add_ordinary hd (hq m (by omega)) ((steps.getD m default).neg ^^ s.2) (by
        rw [smul_smul, sgn_xor]
        exact units_ne (sgn_cases _) (unit3 _ _) (hom.ne m (by omega)))
      refine ih (by omega) hom.mono (_, _) ?_
      have eq : sgn (!s.2) • (acc m + col m) = -(sgn s.2 • acc m) -
          sgn ((steps.getD m default).neg ^^ s.2) • sgn (steps.getD m default).neg • (steps.getD m default).operand T := by
        have hs := sgn_mul_self (steps.getD m default).neg
        have hb : sgn (!s.2) = -sgn s.2 := by cases s.2 <;> rfl
        simp only [col, sgn_xor, hb]
        linear_combination (norm := module) (sgn s.2 * hs) • (steps.getD m default).operand T
      rw [eq]; exact o
  have start_ok : IsState (sgn true • (acc (steps.length - 1) + col (steps.length - 1)))
      (start c (signed (steps.getD (steps.length - 1) default).neg (q (steps.length - 1)))) := by
    have h0 : acc (steps.length - 1) = 0 := accBefore_last T steps
    rw [h0, zero_add]
    obtain ⟨x, y, a, e⟩ := hq _ (Nat.sub_lt hl one_pos)
    simp only [col]
    rw [e]
    revert a
    cases (steps.getD (steps.length - 1) default).neg <;> intro a
    · exact ⟨_, _, _, _, _, rfl, x, -y, by simpa [sgn] using a.neg, two, by simp only [signed]; linear_combination -24 * x * hc,
        by simp [signed]; linear_combination 8 * y * hc, by simp only [signed]; linear_combination -48 * x ^ 2 * (18 * c + 1) * hc⟩
    · exact ⟨_, _, _, _, _, rfl, x, y, by simpa [sgn] using a, two, by simp only [signed]; linear_combination -24 * x * hc,
        by simp [signed]; linear_combination 8 * y * hc, by simp only [signed]; linear_combination -48 * x ^ 2 * (18 * c + 1) * hc⟩
  obtain ⟨w, v, z, ρ, E, e, x, y, p, hz, -⟩ := double_ok (key _ (Nat.sub_lt hl one_pos) ho (_, true) start_ok)
    (steps.getD 0 default).pos
  have : (run c q steps).2.2 = (double^[(steps.getD 0 default).pos] (loop (stepGap steps) q
      (fun i => (steps.getD i default).neg) (steps.length - 1)
      (start c (signed (steps.getD (steps.length - 1) default).neg (q (steps.length - 1))), true)).1).getD 2 0 := rfl
  have e' := congrArg (fun l : List F => l.getD 2 0) e
  simp only [List.getD_cons_succ, List.getD_cons_zero] at e'
  rw [this]
  exact e'.trans_ne hz

variable {inv : F → F} {p₀ p₁ : F × F} {g h : ℕ → F × F} {P₀ P₁ : P521.Point}

/-- STATUS: P-521, IFMA-128 design, variable time: if the constant tables and the inversion are right, then for finite points and
a list of at most 176 steps that passes the check, is not empty and has no exceptional addition, the field-level model
gives `Z ≠ 0`. The model has the method's values where its guesses of carries are right. -/
theorem coreSum_decides {c : F} (h18 : 18 * c = 1) (hi : ∀ a ≠ 0, inv a * a = 1) {two : Bool}
    (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2) (hc : Constants g h) {steps : List PosStep}
    {ks : List ℤ} (hs : checkSteps [16, if two then 16 else 0, 128, 64] ks steps) (hne : steps ≠ [])
    (hl : steps.length ≤ 176) (hx : ¬ Exceptional (tables 260 P₀ P₁) steps) :
    (coreSum inv p₀ p₁ g h c two steps).2.2 ≠ 0 := by
  have hr : rising steps := by
    simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.1.1.2
  simp only [coreSum, hne, show ¬ 176 < steps.length by omega, or_false, ite_false]
  refine run_decides h18 hr hne (fun i hl => ?_) hx
  have hmem : steps.getD i default ∈ steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  have b := ((runSteps_of_check hs hne (tables 260 P₀ P₁)).1 _ hmem).2
  generalize steps.getD i default = s at *
  have : IsEntry ((2 * (s.index : ℤ) + 1) • tables 260 P₀ P₁ s.table)
      (entry inv p₀ (if two then p₁ else p₀) g h s.table s.index) := by
    cases two
    · have := entry_ok hi h₀ h₀ hc (t := s.table) (i := s.index) (by
        rcases hs : s.table with _ | _ | _ | _ | _ <;> simp_all)
      rcases hs : s.table with _ | _ | _ | _ | _ <;> simp_all [tables]
    · exact entry_ok hi h₀ (h₁ rfl) hc b
  convert this using 1
  rw [PosStep.operand, PosStep.digit, smul_smul]
  cases s.neg <;> simp [sgn]

end NistP.Models.Vartime.P521Ifma128
