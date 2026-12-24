import NistP.Models.Vartime.Sum
import NistP.Protocol.Decides

/-!
# Sums of public multiples on field elements: when they give up

The model of `NistP.Models.Vartime.Sum` returns `Z = 0` on a list that passes the check only if it is empty or at an
exceptional addition.
-/
namespace NistP.Models.Vartime
open NistP.Formulas NistP.Vartime

variable {C : Curve} {make : C.F → C.F → C.F → List C.F} {two : Bool} {p₀ p₁ : C.F × C.F} {g h : ℕ → C.F × C.F}
  {P₀ P₁ : C.Point} {w ng nh : ℕ}

theorem frame_two_torsion {f : C.F} (hf : f ≠ 0) :
    ∀ P ∈ (frameHom (a := (-3 : C.F)) (b := C.b) hf).range, P + P = 0 → P = 0 := by
  rintro _ ⟨P, rfl⟩ e
  rw [← map_add, frameHom_eq_zero] at e
  rw [Curve.eq_zero_of_add_self e, map_zero]

theorem getD_mem {steps : List PosStep} {i : ℕ} (hi : i < steps.length) : steps.getD i default ∈ steps := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

open private loop_eq from NistP.Models.Vartime.Sum in
private theorem lastState_ne (hm : MakesTables make) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2)
    (hc : Constants w ng nh g h) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, ng, nh] ks steps) (hne : steps ≠ [])
    (hx : ¬ Exceptional (tables w P₀ P₁) steps) (b : Bool) :
    (lastState make two p₀ p₁ g h b steps).1.2.2.1 * frame make two p₀ p₁ ≠ 0 := by
  have hf : frame make two p₀ p₁ ≠ 0 := (entry_ok hm h₀ h₁ hc (t := 0) (i := 0) (by simp)).over.2
  refine mul_ne_zero ?_ hf
  have h2 := C.two_ne_zero_F
  have hl := List.length_pos_iff.2 hne
  have hr : rising steps := by
    simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.1.1.2
  let T := fun t => frameHom hf (tables w P₀ P₁ t)
  have key : ∀ i < steps.length, IsAff ((steps.getD i default).operand T)
      (operand make two p₀ p₁ g h (steps.getD i default)).1
      ((operand make two p₀ p₁ g h (steps.getD i default)).2 / 2) := fun i hi => by
    obtain ⟨x, y, a, ex, ey⟩ := affN_frameHom (entry_ok hm h₀ h₁ hc
      ((runSteps_of_check hs hne (tables w P₀ P₁)).1 _ (getD_mem hi)).2)
    replace a : IsAff (frameHom hf _) x y := a
    generalize steps.getD i default = s at *
    rw [operand, PosStep.operand, ← map_zsmul, PosStep.digit, ex, ey]
    cases s.neg
    · rw [show (if false = true then -(2 * y) else 2 * y) / 2 = y by simp [h2]]
      exact_mod_cast a
    · rw [show (if true = true then -(2 * y) else 2 * y) / 2 = -y by simp [neg_div, h2], ite_eq_left rfl, neg_zsmul,
        map_neg]
      exact_mod_cast a.neg
  let o := tangentOps (-3 * frame make two p₀ p₁ ^ 4) ((C.b : C.F) * frame make two p₀ p₁ ^ 6) h2
  have d : o.Decisive (frameHom hf).range := tangentOps_decisive h2 (frame_two_torsion hf)
  have mem (i) : accBefore T steps i + (steps.getD i default).operand T ∈ (frameHom hf).range :=
    have one (t) : T t ∈ (frameHom hf).range := ⟨_, rfl⟩
    add_mem (sum_mem fun _ _ => zsmul_mem (zsmul_mem (one _) _) _) (zsmul_mem (one _) _)
  have er : lastState make two p₀ p₁ g h b steps = o.dblsBit _ (o.runDown _ _ _ _) :=
    congrArg (doublings _) (loop_eq _ _)
  rw [er]
  refine (fun r : _ ∧ _ => d.dbls _ (TurnOps.signed_mem (mem 0) _) r.2 r.1) (d.runDown (ordinary_of_not_exceptional hr
    fun e => hx (e.of_map _ (frameHom_injective hf))) (fun i _ => mem i) (fun i hi => key i (by omega)) ?_ ?_)
  swap; · exact one_ne_zero
  have a := key _ (Nat.sub_lt hl one_pos)
  rw [accBefore_last, zero_add]
  cases b
  · exact ⟨_, _, a, by simp, by simp; field_simp, fun _ => by simp only; ring⟩
  · exact ⟨_, _, a.neg, by simp, by simp; field_simp, fun _ => by simp only; ring⟩

/-- STATUS: Variable-time sums, for either curve, finite points, right constant tables and a right routine for the
tables of the points: for a list of steps that passes the check, is not empty and has no exceptional addition, the field-level model gives `Z ≠ 0`, in both ways
of handling signs. -/
theorem coreSum_decides (hm : MakesTables make) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2)
    (hc : Constants w ng nh g h) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, ng, nh] ks steps) (hne : steps ≠ [])
    (hx : ¬ Exceptional (tables w P₀ P₁) steps) :
    (coreSum make two p₀ p₁ g h steps).2.2 ≠ 0 ∧ (coreSumSigned make two p₀ p₁ g h steps).2.2 ≠ 0 := by
  simp only [coreSum, coreSumSigned, hne, ite_false]
  exact ⟨lastState_ne hm h₀ h₁ hc hs hne hx _, lastState_ne hm h₀ h₁ hc hs hne hx _⟩

end NistP.Models.Vartime
