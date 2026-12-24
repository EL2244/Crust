import Sylvanite.Spec.Math.Nizk.TailABasic
/-!
Evaluation and degree facts for `unplane` and `plane`, the round trip `unplane (plane U) = U` for U of degree at most
k + l, and completeness of the Tail A IOP under `Wf`.
-/
set_option linter.unusedSectionVars false
open Polynomial Finset
namespace Sylvanite.Nizk

namespace TailA

variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

theorem eval_unplane (P : Fin e → F[X]) (x : F) :
    (T.unplane P).eval (algebraMap F K x) = T.comb fun t => (P t).eval x := by
  simp [unplane, comb, eval_finsetSum, eval_map_algebraMap, aeval_algebraMap_apply,
    Algebra.smul_def, mul_comm]

theorem natDegree_unplane {P : Fin e → F[X]} {d : ℕ} (h : ∀ t, (P t).natDegree ≤ d) :
    (T.unplane P).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun t _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (h t))

theorem unplane_plane {U : K[X]} (h : U.natDegree ≤ k + l) : T.unplane (T.plane U) = U := by
  ext j
  simp only [unplane, finsetSum_coeff, coeff_C_mul, coeff_map, plane]
  by_cases hj : j < k + l + 1
  · simp only [ofFn_coeff_eq_val_of_lt _ hj]
    conv_rhs => rw [← T.comb_repr (U.coeff j)]
    simp [comb, Algebra.smul_def, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_lt hj)]

theorem eval_plane {U : K[X]} (h : U.natDegree ≤ k + l) (x : F) (t : Fin e) :
    (T.plane U t).eval x = T.basis.repr (U.eval (algebraMap F K x)) t := by
  conv_rhs => rw [← T.unplane_plane h, eval_unplane, repr_comb]

/-- Tail A is complete for every table. -/
theorem complete [Fintype F] [Fintype K] [Fintype X] {g : ℕ} (wf : T.Wf g) :
    T.iop.Complete fun _ _ => True := by
  intro st W c xs _ hl hok
  change xs.length = T.μ + 3 at hl
  have hr : (T.chalr xs).length = T.μ := by rw [length_chalr]; omega
  have h₀ : (U₀ c).natDegree ≤ k + l := ofFn_natDegree_le _
  have h₁ : (U₁ c).natDegree ≤ k + l := ofFn_natDegree_le _
  have hV := T.getV_transcript st W c hl
  have hd := T.natDegree_foldAll wf.mu_pos wf.cube hr (natDegree_rowW W c.ρ) h₀ h₁
  constructor
  · have key : ∀ j ≤ T.μ, claim (T.formT st (xs.getD 1 default) (T.chalγ xs)
        (getZ (T.iop.transcript st W c xs))) (T.iop.transcript st W c xs) (T.chalr xs) j =
        cubeSum T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs)))
          (tabW T.μ (rowW W c.ρ) (U₀ c) (U₁ c)) ((T.chalr xs).take j) := by
      intro j hj
      induction j with
      | zero =>
        rw [claim, List.take_zero, T.cubeSum_form wf.mu_pos wf.cube wf.cols, U₀_add_U₁, add_zero,
          T.getZ_transcript st W c hl]
        simp only [coeff_rowW]
      | succ j ih =>
        rw [claim, ih (by omega), T.getS_transcript st W c hl (by omega),
          chainStep_roundMsg (by simp; omega), take_succ_getD (by omega)]
    change T.final st _ xs = true
    simp only [final, decide_eq_true_eq]
    rw [key _ le_rfl, List.take_of_length_le hr.le, cubeSum_full hr, hV, ofFn_toFn hd]
  · intro i _
    have hne := eqv_ne_zero hr (T.chalr_ne (st := st)
      (ms := fun i => (T.iop.transcript st W c xs).take (i + 1))
      fun i hi => hok i (by change i < T.μ + 3; omega)) 0
    change T.derive st _ xs i (fun r => (T.rows W c (.inl r)).eval (T.pt i)) =
      leafAt (T.rows W c) c.M (T.pt i)
    simp only [derive]
    rw [hV, ofFn_toFn hd, T.eval_foldAll wf.mu_pos wf.cube hr, T.getC_transcript st W c hl]
    have e1 : (T.comb fun t => (T.rows W c (.inl (.inr t))).eval (T.pt i)) =
        (U₁ c).eval (algebraMap F K (T.pt i)) := by
      simp only [rows, T.eval_plane h₁, comb_repr]
    have e2 : ∀ a b u : K, (eqv T.μ (T.chalr xs) 0)⁻¹ * (a + eqv T.μ (T.chalr xs) 0 * u + b - a - b)
        = u := fun a b u => by field_simp; ring
    rw [e1]
    simp only [rows, e2]
    rw [← fillLeaf_degMsg (Γ := T.chalΓ xs) (T.natDegree_rows W c)]
    congr 1
    funext r
    rcases r with (r | t) | t <;> simp [rows, T.eval_plane h₀]

end TailA
end Sylvanite.Nizk
