import Sylvanite.Spec.Lemmas.Math.Nizk.TailBAlg
import Sylvanite.Spec.Lemmas.Math.Nizk.Decs
/-! Completeness of core and tail B. -/
open Polynomial ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk

namespace TailB
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Fintype F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq g : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

variable {T}
/-- Completeness of core and tail B. -/
theorem complete (wf : T.Wf g) : T.iop.Complete fun st W => T.quad.Holds st W := by
  intro st W c xs hW hx _
  obtain ⟨x₀, x₁, x₂, rfl⟩ := List.length_eq_three.1 hx
  set β := T.chalβ [x₀, x₁, x₂]
  set Γ := T.chalΓ [x₀, x₁, x₂]
  have hQ (j) : ofFn _ (toFn (dq + 1) (T.rowA c j + T.shifted (rowB c j) +
      T.body st x₁ (β j) (T.rowW W c.r))) =
      T.rowA c j + T.shifted (rowB c j) + T.body st x₁ (β j) (T.rowW W c.r) := by
    refine ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le ?_)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (T.natDegree_rows wf.ω_inj W c (.inr j)).trans (by have := wf.deg_lin; omega)
    · exact T.natDegree_shifted wf.shift_le fun s => natDegree_ofFn_le _ _
    · exact T.natDegree_body wf.ω_inj wf.deg_lin wf.deg_quad _ _ _
        fun i => T.natDegree_rowW wf.ω_inj _ _ _
  have ht : T.iop.transcript st W c [x₀, x₁, x₂] =
      [.c (degMsg Γ (T.rows W c) c.M), .z (T.front.proj st x₁ W),
       .q fun j => toFn _ (T.rowA c j + T.shifted (rowB c j) +
        T.body st x₁ (β j) (T.rowW W c.r))] := rfl
  have ex : [x₀, x₁, x₂].getD 1 default = x₁ := rfl
  rw [ht]
  refine ⟨?_, fun i _ => ?_⟩
  · simp only [iop, final, decide_eq_true_eq, ex]
    intro j
    change T.sumΩ (ofFn _ (toFn _ _)) = T.formT st x₁ (β j) (T.front.proj st x₁ W)
    rw [hQ, sumΩ_add, T.sumΩ_mask wf.k_ne, T.sumΩ_body wf.ω_inj st x₁ (β j) (T.front.proj st x₁ W)]
    simp only [T.eval_rowW wf.ω_inj]
    rw [(T.resid_eq_zero ..).2 ⟨rfl, hW⟩]
    simp
  · change fillLeaf Γ (degMsg Γ (T.rows W c) c.M) (T.pt i) _ = leafAt (T.rows W c) c.M (T.pt i)
    rw [← fillLeaf_degMsg (Γ := Γ) (T.natDegree_rows wf.ω_inj W c)]
    congr 1
    funext r
    rcases r with r | j
    · rfl
    · change (ofFn _ (toFn _ _)).eval _ - _ - T.bodyAt st x₁ (β j) _ _ = _
      rw [hQ]
      simp only [eval_add, eval_shifted, eval_body, iop, leafAt, rows]
      ring

end TailB
end Sylvanite.Nizk
