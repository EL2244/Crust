import Model.QM.Fam
/-! Search in superposition for a point with a rare value. -/
namespace Skel.Q.Srch
open Skel Skel.Dist Skel.Prog Skel.Q
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {R : Reg X Y}

variable {β τ : Rat}

theorem cut_pt (hτ : 0 < τ) {l : List Y} (hl : l.Nodup) (a c : Y) (v w : R.V) :
    lsum l (fun o => R.nrm fun b => (if a = o then v else fun _ => 0) b - (if c = o then w else fun _ => 0) b) ≤
      (1 + τ⁻¹) * R.nrm (fun b => v b - w b) + (if a = c then 0 else (1 + τ) * 4) * R.nrm w := by
  have n1 := R.nrm_nonneg fun b => v b - w b
  have n2 := R.nrm_nonneg w
  have i1 := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) n1
  have i2 := Rat.mul_nonneg (Rat.le_of_lt hτ) n2
  have z : R.nrm (fun _ => (0 : Rat) - 0) = 0 := (congrArg R.nrm (funext fun _ => by grind)).trans Reg.nrm_zero
  by_cases e : a = c
  · subst e
    have : lsum l (fun o => R.nrm fun b => (if a = o then v else fun _ => 0) b - (if a = o then w else fun _ => 0) b) ≤
        R.nrm fun b => v b - w b := by
      refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (fam_ite_le hl a n1)
      split
      · rfl
      · exact z
    rw [if_pos rfl]; grind
  · have : lsum l (fun o => R.nrm fun b => (if a = o then v else fun _ => 0) b - (if c = o then w else fun _ => 0) b) ≤
        lsum l fun o => (if a = o then R.nrm v else 0) + (if c = o then R.nrm w else 0) := lsum_le fun o _ => by
      by_cases p : a = o
      · rw [if_pos p, if_pos p, if_neg fun q => e (p.trans q.symm), if_neg fun q => e (p.trans q.symm), Rat.add_zero]
        exact le_of_eq' (congrArg R.nrm (funext fun _ => by grind))
      · by_cases q : c = o
        · rw [if_neg p, if_neg p, if_pos q, if_pos q, Rat.zero_add, Reg.nrm_sub_comm]
          exact le_of_eq' (congrArg R.nrm (funext fun _ => by grind))
        · rw [if_neg p, if_neg p, if_neg q, if_neg q, Rat.add_zero]; exact le_of_eq' z
    rw [lsum_add] at this
    have s1 := fam_ite_le hl a (R.nrm_nonneg v)
    have s2 := fam_ite_le hl c n2
    have s3 := Reg.nrm_near hτ v w
    rw [if_neg e]; grind
end Skel.Q.Srch
