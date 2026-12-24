import LargeFew.Proof.Wire.Locks.Rare

/-! # Keys, bodies and locks -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Function Classical Locks
open MoulinCores (Blur)
open scoped ENNReal
namespace Locks
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Signer}
theorem flip {α β : Type} {μ : PMF α} {μ' : PMF β} {f : α → Prop} {g : β → Prop} (c : Coupled (fun a b => f a = g b) 1 0 μ μ') :
    mean μ' (fun b => ind (g b)) ≤ mean μ fun a => ind (f a) := by
  have := c (fun a => ind (¬ f a)) (fun b => ind (¬ g b)) (fun _ => ind_le_one _) fun a b e => by rw [e]
  rw [one_mul, add_zero] at this
  refine ENNReal.le_of_add_le_add_right (mean_ind_ne_top μ fun a => ¬ f a) ?_
  rw [mean_ind_add_not, ← mean_ind_add_not μ' g]
  exact add_le_add_right this _
theorem fresh_le (D : Prog (Sum.Post R) Sum.Post.Reply Prop) :
    win (Sum.fresh C Cs) ({}, fun _ => none) D ≤ ends (eager C Cs) ({}, fun _ => none) D (pure ·.1) := by
  rw [ends_blur (blur_eager C Cs), ends, lazy_bind]
  simp only [lazy_ret]
  have := lifted_coupled (K := fun _ => none) (T := fun _ => none) (D.serve (Sum.fresh C Cs) ({}, fun _ => none)) fun _ => rfl
  rw [via_serve] at this
  exact flip (this.mono (fun _ _ e => congrArg Prod.fst e.1) le_rfl le_rfl)
theorem second_leak (x : Sum.Post R) (s : St R) (e : s.leak = fun _ => none) : Leaves (fun r => r.2.leak = fun _ => none) (secondBoard C Cs x s) := by
  by_cases z : ∃ j v y d, x = .step j v y d
  · obtain ⟨j, v, y, _ | d, rfl⟩ := z
    · exact fun _ => leaves_seq (bodiesBy ownSpot v j) fun _ => (update_eq_self ..).trans e
    · rw [secondBoard, last_eq]
      refine leaves_seq _ fun f => leaves_bind (leaves_mid f.2 v) fun T n => ?_
      simpa using leaves_bind (f := pure) (leaves_rest s y d f T) fun r c => c.2.2.2.1.trans (by rw [n, Option.none_or, update_eq_self, e])
  · simpa using leaves_bind (f := pure) (leaves_other (midKeys Cs) (byStreams C Cs) (fun j v y d h => z ⟨j, v, y, d, h⟩) s) fun r c => c.2.2.1.trans e
end Locks

theorem stepLocks : StepLocks := by
  intro p R C C' Cs D g u k F fair calls
  have : ∀ c : Cell R, Countable c.Val := fun c => by
    rcases c with ((_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _) | _ <;> infer_instance
  have mid := lift_mix (ν := Cell.law) (Soft := Soft) (D.serve (eager C Cs) ({}, fun _ => none) >>= (pure ·.1)) (D.serve (lateBoard C Cs) {} >>= (pure ·.1))
    (D.serve (secondBoard C Cs) {} >>= lost) (k / Fintype.card R.K) fun g => by
      have none' : ∀ r ∈ (lawWith (under (mix Cell.law Soft g) (secondBoard C Cs)) D ({}, fun _ => none)).support, r.2.1.leak = fun _ => none :=
        lawWith_inv (Inv := fun t : St R × Cells R => t.1.leak = fun _ => none) (fun x t e r hr => by
          obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact lawWith_leaves (second_leak x t.1 e) _ y hy) D rfl
      simp only [mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_serve]
      refine (late_le fair).trans (add_le_add_left ?_ _)
      rw [mean_add]
      refine add_le_add_right ((swap_le D).trans (mean_mono _ fun r m => ?_)) _
      rw [lost, none' r m, ← Locks.law, law_any, mean_pure]
  refine (fresh_le D).trans (mid.trans ?_)
  rw [add_assoc]
  refine add_le_add (late_lean F fair) (add_le_add ((second_le F fair).trans (rare F fair calls)) (ENNReal.div_le_div_right ?_ _))
  exact le_mul_of_one_le_left' (by norm_num)

end LargeFew.Wire
