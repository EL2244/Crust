import MoulinCores.Proof.Close.Early
import MoulinCores.Proof.Close.Ratio
import MoulinCores.Proof.Close.Late
import MoulinCores.Proof.Close.Fresh

/-! # Hop 8 as a premise of `Common/KeyOnly` -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal

/-- Under a key that is not good, the late signer never holds a valid key. -/
theorem never_valid {p : Profile} (N : Counts) (ball : Seed → Out) {key : Key} (h : ¬ GoodKey key)
    (D : Prog (Ask p) (fun x => x.Reply × Writes) Prop) :
    ∀ r ∈ (lawWith (detached (late p N) (lateCaps N) ball key) D ({}, 0)).support, ¬ r.2.1.valid := by
  refine lawWith_inv (Inv := fun s : Late p × ℕ => ¬ s.1.valid) (fun x s hs r hr => ?_) D not_false
  have e : lateStep N key x s.1 = pure (x.refuse, s.1) := if_neg fun t => h t.1
  simp only [detached, e] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rw [mem_lawWith_pure.1 hy]; exact hs

theorem close (p : Profile) (N : Counts) (ok : p.Ok) :
    KeyOnly.Close (late p N) (lateCaps N) (fun _ => True) (chain [⟨smoothFactor ^ N.tries, 1, 0⟩]) := by
  intro ball key D _
  have k0 : 0 ≤ smoothFactor ^ N.tries := by
    have : bits 110 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have : 0 < bits 110 := Real.rpow_pos_of_pos (by norm_num) _
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  simp only [chain, Real.rpow_one, add_zero, ← mean_ind]
  by_cases good : GoodKey key
  · have e1 := congrArg (mean · ind) ((lateLazy p N ball key D good).trans (earlyLazy p N ball key.pub D).symm)
    simp only [mean_map] at e1
    have e2 := (e1.trans_le (earlySim p N ball key.pub D ok good.1))
    have e3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ind_ne_top _ _))
      ((mean_ind_mono _ fun r _ (t : r.1 ∧ r.2.1.valid) => t.1).trans e2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal k0] at e3
  · rw [(mean_ind_eq_zero _ _).2 fun r hr t => never_valid N ball good D r hr t.2]
    exact mul_nonneg k0 ENNReal.toReal_nonneg

end MoulinCores.Close

theorem MoulinCores.stepClose : MoulinCores.StepClose := fun p N ok => ⟨Close.close p N ok, Close.fresh, Close.light⟩
