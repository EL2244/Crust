import Common.Threshold.Statement
import Common.Laws
import Common.Tools.Prog
/-! # Comparing programs whose results are propositions

`Prog.Le p q` says that `p` ends in a true result at most as often as `q`, under every host and from each state. -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q α β γ σ : Type} {R : Q → Type}


/-- The result of `p` is true at most as often as that of `q`, whatever host answers the calls, from each state. -/
def Prog.Le (p q : Prog Q R Prop) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
  (lawWith h p s).toOuterMeasure {x | x.1} ≤ (lawWith h q s).toOuterMeasure {x | x.1}
namespace Prog.Le
theorem refl (p : Prog Q R Prop) : p.Le p := fun _ _ _ => le_rfl
theorem trans {p q r : Prog Q R Prop} (a : p.Le q) (b : q.Le r) : p.Le r := fun σ h s => (a σ h s).trans (b σ h s)
theorem ret {P P' : Prop} (hP : P → P') : (Prog.ret P : Prog Q R Prop).Le (.ret P') := fun σ h s => by
  simp only [lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp_all
theorem bind {p : Prog Q R β} {k k' : β → Prog Q R Prop} (hk : ∀ b, (k b).Le (k' b)) : (p.bind k).Le (p.bind k') :=
  fun σ h s => by
    simp only [lawWith_bind, PMF.toOuterMeasure_bind_apply]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (hk x.1 σ h x.2) _
/-- A certain proposition stays at most as likely after further steps whose every result it implies. -/
theorem ret_bind {P : Prop} {p : Prog Q R β} {k : β → Prog Q R Prop} (hk : ∀ b, (Prog.ret P).Le (k b)) :
    (Prog.ret P : Prog Q R Prop).Le (p.bind k) := fun σ h s => by
  rw [lawWith_bind, PMF.toOuterMeasure_bind_apply]
  calc (lawWith h (Prog.ret P) s).toOuterMeasure {x | x.1}
      = ∑' x, lawWith h p s x * (lawWith h (Prog.ret P) s).toOuterMeasure {x | x.1} := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by
        have := hk x.1 σ h x.2
        simpa only [lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq] using this) _
theorem pr {p q : Prog Q R Prop} (E : Env Q R) (hpq : p.Le q) : E.Pr p ≤ E.Pr q := by
  have key (r : Prog Q R Prop) : E.law r True = (E.start.bind fun s => lawWith E.answer r s).toOuterMeasure {x | x.1} := by
    rw [← PMF.toOuterMeasure_apply_singleton, Env.law, ← PMF.map_bind, PMF.toOuterMeasure_map_apply]
    congr 1; ext x; simp
  unfold Env.Pr
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [key, key, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hpq _ _ _) _
end Prog.Le
end Common
