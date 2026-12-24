import Graupel.Keygen.Whole.Statement.Stored
import Graupel.Keygen.Whole.Proof.Front
/-! # Key generation: both forms of the game as means over the engine's draw -/
noncomputable section
namespace Graupel.Keygen.Whole.Trials
open Classical Finset Function Common Early
open scoped ENNReal
variable {α : Type} (H : Host α) (N : ℕ) (C : Finset Party) (A : H.Adversary)
theorem chance_eq : .ofReal (H.chance N C A) = mean Drawn.law fun d => mean (lawWith (ro H.ν) (H.init >>= fun y =>
    (A y.1).serve (known N C H d.whole) (false, y.2) >>= fun r => H.last r.1 r.2.2) fun _ => none) fun r => ind r.1 := by
  rw [Host.chance, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ?_
  simp only [mean_lawWith_seq]
  refine (mean_lawWith_seq ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (mean_comm ..))
  exact (mean_lawWith_seq ..).trans (serve_early N C H _ _ _ _ _)
theorem trial_eq (test : Made → H.S → Prop) : .ofReal (H.trial N C A test) = mean Drawn.law fun d => mean (lawWith (ro H.ν)
    (H.init >>= fun y => (fun r => test d.made r.2.2) <$> (A y.1).serve (known N C H d.whole) (false, y.2)) fun _ => none)
      fun r => ind r.1 := by
  rw [Host.trial, Env.ofReal_pr, Env.law_true]
  exact (mean_pure ..).trans (mean_lawWith_sample_seq ..)
theorem made_mem {d : Drawn} (h : d ∈ Drawn.law.support) : d.made ∈ Made.law.support := by
  simp only [Drawn.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, m, _, -, _, -, _, -, _, -, rfl⟩ := h
  exact m
theorem chance_le {Q : H.S → Prop} {test : Made → H.S → Prop} (h : ∀ κ ∈ Made.law.support, ∀ s, Q s → test κ s) :
    Host.chance N C { H with last := fun _ s => pure (Q s) } A ≤ H.trial N C A test := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 (le_of_le_of_eq ?_ (trial_eq H N C A test).symm)
  refine (chance_eq { H with last := fun _ s => pure (Q s) } N C A).trans_le (mean_mono _ fun d hd => ?_)
  refine (mean_lawWith_seq ..).trans_le (le_of_le_of_eq (mean_mono _ fun y _ => ?_) (mean_lawWith_seq ..).symm)
  rw [show known N C { H with last := fun _ s => pure (Q s) } d.whole = known N C H d.whole from
    funext fun x => funext fun _ => by cases x <;> rfl]
  refine (mean_lawWith_seq ..).trans_le (le_of_le_of_eq (mean_mono _ fun r _ => ?_) (mean_lawWith_map ..).symm)
  exact (mean_pure ..).trans_le (ind_mono (h _ (made_mem hd) _))
end Graupel.Keygen.Whole.Trials
