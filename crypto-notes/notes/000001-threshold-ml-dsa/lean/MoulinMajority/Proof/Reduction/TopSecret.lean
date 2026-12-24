import Moulin.Proof.Chain.TopSecret
import MoulinMajority.Proof.Reduction.Secret
open Common.Hop
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open Shared.Gauss.Core (leaves_any support_fixed sis_eq checkSis)
theorem silent : Silent := fun C κ B h => by
  have a := leaves_run (oneKey C κ) (P' := (·.forgery = none)) h fun o _ e => by
    show Option.bind o.forgery _ = none; rw [e]; rfl
  have b := leaves_run (keyFree C) (P' := (·.1 = none)) a fun o _ e => by
    show Option.bind o.forgery _ = none; rw [e]; rfl
  have c := leaves_run (toSelfTarget C) (P' := (·.1 = [])) b fun o s e => by
    obtain ⟨f, g⟩ := o
    cases e
    show Leaves _ (upper (lastSis (none, g) s))
    unfold lastSis; cases s.named <;> rfl
  rw [sis_eq, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le _ _ (pure false) (pure false) 0 0 fun g => ?_).trans (by simp [lazy_pure])) zero_le)
  refine le_trans (le_of_eq ((PMF.apply_eq_zero_iff ..).2 fun hm => ?_)) zero_le
  refine nomatch support_fixed (E := (· = false)) g (leaves_any _ fun i => ?_) _ hm
  exact leaves_bind (leaves_bind (c i) (P' := fun b : Prop => ¬ b) fun r e _ _ s => by
    have := s.1; rw [e] at this; cases this) fun _ e => decide_eq_false e
end MoulinMajority.Reduction
