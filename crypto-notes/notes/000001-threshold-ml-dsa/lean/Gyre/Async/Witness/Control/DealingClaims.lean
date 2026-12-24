import Gyre.Async.Witness.Control.BoxD
import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

instance (c : Ctx Z Z ℕ) (s : Sd) (i : ℕ) (prev : List Shape) (x : Val → Z) : Decidable (c.Claims s i prev x) := by
  unfold Ctx.Claims
  infer_instance

def falseClaimsB (σ : St) : Bool :=
  countedB Faults.none σ (reshareTo committee2 σ) 4 (reshareHd ctxCom committee2 1 σ) &&
    !decide (ctxCom.Claims (reshareTo committee2 σ) 4 (reshareHd ctxCom committee2 1 σ).prev
      (ctxCom.truePt (reshareTo committee2 σ) 0 4 (reshareHd ctxCom committee2 1 σ)))

theorem not_oneFamily_claims (σ : St) (h : falseClaimsB σ = true) : ¬ ctxCom.OneFamily Faults.none σ := by
  intro hO
  rw [falseClaimsB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨sts, he, hm⟩ := counted_sound h.1
  exact of_decide_eq_false h.2 (hO _ 1 sts he _ hm).1

theorem oneFamily_needs_goodTest : ctxCom.Fails (Faults.only .goodUntested) (ctxCom.OneFamily Faults.none) :=
  fails_of_run goodCom (preFree_of rfl) (ps := reshareDeals ctxCom committee2 1 [1, 2]) (t := falseClaimsB)
    (by decide +kernel) not_oneFamily_claims

theorem oneFamily_needs_doneTest : ctxCom.Fails (Faults.only .doneUntested) (ctxCom.OneFamily Faults.none) :=
  fails_of_run goodCom (preFree_of rfl) (ps := reshareDeals ctxCom committee2 1 [1, 2]) (t := falseClaimsB)
    (by decide +kernel) not_oneFamily_claims

end BoxD

end Gyre.Async
