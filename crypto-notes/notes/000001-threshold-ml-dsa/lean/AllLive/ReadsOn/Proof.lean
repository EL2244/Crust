import AllLive.ReadsOn.Statement
import AllLive.Proof.Sessions.CheapCode
import Fips204.ReadsOn.Proof.More
noncomputable section
namespace AllLive.ReadsOn
open Classical Common Common.Hop _root_.ReadsOn Proof Proof.Rel

theorem step : Step := fun G A v M hv hM => by
  have w : effort G.r ≤ G.r.work := by unfold Row.work effort; nlinarith
  refine within_on hash (fun x hx => ?_) (fun _ _ _ _ => trivial) (fun x s hx => ?_) (fun o s => Law.calls_mono (calls_verdict ..) w) hv hM
  · cases x with
    | inl z => exact ⟨z, id, fun _ => rfl⟩
    | inr _ => cases hx
  · cases x with
    | inl z => exact (hx rfl).elim
    | inr x =>
      refine Law.calls_map.2 (Law.calls_mono (calls_request (fun e => calls_dealCode (fun _ => calls_H _)
        (fun _ => Law.calls_map.2 (calls_H _)) e) (fun d i p => ?_) x _) w)
      exact Law.calls_mono (n := 1 + (1 + (1 + (1 + (1 + 0))))) (calls_add (calls_H _) fun _ => calls_ite (calls_add (calls_H _) fun _ =>
        calls_ite (calls_add (calls_H _) fun _ => calls_ite (Law.calls_map.2 (calls_groupOf _)) trivial) trivial) trivial) (by unfold effort; omega)
theorem lead_of (h : Claim) : Lead := fun G S α F A q M Qh a b c d e f g hA i l =>
  (step G A _ M ((meets _ _ _ _ Sum.isLeft).1 A q hA.1) hA.2).mono (add_le_add (h G S α F A q M Qh a b c d e f g hA i l)
    ((counted_one _ _).le.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 l) (by positivity))))
theorem quantum_of (u : QuantumBound) : Quantum := fun G S α F A q d h M a b c e f g i hq hM =>
  (step G _ _ M ((meets _ _ _ _ Sum.isLeft).2 A q d h hq) hM).mono
    (add_le_add (u G S α F A q d h M a b c e f g i hq hM) (max_eq_right (sq_nonneg _)).le)
end AllLive.ReadsOn
