import Moulin.Wire
/-! A call keeps the party of a process. -/
namespace Threshold.Moulin.Guess
open E2E E2E.RO Spec
variable {o : Ops} {U : Setup} {P : SP} {p : Party}
theorem p_onOk {v k} (h : ∀ e, (k e).2.1.p = P.p) : (onOk P v k).2.1.p = P.p := by
  cases v with
  | ok e => exact h e
  | _ => rfl
theorem p_ite {c : Prop} [Decidable c] {a b : Res} (h : a.2.1.p = p) (h' : b.2.1.p = p) : (if c then a else b).2.1.p = p := by
  split <;> assumption
theorem p_receive {x s rc k} (h : ∀ c y, (k c y).2.1.p = P.p) : (receive o U P x s rc k).2.1.p = P.p := p_ite rfl (h ..)
theorem p_echo {th nm s l x k} (h : ∀ e, (k e).2.1.p = P.p) : (echoIn o U P th nm s l x k).2.1.p = P.p := p_ite rfl (p_onOk h)
theorem p_spread {th nm s x k} (h : ∀ e, (k e).2.1.p = P.p) : (spreadIn o U P th nm s x k).2.1.p = P.p := p_ite rfl (p_onOk h)
theorem p_passed {cs f} : (passed o U P cs f).2.1.p = P.p := by
  unfold Spec.passed
  split
  · rfl
  · rfl
  · split <;> rfl
theorem p_last {x s rc} : (last o U P x s rc).2.1.p = P.p := p_receive fun _ _ => p_echo fun _ => by split <;> rfl
theorem p_keygen {rid cs x s rc} : (keygen o U P rid cs x s rc).2.1.p = P.p :=
  p_ite p_last (p_receive fun _ _ => p_ite (p_ite rfl rfl) (p_ite (p_echo fun _ => rfl) (p_ite (p_spread fun _ => rfl) (p_echo fun _ => p_ite rfl rfl))))
theorem p_batch {cs x s rc} : (batch o U P cs x s rc).2.1.p = P.p :=
  p_ite rfl (p_receive fun _ _ => p_ite (p_spread fun _ => rfl) (p_echo fun _ => rfl))
theorem p_run {rid x s rc} : (run o U P rid x s rc).2.1.p = P.p :=
  p_ite rfl (p_receive fun _ _ => p_ite rfl (by
    dsimp only
    split
    · rfl
    · exact p_passed
    · rfl
    · rfl))
theorem p_reply {x s rc} : (Spec.reply o U P x s rc).2.1.p = P.p := by
  unfold Spec.reply
  split
  · exact p_run
  · split
    · exact p_keygen
    · exact p_batch
    · exact p_last
  · rfl
theorem p_first {ns cts rc} : (first o U P ns cts rc).2.1.p = P.p := p_ite rfl (by dsimp only; split <;> rfl)
theorem p_online {cs k t φ x s lk} : (online o U P cs k t φ x s lk).2.1.p = P.p :=
  p_ite (p_ite rfl (by split <;> rfl)) (p_ite (p_ite rfl rfl) rfl)
theorem p_steps {rid cs k φ t r b} : (steps o U P rid cs k φ t r b).2.1.p = P.p :=
  p_ite (p_ite (p_ite rfl rfl) rfl) (p_ite (by split; exact p_ite rfl rfl; rfl) (p_ite rfl (by split; exact p_online; rfl)))
theorem p_call (e inp msg) : (call o U P e inp msg).2.1.p = P.p := by
  refine p_ite rfl ?_
  split
  · exact p_ite rfl (p_ite rfl p_first)
  · split; exact p_reply; rfl
  · split; exact p_ite (p_ite rfl rfl) rfl; rfl
  · split; exact p_ite (p_ite rfl rfl) rfl; rfl
  · split; exact p_steps; rfl
  · split; exact p_ite (p_ite rfl (p_ite rfl (p_ite rfl rfl))) rfl; rfl
  · split; exact p_ite (p_ite rfl rfl) rfl; rfl
  · exact p_ite (p_ite rfl rfl) rfl
  · rfl
end Threshold.Moulin.Guess
