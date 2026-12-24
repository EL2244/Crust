import SpongeProg.Rep
/-! After round 1 the specification reads ML-KEM no more. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.Moulin.Ora
variable {o : Ops} {U : Setup} {P : SP} {ρ : Option Y}

def Rid (ρ : Option Y) (r : Res) : Prop := r.2.1.rid = ρ
theorem rid_ite {c : Prop} {d : Decidable c} {a b : Res} (x : Rid ρ a) (y : Rid ρ b) : Rid ρ (@ite _ c d a b) := by split <;> assumption
section
variable (h : P.rid = ρ)
include h
theorem rid_onOk {v k} (hk : ∀ e, Rid ρ (k e)) : Rid ρ (onOk P v k) := by cases v <;> first | exact h | exact hk _
theorem rid_receive {x sum rc k} (hk : ∀ c th, Rid ρ (k c th)) : Rid ρ (receive o U P x sum rc k) := rid_ite h (hk ..)
theorem rid_echo {th nm sent len x k} (hk : ∀ e, Rid ρ (k e)) : Rid ρ (echoIn o U P th nm sent len x k) := rid_ite h (rid_onOk h hk)
theorem rid_spread {th nm sent x k} (hk : ∀ e, Rid ρ (k e)) : Rid ρ (spreadIn o U P th nm sent x k) := rid_ite h (rid_onOk h hk)
theorem rid_passed {cs f} : Rid ρ (passed o U P cs f) := by
  unfold Spec.passed; repeat' split
  all_goals exact h
theorem rid_last {x sum rc} : Rid ρ (last o U P x sum rc) := rid_receive h fun _ _ => rid_echo h fun _ => by split <;> exact h
theorem rid_keygen {rid cs x sum rc} : Rid ρ (keygen o U P rid cs x sum rc) :=
  rid_ite (rid_last h) (rid_receive h fun _ _ => rid_ite (rid_ite h h) (rid_ite (rid_echo h fun _ => h)
    (rid_ite (rid_spread h fun _ => h) (rid_echo h fun _ => rid_ite h h))))
theorem rid_batch {cs x sum rc} : Rid ρ (batch o U P cs x sum rc) :=
  rid_ite h (rid_receive h fun _ _ => rid_ite (rid_spread h fun _ => h) (rid_echo h fun _ => h))
theorem rid_run {rid x sum rc} : Rid ρ (run o U P rid x sum rc) := rid_ite h (rid_receive h fun _ _ => rid_ite h (by
  dsimp only; split <;> first | exact h | exact rid_passed (by exact h)))
theorem rid_reply {x sum rc} : Rid ρ (reply o U P x sum rc) := by
  unfold reply; repeat' split
  · exact rid_run h
  · exact rid_keygen h
  · exact rid_batch h
  · exact rid_last h
  · exact h
theorem rid_online {cs k t φ x sum lk} : Rid ρ (online o U P cs k t φ x sum lk) :=
  rid_ite (rid_ite h (by split <;> exact h)) (rid_ite (rid_ite h h) h)
theorem rid_steps {rid cs k φ t r b} : Rid ρ (steps o U P rid cs k φ t r b) :=
  rid_ite (rid_ite (rid_ite h h) h) (rid_ite (by split; exact rid_ite h h; exact h) (rid_ite h (by split; exact rid_online h; exact h)))
theorem rid_call {e : Moulin.Entry} (n : e ≠ .first) (inp msg : Bytes) : Rid ρ (Spec.call o U P e inp msg) := by
  refine rid_ite h ?_
  cases e <;> dsimp only
  case first => exact absurd rfl n
  case step => split; exact rid_reply h; exact h
  case begin => split; exact rid_ite (rid_ite h h) h; exact h
  case assist => split; exact rid_ite (rid_ite h h) h; exact h
  case phase => split; exact rid_steps h; exact h
  case free => split; exact rid_ite (rid_ite h (rid_ite h (rid_ite h h))) h; exact h
  case close => split; exact rid_ite (rid_ite h h) h; exact h
  case handed => exact rid_ite (rid_ite h h) h
  all_goals exact h
end
/-- The process has joined its run or has ended. -/
def Done (P : SP) : Prop := P.rid.isSome ∨ P.dead = true
theorem over_done (o : Ops) (h : JPf.Over U P) : Done P := byContradiction fun c => by
  have k := h o .first (.replicate (128 * (U.par P.hd).places.length + 1568 * P.cts.length + 1) 0) []
  unfold Spec.call at k
  dsimp only at k
  rw [if_neg fun a => c (.inr a), if_neg fun a => c (.inl a), if_pos (by rw [List.length_replicate]; omega)] at k
  exact c (.inr (congrArg (·.2.1.dead) k).symm)
theorem done_call (h : Done P) {e : Moulin.Entry} (n : e ≠ .first) (inp msg : Bytes) : Done (Spec.call o U P e inp msg).2.1 := by
  rcases h with h | h
  · exact .inl (by rw [show (Spec.call o U P e inp msg).2.1.rid = P.rid from rid_call rfl n inp msg]; exact h)
  · unfold Spec.call; dsimp only; rw [if_pos h]; exact .inr h
variable [Kit]
theorem done_first (h : Done P) (inp msg : Bytes) : call o U P .first inp msg = still P := by
  rcases h with h | h <;> simp only [call, h, if_true, ite_self]
theorem call_old {e : Moulin.Entry} (h : e ≠ .first) (inp msg : Bytes) : call o U P e inp msg = Spec.call o U P e inp msg := by
  cases e
  case first => exact absurd rfl h
  all_goals (unfold call Spec.call; rfl)
end Threshold.JPf.Ora
