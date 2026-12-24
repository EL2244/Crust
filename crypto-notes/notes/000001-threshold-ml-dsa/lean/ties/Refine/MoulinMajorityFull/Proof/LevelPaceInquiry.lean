import Refine.MoulinMajorityFull.Proof.LevelPaceMo
import Refine.MoulinMajorityFull.Proof.LevelPaceReplay
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} (K : Kem)

def TSmall (t : MoulinMajority.Task G) : Prop := t.partyList.length ≤ 128 ∧ t.receivers = ∅ ∧ t.attempts ≤ 32
theorem seedsOf_length (t : MoulinMajority.Task G) (ht : TSmall t) (i : Party G) (d : Bytes) : (seedsOf t i d).length ≤ 64 := by
  unfold seedsOf many
  rw [pieces_length, List.length_replicate]
  have := ht.2.2
  unfold Task.candidates Task.audits
  split_ifs <;> omega
theorem ps_steps (I : Inquiry G) (t : MoulinMajority.Task G) (ht : TSmall t) (i : Party G) (a : ℕ) :
    PS a (a * roundCost + roundCost + 0) (I.steps t K i) fun _ _ _ => True := by
  unfold Inquiry.steps replayRun
  rw [← bind_pure_comp]
  refine ps_bind ((early_party K _ a _ 0 ⟨ht.1, ht.2.1, seedsOf_length t ht i _, rfl⟩).imp fun _ _ _ _ => ?_)
  exact trivial
theorem cost_longHash (y : Bytes) : Cost (longHash y) 5 :=
  ((cost_each (m := 4) fun _ => cost_ora _).next (c' := 1) (fun _ => cost_hashAt _ _) (by norm_num))
theorem mc_next (I : Inquiry G) (t : MoulinMajority.Task G) (ht : TSmall t) (i : Party G) (tape : List Got) (own : Bytes) (flight : ℕ) :
    MC (I.next t K i tape own flight) ((tape.length + 2) * roundCost + 5) fun r => r.2.length = tape.length + 1 := by
  unfold Inquiry.next
  have h := mc_onTape (ps_steps K I t ht i (tape.length + 1)) (tape ++ [some (I.log.commons.getD (flight - 2) [],
    (I.log.privates.getD (flight - 2) (fun _ => none) i).getD own, flight - 1)])
    (by simp)
  refine (h.bind (Q := fun _ => True) (c' := 5) fun r _ => ?_).mono (by
    have e1 : (tape.length + 1) * roundCost = tape.length * roundCost + roundCost := by ring
    have e2 : (tape.length + 2) * roundCost = tape.length * roundCost + 2 * roundCost := by ring
    omega)
  rcases r with ⟨e, l⟩
  split
  · exact mc_failure
  · split
    · split
      · exact mc_failure
      · exact mc_pure (by simp)
    · split
      · exact mc_failure
      · exact ((mc_compute (cost_longHash _)).map_all (Q := fun r : Next × List Got => r.2.length = tape.length + 1) _
          fun _ => by simp).mono (by omega)
    · split
      · exact mc_failure
      · exact mc_pure (by simp)
    · exact mc_pure (by simp)
    · exact mc_pure (by simp)
theorem mc_follow (I : Inquiry G) (t : MoulinMajority.Task G) (ht : TSmall t) (i : Party G) : ∀ n flight (tape : List Got) own,
    MC (I.follow t K i n flight tape own) (n * ((tape.length + n + 1) * roundCost + 5)) := by
  intro n
  induction n with
  | zero => intro _ _ _; exact mc_pure trivial
  | succ n ih =>
    intro flight tape own
    rw [Inquiry.follow]
    refine ((mc_next K I t ht i tape own flight).bind (c' := n * ((tape.length + 1 + n + 1) * roundCost + 5))
      (Q' := fun _ => True) fun r hr => ?_).mono ?_
    · rcases r with ⟨_ | _ | _, tape'⟩
      · exact (hr ▸ ih (flight + 1) tape' []).mono le_rfl
      · exact mc_pure trivial
      · exact mc_pure trivial
    · have e : tape.length + 1 + n + 1 = tape.length + (n + 1) + 1 := by omega
      rw [e]
      have l1 : (tape.length + 2) * roundCost ≤ (tape.length + (n + 1) + 1) * roundCost :=
        Nat.mul_le_mul_right _ (by omega)
      have e2 : (n + 1) * ((tape.length + (n + 1) + 1) * roundCost + 5) =
          n * ((tape.length + (n + 1) + 1) * roundCost + 5) + ((tape.length + (n + 1) + 1) * roundCost + 5) := by ring
      have e3 : (tape.length + 2) * roundCost = (tape.length + 1) * roundCost + roundCost := by ring
      omega
theorem mc_dealt (I : Inquiry G) (t : MoulinMajority.Task G) (ht : TSmall t) : ∀ (l : List (Party G)) (y : Round G × List (Party G) × (Party G → List Got)),
    (∀ j, (y.2.2 j).length ≤ 1) →
    MC (I.dealt t K l y) (l.length * (2 * roundCost + 5)) fun r => ∀ z, r = some z → ∀ j, (z.2.2 j).length ≤ 1 := by
  intro l
  induction l with
  | nil => intro y hy; exact mc_pure fun z e j => by simp only [Option.some.injEq] at e; exact e ▸ hy j
  | cons i l ih =>
    intro ⟨F, differ, tapes⟩ hy
    rw [Inquiry.dealt]
    refine ((mc_next K I t ht i [] [] 2).bind (c' := l.length * (2 * roundCost + 5))
      (Q' := fun r => ∀ z, r = some z → ∀ j, (z.2.2 j).length ≤ 1) fun r hr => ?_).mono (by
      simp only [List.length_nil, List.length_cons]; ring_nf; omega) (fun _ h => h)
    rcases r with ⟨nx, tape⟩
    simp only [List.length_nil, zero_add] at hr
    have up (j : Party G) : (Function.update tapes i tape j).length ≤ 1 := by
      by_cases e : j = i
      · subst e; rw [Function.update_self, hr]
      · rw [Function.update_of_ne e]; exact hy j
    cases nx with
    | met m =>
      dsimp only
      split
      · exact ih _ up
      · exact mc_failure
    | differs => exact ih _ up
    | ended => exact mc_pure fun z e => nomatch e
theorem first_le (y : ℕ × List (Party G)) (i : Party G) (r : Option ℕ) : (Inquiry.first y i r).1 ≤ y.1 := by
  unfold Inquiry.first; split
  · split_ifs <;> simp <;> omega
  · exact le_rfl
def replayCost (S : ℕ) : ℕ := 128 * roundCost + 128 * (2 * roundCost + 5) + 128 * (S * ((S + 2) * roundCost + 5))
theorem follow_le (S n L : ℕ) (hn : n ≤ S) (hL : L ≤ 1) :
    n * ((L + n + 1) * roundCost + 5) ≤ S * ((S + 2) * roundCost + 5) :=
  Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
theorem mc_replay (I : Inquiry G) (t : MoulinMajority.Task G) (ht : TSmall t) : MC (I.replay t K) (replayCost I.log.sent.length) := by
  unfold Inquiry.replay replayCost
  refine (mc_forIn (c := roundCost) (fun i _ => ?_) _ _ ht.1).next (c' := 128 * (2 * roundCost + 5) +
    128 * (I.log.sent.length * ((I.log.sent.length + 2) * roundCost + 5))) (fun _ => ?_) (by omega)
  · refine ((mc_onTape (ps_steps K I t ht i 0) [] le_rfl).bind (c' := 0) (Q' := fun _ => True) fun r _ => ?_).mono (by simp)
    refine mc_ite ?_ (mc_pure trivial)
    exact mc_failure.next (c' := 0) (fun _ => mc_pure trivial) le_rfl
  · refine (mc_dealt K I t ht t.partyList _ (fun j => by simp)).bind (c' := 128 * (I.log.sent.length * ((I.log.sent.length + 2) *
      roundCost + 5))) (Q' := fun _ => True) (fun r hr => ?_) |>.mono (by rw [Nat.mul_comm 128]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ht.1) _)
    rcases r with _ | ⟨F, differ, tapes⟩
    · exact mc_pure trivial
    · have hl := hr _ rfl
      refine mc_ite (mc_pure trivial) ?_
      refine MC.map_all _ ?_ fun _ => trivial
      refine (mc_foldlM_inv (J := fun y : ℕ × List (Party G) => y.1 ≤ I.log.sent.length) (fun y i hy => ?_) _ _ le_rfl ht.1).mono le_rfl
      exact ((mc_follow K I t ht i _ _ _ _).map_all _ fun r => (first_le y i r).trans hy).mono
        (follow_le _ _ _ (by omega) (hl i))
theorem cost_meets (L : Log G) (t : MoulinMajority.Task G) (ht : TSmall t) (i : Party G) (d : Bytes) : Cost (L.meets t i d) 193 := by
  unfold Log.meets
  refine (cost_hashAt _ _).next (c' := 192) (fun rid => ?_) (by norm_num)
  refine ((cost_mapM (c := 1) (fun _ => (cost_gAt _ _).map _) _ (m := 64) (by rw [List.length_zipIdx]; exact seedsOf_length t ht i d))).next
    (c' := 128) (fun _ => ?_) (by norm_num)
  exact ((cost_mapM (c := 1) (fun _ => (cost_gAt _ _).map _) _ (partners_le t i ht.1 ht.2.1))).next (c' := 0)
    (fun _ => cost_pure trivial) (by norm_num)
def findingCost (S : ℕ) : ℕ := 128 * 193 + replayCost S
theorem mc_finding (I : Inquiry G) (t : MoulinMajority.Task G) (ht : TSmall t) : MC (I.finding t K) (findingCost I.log.sent.length) := by
  unfold Inquiry.finding findingCost
  refine mc_ite (mc_pure trivial) ?_
  refine (mc_filterM (c := 193) (fun i => (mc_compute (cost_meets I.log t ht i _)).map _) _ ht.1).next
    (c' := replayCost I.log.sent.length) (fun names => ?_) le_rfl
  dsimp only
  refine mc_ite ?_ ?_
  · exact (mc_replay K I t ht).next (c' := 0) (fun _ => mc_pure trivial) (by omega)
  · exact (mc_pure trivial).next (c := 0) (c' := 0) (fun _ => mc_pure trivial) (by omega)
end Refine.MoulinMajorityFull.Level
