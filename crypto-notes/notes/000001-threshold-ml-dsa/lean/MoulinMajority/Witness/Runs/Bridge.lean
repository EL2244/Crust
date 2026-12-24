import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.Findings.Plan
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type}

theorem replayed_get : ∀ (p : PreCommit G β) (l : List (Broadcast G)) (n : ℕ), n < l.length →
    (replayed p l)[n]? = match p.after ((l.take n).map fun r => (r, r.list)) with | .send s _ => some s | _ => none
  | p, [], n, h => absurd h (by simp)
  | p, r :: l, n, h => by
    cases p with
    | send s k =>
      cases n with
      | zero => rfl
      | succ m =>
        simp only [replayed, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, PartySteps.after_fly_cons]
        exact replayed_get _ l m (by simpa using h)
    | done b => cases n <;> simp [replayed]
    | fail => cases n <;> simp [replayed]
    | ask x k => exact x.elim

variable (t : Task G) (o : Party G → PartyState G) (r : ℕ → Broadcast G)

theorem replies_length (n : ℕ) : (replies t o r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [replies, ih]

theorem replies_take {N n : ℕ} (h : n ≤ N) : (replies t o r N).take n = replies t o r n := by
  induction N with
  | zero => simp at h; subst h; rfl
  | succ N ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · rw [show replies t o r (N + 1) = replies t o r N ++ _ from rfl,
        List.take_append_of_le_length (by rw [replies_length]; omega), ih (by omega)]
    · subst h'; exact List.take_of_length_le (by rw [replies_length])

theorem sentAt_eq {N n : ℕ} (hn : n < N) (j : Party G) :
    Find.sentAt t o (replies t o r N) j n = nextBody t o (replies t o r n) j := by
  unfold Find.sentAt nextBody
  rw [replayed_get _ _ n (by rw [replies_length]; exact hn), replies_take t o r hn.le]
  simp only [after]
  cases (t.plan.party t j).after ((replies t o r n).map fun r => (r, r.list)) <;> rfl

theorem replies_get {N n : ℕ} (hn : n < N) :
    (replies t o r N)[n]? = some (honest t false (nextBody t o (replies t o r n)) (r n)).broadcast := by
  have e : (replies t o r N)[n]? = ((replies t o r N).take (n + 1))[n]? := (List.getElem?_take_of_lt (Nat.lt_succ_self n)).symm
  rw [e, replies_take t o r (Nat.succ_le_of_lt hn)]
  show (replies t o r n ++ [_])[n]? = _
  rw [List.getElem?_append_right (by rw [replies_length]), replies_length, Nat.sub_self]; rfl

theorem replies_true {N : ℕ} (haud : 2 < N → #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hk : t.slots = 0 := by first | rfl | assumption) : Find.Replies t o (replies t o r N) := by
  intro n r' _ hr'
  have hn : n < N := by
    by_contra h; rw [List.getElem?_eq_none (by rw [replies_length]; omega)] at hr'; cases hr'
  rw [replies_get t o r hn] at hr'
  obtain rfl := Option.some.inj hr'
  refine ⟨⟨?_, fun j hj => ?_⟩, fun h2 => ?_⟩
  · simp only [honest, formReply, if_pos hk]
    exact Finset.sum_congr rfl fun j _ => by rw [sentAt_eq t o r hn]
  · simp only [honest, formReply, hj, true_and, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [sentAt_eq t o r hn]
  · subst h2; simpa [honest, formReply] using haud hn

theorem agree_ownOf (T : Table G) (δ' : Party G → ℕ → Pair) : Find.Agree t (ownOf t T δ') :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
end MoulinMajority.Witness
