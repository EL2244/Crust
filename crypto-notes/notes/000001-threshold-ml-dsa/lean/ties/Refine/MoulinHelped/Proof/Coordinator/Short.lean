import Refine.MoulinHelped.Proof.Coordinator.Reply
open MoulinHelped MoulinHelped.Packed
/-! # The common part of each reply is short -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {f : MoulinHelped.Field G}

def bulk (F : Form) : ℕ := (F.map fun x => 6 * x.2).sum
theorem size_le_bulk (F : Form) : Form.size F ≤ bulk F := by
  induction F with
  | nil => simp [Form.size]
  | cons x F ih =>
    obtain ⟨b, n⟩ := x
    have : Form.size [(b, n)] ≤ 6 * n := by cases b <;> simp [Form.size, MoulinHelped.width] <;> omega
    rw [Byte.size_cons]; simp only [bulk, List.map_cons, List.sum_cons] at *; omega
/-- A bound on what a field adds to the common part. -/
def weightOf : MoulinHelped.Field G → ℕ
  | .nonces => 64 * 256 | .sum _ F => bulk F | .word n => n | .image n | .clear n => 6 * n | .list F => 256 * bulk F
  | .echo _ _ _ F M => 256 * (bulk F + bulk M) | _ => 0
theorem common_weight (ok : RoundOk l) (hf : f ∈ l.fields) : sizeOf' (f.common l.task) ≤ weightOf f := by
  have sl := senders_le ok hf
  have one (F : Form) : sizeOf' [(F, 0)] ≤ bulk F := by simpa [sizeOf'] using size_le_bulk F
  cases f
  case nonces =>
    exact (sizeOf'_map_le (l.task.partyList ++ l.task.receiverList) (fun _ => (([], 64) : Form × ℕ)) (b := 64) fun _ _ => le_rfl).trans (Nat.mul_le_mul_left _ sl)
  case sum => exact one _
  case word => simp [Field.common, sizeOf', weightOf, Form.size]
  case image | clear => exact (one _).trans (by simp [bulk, weightOf])
  case list F =>
    exact (sizeOf'_map_le _ (fun _ => (F, 0)) fun _ _ => size_le_bulk F).trans (by rw [weightOf, Nat.mul_comm]; exact Nat.mul_le_mul_right _ sl)
  case echo w s s' F M =>
    refine (sizeOf'_map_le _ (fun j => ((Field.echo w s s' F M).entry l.task j, 0)) (b := bulk F + bulk M) fun j _ => ?_).trans
      (by rw [weightOf, Nat.mul_comm]; exact Nat.mul_le_mul_right _ sl)
    refine (size_le_bulk _).trans ?_
    simp only [Field.entry]
    generalize (if l.task.slots = 0 then l.task.dealers else dealtTo l.task true) = D
    split <;> simp [bulk]
  all_goals simp [Field.common, sizeOf']
theorem short_of (ok : RoundOk l) (h : (l.fields.map weightOf).sum < 2 ^ 32) : Short l := by
  refine lt_of_le_of_lt ?_ h
  have : ∀ L ⊆ l.fields, sizeOf' (L.flatMap (·.common l.task)) ≤ (L.map weightOf).sum := by
    intro L hL
    induction L with
    | nil => simp [sizeOf']
    | cons f L ih =>
      rw [List.flatMap_cons, sizeOf'_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (common_weight ok (hL (by simp))) (ih fun x hx => hL (by simp [hx]))
  exact this _ (List.Subset.refl _)
set_option maxHeartbeats 2000000 in
theorem short_session (h : Sound l.task) (hz : l.attempts = 0) (hs : l.task.receivers = ∅ ∨ l.n ≠ 3) : Short l := by
  refine short_of (roundOk_session h hz hs) ?_
  have e : l.fields = l.task.rounds.getD l.n [] := if_pos hz
  by_cases c : l.task.rounds.length ≤ l.n
  · rw [e, List.getD_eq_default _ _ c]; simp
  have m : l.fields ∈ l.task.rounds := by rw [e, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have k := h.lengths; have tr := h.attempts_le
  have g1 := groups_le l.task 1536; have g2 := groups_le l.task 2816
  have kp : #l.task.signers ≤ 128 := (card_le_card l.task.keepers_old).trans (by have := h.olds_le; rwa [Task.partyList, length_sort] at this)
  have all : ∀ fs ∈ l.task.rounds, (fs.map weightOf).sum < 2 ^ 32 := by
    rcases et : l.task with ρ | ⟨S, key, K, _ | k', w'⟩ | ⟨S, key, ρ⟩
    all_goals
      simp only [Task.rounds, checkRounds, tagTestRounds, List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ← et, weightOf, bulk, List.sum_cons, List.sum_nil]
    on_goal 2 =>
      have hK : K ≤ 32 := by rw [et] at tr; exact tr
      have gd : (8 + 8 * #l.task.signers) * K ≤ (8 + 8 * 128) * 32 := Nat.mul_le_mul (by omega) hK
    on_goal 3 =>
      have F : Facts l.task := Ok.facts ⟨h.setup, h.task, by rw [et]; simp [Task.slots]⟩
      have hK : K ≤ 32 := by rw [et] at tr; exact tr
      have gd : (8 + 8 * #l.task.signers) * K ≤ (8 + 8 * 128) * 32 := Nat.mul_le_mul (by omega) hK
      have kk := (sized ⟨h.setup, h.task, by rw [et]; simp [Task.slots]⟩).check.2.2.2
      have cl : (k' + 1) * openedIn l.task 11 ≤ 63 * 2 ^ 22 := Nat.mul_le_mul (by have := F.k63; rwa [et] at this)
        ((single_le_sum (f := openedIn l.task) (fun _ _ => Nat.zero_le _) (show 11 ∈ Icc 4 11 by decide)).trans (by have := F.claims; omega))
    all_goals and_intros <;> omega
  exact all _ m
theorem short_online (h : Sound l.task) (hn : l.task.receivers = ∅) (hk : l.task.slots = 0) (hz : l.attempts ≠ 0) (hl : l.fast = false)
    (hc : l.attempts ≤ 255 ∧ l.live ≤ 255 ∧ l.taken ≤ 255) : Short l := by
  refine short_of (roundOk_online h hn hk hz hl hc) ?_
  have g1 := groups_le l.task (1536 * l.attempts)
  rw [show l.fields = (onlineRounds l.task l.attempts l.live l.taken).getD (l.n - l.start) [] by rw [Link.fields, if_neg hz, hl]; rfl]
  rcases l.n - l.start with _ | _ | _ | _ | _ | _ | n <;> simp [onlineRounds, weightOf, bulk] <;> omega
theorem short_brief (h : Sound l.task) (hn : l.task.receivers = ∅) (hz : l.attempts ≠ 0) (hl : l.fast = true) (hc : l.attempts ≤ 255 ∧ l.live ≤ 255) : Short l := by
  refine short_of (roundOk_short h hn hz hl hc) ?_
  have kp : #l.task.signers ≤ 128 := (card_le_card l.task.keepers_old).trans (by have := h.olds_le; rwa [Task.partyList, length_sort] at this)
  have gd : 8 * #l.task.signers * l.live ≤ 8 * 128 * 255 := Nat.mul_le_mul (by omega) hc.2
  rw [show l.fields = (fastRounds l.task l.attempts l.live).getD (l.n - l.start) [] by rw [Link.fields, if_neg hz, hl]; rfl]
  rcases l.n - l.start with _ | _ | _ | _ | n <;> simp [fastRounds, weightOf, bulk] <;> omega
end Refine.Helped.Coordinator
