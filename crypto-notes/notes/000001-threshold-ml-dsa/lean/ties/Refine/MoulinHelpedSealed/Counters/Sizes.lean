import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesFormats
/-! # Sealed messages fit their stream

The model cuts the inner message of a sealed round at 2^25 - 48 bytes. For a set-up and a task that pass their tests, no message that
is sealed reaches that length. Sealing begins at the second reply. -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Refine.MoulinHelpedSealed.Counters
open Classical Finset Function Common MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open Refine.Helped (partyList)
open MoulinHelped.Linking MoulinHelped.Linking.Core
open Keys (round_key)
open MoulinHelped.Packed (card_on_le)
open MoulinMajority.Check
open ChosenMoves.Rounds (round_move fieldsAt)
variable {G : Setup} {V : Type} {t : MoulinHelped.Task G} {ρ : ℕ}

/-- The set-up and the task pass their tests. -/
structure Valid (t : MoulinHelped.Task G) : Prop where (setup : G.Ok) (task : t.Ok)
theorem Valid.olds_le (h : Valid t) : t.partyList.length ≤ 128 := by
  rw [Task.partyList, length_sort]; exact (card_le_card h.task.1).trans (card_on_le h.setup _)
theorem Valid.news_le (h : Valid t) : t.receiverList.length ≤ 128 := by
  rw [Task.receiverList, length_sort]; cases t <;> first | exact card_on_le h.setup _ | simp [Task.receivers]
theorem Valid.size_le (h : Valid t) : (partyList t).length ≤ 256 := by
  have := h.olds_le; have := h.news_le; rw [partyList, List.length_append]; omega
theorem Valid.attempts_le (h : Valid t) : t.attempts ≤ 32 := by
  rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> first | exact Nat.zero_le _ | exact h.task.2.2.2.2.1
theorem Valid.audits_le (h : Valid t) : t.audits ≤ 32 := by have := h.attempts_le; unfold Task.audits; split <;> omega
theorem Valid.lengths (h : Valid t) : t.plan.k1 + t.plan.k2 ≤ 3880 := by
  have := h.attempts_le
  refine (Plan.rounds_ok t.plan ?_ ?_).2.2.2 <;> rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> simp only [Task.plan, Task.attempts] at * <;>
    first | omega | (have := h.task.2.2.2.1; omega)
theorem Valid.after (h : Valid t) : Valid t.afterCommit := ⟨h.setup, h.task.after h.setup⟩
theorem fits_batch (hb : t matches .batch ..) (h : Valid t) {n o : ℕ} (hn : 2 ≤ n) (ho : o ≤ 2048) (i : Party G) :
    ((t.rounds.getD n []).map (partSize t i o)).sum ≤ 2 ^ 25 - 48 := by
  by_cases c : t.rounds.length ≤ n
  · rw [List.getD_eq_default _ _ c]; simp
  have k := h.lengths; have tr := h.attempts_le; have ol := h.olds_le
  have e1 : (t.partyList.erase i).length ≤ 128 := List.length_erase_le.trans ol
  have e2 : ((Packed.dealtTo t true).erase i).length ≤ 128 := List.length_erase_le.trans (by
    rw [Packed.dealtTo, if_pos rfl, length_sort]; exact (Refine.Helped.Sound.holders_le t).trans ol)
  have sg : (8 + 8 * #t.signers) * t.attempts ≤ 1032 * 32 := Nat.mul_le_mul (by have := Task.keepers_le h.setup h.task; omega) tr
  have g2 := Refine.Helped.groups_le t 2816
  rcases et : t with _ | ⟨S, key, K, _ | k', w, T⟩ | _
  · rw [et] at hb; cases hb
  rotate_left 2
  · rw [et] at hb; cases hb
  on_goal 1 =>
    have hK : K ≤ 32 := by rw [et] at tr; exact tr
    replace sg : (8 + 8 * #t.signers) * K ≤ 1032 * 32 := by rwa [show t.attempts = K by rw [et]; rfl] at sg
  on_goal 2 =>
    have hK : K ≤ 32 := by rw [et] at tr; exact tr
    have ok : Packed.Ok t := ⟨h.setup, h.task, by rw [et]; simp [Task.slots]⟩
    have F := ok.facts
    have kk := (Packed.sized ok).check.2.2.2
    have ca := F.cands_le.1
    have cl := F.claims
    have op (m : ℕ) (hm : 4 ≤ m ∧ m ≤ 11) : Packed.openedIn t m ≤ 2 ^ 22 :=
      (single_le_sum (f := Packed.openedIn t) (fun _ _ => Nat.zero_le _) (mem_Icc.2 hm)).trans (by omega)
    have o3 : Packed.openedIn t 3 ≤ 2 ^ 21 := by simp [Packed.openedIn, Packed.ahead, Packed.zeroed]; omega
    have o4 := op 4 (by omega); have o5 := op 5 (by omega); have o6 := op 6 (by omega); have o7 := op 7 (by omega)
    have o8 := op 8 (by omega); have o9 := op 9 (by omega); have o10 := op 10 (by omega); have o11 := op 11 (by omega)
  all_goals
    have rc : t.receivers = ∅ := by rw [et]; rfl
    generalize e : (MoulinHelped.Task.batch S key _ : MoulinHelped.Task G).rounds.getD n [] = F'
    rw [← et]
    rw [et] at c
    simp only [Task.rounds, checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, ← et] at c e
    have : n < 20 := by omega
    interval_cases n <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at e <;> subst e <;>
      simp only [partSize, rc, Field.entry, Field.targets, packing, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
        ne_eq, List.append_nil, not_false_eq_true, if_true, Bool.false_eq_true, if_false, ite_self, Nat.reduceEqDiff] <;>
      first | omega | (split_ifs <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.false_eq_true, if_false, if_true] <;> omega)
theorem fits_key (ht : t = .keygen ρ) (h : Valid t) {n : ℕ} (hn : 2 ≤ n) (i : Party G) (o : ℕ) : ((t.rounds.getD n []).map (partSize t i o)).sum ≤ 2 ^ 25 - 48 := by
  by_cases c : t.rounds.length ≤ n
  · rw [List.getD_eq_default _ _ c]; simp
  have k := h.lengths; have ol := h.olds_le
  have e1 : (t.partyList.erase i).length ≤ 128 := List.length_erase_le.trans ol
  have g2 := Refine.Helped.groups_le t 1536
  have rc : t.receivers = ∅ := by rw [ht]; rfl
  generalize e : t.rounds.getD n [] = F'
  rw [ht] at c e
  simp only [Task.rounds, checkRounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, ← ht] at c e
  have : n < 32 := by omega
  interval_cases n <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at e <;> subst e <;>
    simp only [partSize, rc, Field.entry, Field.targets, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil, if_true, Bool.false_eq_true, if_false, ite_self, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append] <;>
    first | omega | (split_ifs <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Bool.false_eq_true, if_false, if_true] <;> omega)
theorem fits_move (h : Valid t) {n : ℕ} (hn : 2 ≤ n) (i : Party G) (o : ℕ) : ((fieldsAt t n).map (partSize t i o)).sum ≤ 2 ^ 25 - 48 := by
  have e1 : ((partyList t).erase i).length ≤ 256 := List.length_erase_le.trans h.size_le
  have e2 : (t.receiverList.erase i).length ≤ 128 := List.length_erase_le.trans h.news_le
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | skip
  all_goals simp only [fieldsAt, partSize, Field.entry, Field.targets, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil, if_true, Bool.false_eq_true, if_false, ite_self, Refine.Helped.Tags.formOf, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append,
      List.nil_append, List.take, List.drop]
  all_goals first | omega | (split_ifs <;> omega)

/-- After the first reply, the length of an inner message is the length of its body: the cut is never met. -/
theorem size_whole (N : Setting G V) (hG : G.Ok) (ht : t.Ok) (i : Party G) {past : List (Broadcast G)} (hd : past ≠ []) :
    N.wire.size t i past = (body (linkAt t (past.length + 1) i) {} (List.replicate (64 * t.audits) 0) 0).length := by
  have h : Valid t := ⟨hG, ht⟩
  have := List.length_pos_iff.2 hd
  have := h.audits_le
  refine min_eq_left ?_
  rw [body_size, linkAt_task, linkAt_party, linkAt_fields, List.length_replicate]
  refine (sum_filter_le ..).trans ?_
  rcases et : t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [← et]
  · rw [round_key et]; exact fits_key et h (by omega) i _
  · unfold roundAt
    dsimp only
    split_ifs
    · exact fits_batch (after_batch (by subst et; rfl)) h.after (by omega) (by omega) i
    · exact fits_batch (by subst et; rfl) h (by omega) (by omega) i
  · rw [round_move et]; exact fits_move h (by omega) i _
end Refine.MoulinHelpedSealed.Counters
