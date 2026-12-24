import MoulinHelped.Witness.Bytes.CtlAtLem
import MoulinHelped.Witness.Bytes.CtlCopy
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (Tri kit)

def csStop : CombinedAdversary Tri := fun _ =>
  .ask (.inr (caAct ∅)) fun _ => .ask (.inr (caAct ∅)) fun _ =>
  .ask (.inl (.inr (.abort 0))) fun r => .ask (.inr (caAct ∅)) fun _ =>
  .ask (.inr (caAct (if (r : Option Bytes) = none then univ else {caS1, caS2}))) fun _ => .ret caAim
section stops
variable {G : Setup} (k : Kit G) (rule : Bool) {α β : Type} {R : Responder G}
theorem cs_stop_off {c : ℕ} {g : Play.Reply (.inl (.inr (.abort c)) : Play G) → Prog (Play G) Play.Reply α}
    {H : CoordinatorProg G (β × List ℕ)} {s : Log G} {h : Calls G} {a : α × Option β × Bool}
    (k' : Answered R (meetC k rule false (g (R h (.inr (.abort c)))) H (s.after k (.inr (.abort c)) (R h (.inr (.abort c)))))
      (h ++ [⟨.inr (.abort c), R h (.inr (.abort c))⟩]) a) :
    Answered R (meetC k rule false (.ask (.inl (.inr (.abort c))) g) H s) h a := k'
theorem cs_stop_on {c : ℕ} {g : Play.Reply (.inl (.inr (.abort c)) : Play G) → Prog (Play G) Play.Reply α}
    {H : CoordinatorProg G (β × List ℕ)} {s : Log G} {h : Calls G} {a : α × Option β × Bool} (hc : c ∈ links H)
    (k' : Answered R (meetC k rule true (g none) H s) h a) :
    Answered R (meetC k rule true (.ask (.inl (.inr (.abort c))) g) H s) h a := by
  have e : meetC k rule true (.ask (.inl (.inr (.abort c))) g) H s = meetC k rule true (g none) H s := by
    simp only [meetC]
    rw [if_pos (by simp [Holds, hc])]
  rw [e]; exact k'
end stops

theorem cs_t0 {β : Type} (a b c : β) : caTrip a b c caS0 = a := rfl
theorem cs_t1 {β : Type} (a b c : β) : caTrip a b c caS1 = b := rfl
theorem cs_t2 {β : Type} (a b c : β) : caTrip a b c caS2 = c := rfl
theorem cs_cases (j : Party Tri) : j = caS0 ∨ j = caS1 ∨ j = caS2 := by
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hj (by simp only [Tri, Witness.trio]; omega)

theorem cs_stop_run_off : ∃ o, Answered caResp (meetC kit true false (csStop fun _ => []) (coordinator 1) {}) [] o ∧ ∃ y, o.2.1 = some y ∧ BlameFails 1 y.1 := by
  obtain ⟨M, hM⟩ := ca_life_pick (caUp (caAct ∅) {}) (caUp (caAct ∅) {}) (caK (caUp (caAct ∅) {})) 0 rfl rfl
  have hK : caK (caUp (caAct ∅) {}) = 4 := by simp [caK, caAct]
  have hmem := ca_member (G := Tri) [caS0, caS1, caS2].toFinset (caAct ∅).key 4 caS0
  have hK0 := hmem.choose_spec.1
  choose s₁ K₁ hK1 using hmem.choose_spec.2
  apply Exists.intro
  refine ⟨?run, ?rest⟩
  case run =>
    show Answered caResp (meetC kit true false (.ask (.inr (caAct ∅)) fun _ => .ask (.inr (caAct ∅)) fun _ =>
      .ask (.inl (.inr (.abort 0))) fun r => .ask (.inr (caAct ∅)) fun _ =>
      .ask (.inr (caAct (if (r : Option Bytes) = none then univ else {caS1, caS2}))) fun _ => .ret caAim) (coordinator 1) {}) [] _
    rw [ca_two_eq]
    rw [hM]
    simp only [caBranch, ByteBlame.batch, LawfulMonad.bind_assoc, hK, Bool.false_eq_true, if_false, ca_chosen]
    rw [hK0]
    rw [ca_sbind]
    simp only [ByteBlame.oracles, call, Prog.via, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_ans_ask, ca_r_ora]
    rw [ca_sbind]
    simp -implicitDefEqProofs only [hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_ans_ask, ca_r_fn]
    rw [ca_sbind]
    simp -implicitDefEqProofs only [hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_ans_ask, ca_r_fn]

    rw [ca_sbind]
    simp only [ByteBlame.coordBeforeCommit, ByteBlame.gather, LawfulMonad.bind_assoc, if_true, ca_in, ca_each]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons]

    apply ca_q_step kit true
    beta_reduce
    apply cs_stop_off kit true
    apply ca_act_step kit true false
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply]
    apply ca_ite_p kit true
    · exact ca_first_not' _ _ _ _ _ _
    apply ca_ite_p kit true (by decide)
    apply ca_ite_p kit true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, taking]
    apply ca_ite_p kit true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply]
    apply ca_ite_p kit true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, hK1, ByteBlame.coordBeforeCommit]
    simp only [Nat.zero_add, Nat.one_ne_zero, one_ne_zero, if_false, ite_false, decide_false, Bool.false_eq_true]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, ByteBlame.gather, ca_each]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    simp only [ca_in0, ↓reduceIte]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply]

    apply ca_ite_t kit true
    · rw [pa_silent _ (pa_olds _) _ _ ?_]
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · intro j
        clear hK1 hK0 hmem hM hK
        rcases cs_cases j with rfl | rfl | rfl
        all_goals
          simp only [cs_t0, cs_t1, cs_t2]
          split_ifs
          all_goals first
            | rfl
            | (unfold caReply; apply if_pos; left; exact ⟨[], List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))⟩)
            | (exfalso; simp_all)

    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, ByteBlame.lifetime, Sum.getLeft?, Option.elim, Option.map, Option.toList, caHubMap]
    exact (ca_ans_ret _ _ _).2 rfl
  case rest =>
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map, Option.toList, List.append_nil, if_true, ite_true, Bool.false_eq_true, if_false]
    rw [pa_silent _ (pa_olds _) _ _ ?hw]
    · apply ca_misled_of _ _ _ rfl
      simp
    · intro j
      clear hK1 hK0 hmem hM hK
      rcases cs_cases j with rfl | rfl | rfl
      all_goals
        simp only [cs_t0, cs_t1, cs_t2]
        split_ifs
        all_goals first
          | rfl
          | (unfold caReply; apply if_pos; left; exact ⟨[], List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))⟩)
          | (exfalso; simp_all)
theorem cs_stop_run_on : ∃ o, Answered caResp (meetC kit true true (csStop fun _ => []) (coordinator 1) {}) [] o ∧ ∃ y, o.2.1 = some y ∧ ¬ BlameFails 1 y.1 := by
  obtain ⟨M, hM⟩ := ca_life_pick (caUp (caAct ∅) {}) (caUp (caAct ∅) {}) (caK (caUp (caAct ∅) {})) 0 rfl rfl
  have hK : caK (caUp (caAct ∅) {}) = 4 := by simp [caK, caAct]
  have hmem := ca_member (G := Tri) [caS0, caS1, caS2].toFinset (caAct ∅).key 4 caS0
  have hK0 := hmem.choose_spec.1
  choose s₁ K₁ hK1 using hmem.choose_spec.2
  apply Exists.intro
  refine ⟨?run, ?rest⟩
  case run =>
    show Answered caResp (meetC kit true true (.ask (.inr (caAct ∅)) fun _ => .ask (.inr (caAct ∅)) fun _ =>
      .ask (.inl (.inr (.abort 0))) fun r => .ask (.inr (caAct ∅)) fun _ =>
      .ask (.inr (caAct (if (r : Option Bytes) = none then univ else {caS1, caS2}))) fun _ => .ret caAim) (coordinator 1) {}) [] _
    rw [ca_two_eq]
    rw [hM]
    simp only [caBranch, ByteBlame.batch, LawfulMonad.bind_assoc, hK, Bool.false_eq_true, if_false, ca_chosen]
    rw [hK0]
    rw [ca_sbind]
    simp only [ByteBlame.oracles, call, Prog.via, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_ans_ask, ca_r_ora]
    rw [ca_sbind]
    simp -implicitDefEqProofs only [hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_ans_ask, ca_r_fn]
    rw [ca_sbind]
    simp -implicitDefEqProofs only [hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_ans_ask, ca_r_fn]

    rw [ca_sbind]
    simp only [ByteBlame.coordBeforeCommit, ByteBlame.gather, LawfulMonad.bind_assoc, if_true, ca_in, ca_each]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons]

    apply ca_q_step kit true
    beta_reduce
    apply cs_stop_on kit true
    · simp [links, asked, ca_upd_start]
    apply ca_act_step kit true true
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply]
    apply ca_ite_p kit true
    · exact ca_first_not' _ _ _ _ _ _
    apply ca_ite_p kit true (by decide)
    apply ca_ite_p kit true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, taking]
    apply ca_ite_p kit true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply]
    apply ca_ite_p kit true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, hK1, ByteBlame.coordBeforeCommit]
    simp only [Nat.zero_add, Nat.one_ne_zero, one_ne_zero, if_false, ite_false, decide_false, Bool.false_eq_true]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, ByteBlame.gather, ca_each]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    simp only [ca_in0, ↓reduceIte]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply]

    apply ca_ite_t kit true
    · rw [pa_silent _ (pa_olds _) _ _ ?_]
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · intro j
        clear hK1 hK0 hmem hM hK
        rcases cs_cases j with rfl | rfl | rfl
        all_goals
          simp only [cs_t0, cs_t1, cs_t2]
          split_ifs
          all_goals first
            | rfl
            | (exfalso; simp_all)

    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, ByteBlame.lifetime, Sum.getLeft?, Option.elim, Option.map, Option.toList, caHubMap]
    exact (ca_ans_ret _ _ _).2 rfl
  case rest =>
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map, Option.toList, List.append_nil, if_true, ite_true, Bool.false_eq_true, if_false]
    rw [pa_silent _ (pa_olds _) _ _ ?hw]
    · apply ca_not_misled_of _ _ _ rfl
      simp
    · intro j
      clear hK1 hK0 hmem hM hK
      rcases cs_cases j with rfl | rfl | rfl
      all_goals
        simp only [cs_t0, cs_t1, cs_t2]
        split_ifs
        all_goals first
          | rfl
          | (exfalso; simp_all)
theorem cs_control_at : ControlAt true false := by
  obtain ⟨o, ho, y, hy, hm⟩ := cs_stop_run_off
  obtain ⟨o', ho', y', hy', hm'⟩ := cs_stop_run_on
  refine ⟨Tri, kit, 1, csStop, fun _ => [], caResp, o, o', y, y', ByteMove.Run.tri_ok, ByteMove.Run.kit_ok',
    fun pk => ?_, ca_ends, ho, hy, hm, ?_, hy', hm'⟩
  · simp [csStop, Drawless]
  · show Answered caResp (meet kit (csStop fun _ => []) (coordinator 1) {}) [] o'
    rw [← copies Tri kit]
    exact ho'

end MoulinHelped.OnBytes.Witness
