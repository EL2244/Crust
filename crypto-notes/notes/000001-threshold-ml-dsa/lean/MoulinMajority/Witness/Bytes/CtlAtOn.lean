import MoulinMajority.Witness.Bytes.CtlAtLem
open MoulinMajority.ByteBlame MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteMove.Run (Tri kit)

theorem ca_rule_on : ∃ o, Answered caResp (meetC kit true true (caRule fun _ => []) (coordinator 1) {}) [] o ∧ ∃ y, o.2.1 = some y ∧ ¬ BlameFails 1 y.1 := by
  obtain ⟨M, hM⟩ := ca_life_pick (caUp (caAct ∅) {}) (caUp (caAct ∅) {}) (caK (caUp (caAct ∅) {})) 0 rfl rfl
  have hK : caK (caUp (caAct ∅) {}) = 4 := by simp [caK, caAct]
  have hmem := ca_member (G := Tri) [caS0, caS1, caS2].toFinset (caAct ∅).key 4 caS0
  have hK0 := hmem.choose_spec.1
  choose s₁ K₁ hK1 using hmem.choose_spec.2
  apply Exists.intro
  refine ⟨?run, ?rest⟩
  case run =>
    show Answered caResp (meetC kit true true (.ask (.inr (caAct ∅)) fun _ => .ask (.inr (caAct ∅)) fun _ =>
      .ask (.inl (.inl (.restart caS0))) fun _ => .ask (.inr (caAct ∅)) fun _ => .ask (.inr (caAct {caS1, caS2})) fun _ => .ret caAim) (coordinator 1) {}) [] _
    rw [ca_two_eq]
    rw [hM]
    simp only [caBranch, ByteBlame.batch, LawfulMonad.bind_assoc, hK, Bool.false_eq_true, if_false]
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
    apply ca_word_step kit true true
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
        try simp only [if_true, ite_true, Finset.union_empty]
        rcases j with ⟨_ | _ | _ | n, hj⟩
        · apply ca_ite_none
          unfold caTrip
          simp only [Fin.val_mk, if_true, ite_true]
          unfold caReply
          rw [if_pos (Or.inr ?_)]
          simp only [logOf, List.foldl_append, List.foldl_cons, List.foldl_nil, ca_after_fn, ca_after_ora, ca_after_start,
            ca_after_restart, ca_after_reply, ca_host]
          simp [caS0, caS1, caS2, List.range_succ]
        · apply ca_ite_mem
          exact Finset.mem_insert_self caS1 {caS2}
        · apply ca_ite_mem
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self caS2)
        · exact absurd hj (by simp only [Tri, trio]; omega)

    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, ca_ans_ask, ca_r_ora, ca_r_fn, ca_r_start, ca_r_word, ca_r_stop, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_up_q, ca_up_ret, ca_meet_word, ca_meet_act, ca_meet_ret, ca_asked, ca_asked_ret, ca_after_fn, ca_after_ora, ca_after_start, ca_after_reply, ca_after_stop, ca_after_restart, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, Finset.notMem_empty, if_false, ite_false, ca_trip_fst, ca_trip_first, ca_first_not, not_false_eq_true, ca_pbind_assoc, ca_upd_reply, ca_r_reply, ByteBlame.lifetime, Sum.getLeft?, Option.elim, Option.map, Option.toList, caHubMap]
    exact (ca_ans_ret _ _ _).2 rfl
  case rest =>
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map, Option.toList, List.append_nil, if_true, ite_true, Bool.false_eq_true, if_false]
    rw [pa_silent _ (pa_olds _) _ _ ?hw]
    · apply ca_not_misled_of _ _ _ rfl
      ext j
      fin_cases j <;> simp [caS0, caS1, caS2, List.range_succ, caTrip, ca_host]
    · intro j
      try simp only [if_true, ite_true, Finset.union_empty]
      rcases j with ⟨_ | _ | _ | n, hj⟩
      · apply ca_ite_none
        unfold caTrip
        simp only [Fin.val_mk, if_true, ite_true]
        unfold caReply
        rw [if_pos (Or.inr ?_)]
        simp only [logOf, List.foldl_append, List.foldl_cons, List.foldl_nil, ca_after_fn, ca_after_ora, ca_after_start,
          ca_after_restart, ca_after_reply, ca_host]
        simp [caS0, caS1, caS2, List.range_succ]
      · apply ca_ite_mem
        exact Finset.mem_insert_self caS1 {caS2}
      · apply ca_ite_mem
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self caS2)
      · exact absurd hj (by simp only [Tri, trio]; omega)
end MoulinMajority.OnBytes.Witness
