import MoulinHelped.Witness.Bytes.CtlStopWRun
open Common.Hop MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (kit)

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT gbCommon gbPrivate) in
theorem sw_run_meet {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt Lv g tab h pk S Lo ct d w m) (Wk : ByteMove.Run.Walks) (st : ByteMove.Run.OnBytes.Steps S Lo)
    (hr : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid) (en : ByteMove.Run.OnBytes.EndsE Lo)
    (core : ∀ m, Lo.core m = m.1.2) (pz : PrZero kit tab) {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) :
    SwGoes Lv g l₀ ((d, ((w, m.1), m.2)), l)
      (meetC kit true true (swTail (cwAct S.key (yOf h pk) (gbName S h pk)) (gbCommon S) (gbPrivate S)) (coordinator 1) { parties := [caS0, caS1, caS2] })
      (fun a df zf => ∃ y, a = (far, some y, false) ∧ ¬ BlameFails 1 y.1 ∧ y.2 = [] ∧ KlTail w m d zf.1.1 (zf.1.2, zf.2) df) := by
  have htab : (fun v => (g (.inr v) : (game kit Lv).V v)) = tab := funext A.table
  obtain ⟨L₀, L₁, L₂, y₀, y₁, y₂, m₁, m₂, m₃, ans0, ans1, ans2, post, wl3, runs3, core3, core3', q1, q2, q3, q4, q5, q6, q7, q8, q9, q10,
    q11, named, short, p1, p2, p3, p4, p5, p6, ⟨b0t, b0, b0'⟩, ⟨b1t, b1, b1'⟩, ⟨b2t, b2, b2'⟩⟩ := ByteMove.Run.OnBytes.gb_three A.sd A.ky A.home A.round
  have gr0 := pr_grow_answers pz (by trivial) ans0
  have gr1 := pr_grow_answers pz (by trivial) ans1
  have gr2 := pr_grow_answers pz (by trivial) ans2
  rw [← htab] at ans0 ans1 ans2
  have bs0 := gb_of_answers kit (L := Lv) (g := g) ans0
  have bs1 := gb_of_answers kit (L := Lv) (g := g) ans1
  have bs2 := gb_of_answers kit (L := Lv) (g := g) ans2
  have hX := gb_keyAt A.sd m g A.table ⟨[], [], S.key.rho, S.key.t, []⟩ rfl rfl
  obtain ⟨r₀, -, W0⟩ := cww_start A caS0 _ hX bs0
  obtain ⟨r₁, -, W1⟩ := cww_start A caS1 _ hX bs1
  obtain ⟨r₂, -, W2⟩ := cww_start A caS2 _ hX bs2
  clear bs0 bs1 bs2
  have hW : ∀ j, (caTrip y₀ y₁ y₂ j).length = (caFirst j).length := by
    intro j
    rcases j with ⟨_ | _ | _ | n, hj⟩
    · exact cw_len_first S caS0 y₀ L₀.seeds b0 b0'
    · exact cw_len_first S caS1 y₁ L₁.seeds b1 b1'
    · exact cw_len_first S caS2 y₂ L₂.seeds b2 b2'
    · exact absurd hj (by simp only [ByteMove.Run.Tri, Witness.trio]; omega)
  obtain ⟨M, hM⟩ := ca_life_pick (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { parties := [caS0, caS1, caS2] })
    (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { ({ parties := [caS0, caS1, caS2] } : Log KG) with cut := ∅ })
    (caK (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { parties := [caS0, caS1, caS2] })) 0 A.home rfl
  have hK : caK (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { parties := [caS0, caS1, caS2] }) = 4 := by simp [caK, cwAct]
  have hmem : ∃ K0, (Task.plan (.batch [caS0, caS1, caS2].toFinset S.key { attempts := 4, signers := {1, 2, 3} } : Task KG)).party
      (.batch [caS0, caS1, caS2].toFinset S.key { attempts := 4, signers := {1, 2, 3} }) caS0 = .send {} K0 ∧ ∀ r l, ∃ s K', K0 r l = .send s K' :=
    ⟨_, rfl, fun _ _ => ⟨_, _, rfl⟩⟩
  have ks : ({1, 2, 3} : Finset ℕ).sort (· ≤ ·) = [1, 2, 3] := by
    rw [Finset.sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 1) (s := insert 2 {3}) (fun b hb => by simp at hb; omega) (by decide),
      Finset.sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 2) (s := {3}) (fun b hb => by simp at hb; omega) (by decide),
      Finset.sort_singleton]
  have hK0 := hmem.choose_spec.1
  choose s₁ K₁ hK1 using hmem.choose_spec.2
  simp only [swTail, cw_two]
  simp only [hM]
  simp only [caBranch, sw_batch, LawfulMonad.bind_assoc, hK, Bool.false_eq_true, if_false, cw_up_key, cw_up_roster, cw_up_name, cw_act_key, cw_act_roster, cw_act_name, cw_chosen]
  rw [hK0]
  simp only [ca_sbind, ByteBlame.oracles, call, Prog.via, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move]
  apply sws_step t (thw_ora kit g _ d _)
  intro l₁ t₁
  simp only [ca_upd_ora_a, hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move]
  apply sws_step t₁ (thw_hash kit g _ d _)
  intro l₂ t₂
  simp only [ca_upd_hash, hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move]
  apply sws_step t₂ (thw_hash kit g _ d _)
  intro l₃ t₃
  simp only [ca_upd_hash, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_sbind,
    sw_early, ByteBlame.gather, LawfulMonad.bind_assoc, if_true, ca_in, ca_each]
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  rw [ks]
  apply sws_step t₃ (W0 _ rfl)
  intro l₄ t₄
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  apply sws_step t₄ (W1 _ (by rfl))
  intro l₅ t₅
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  apply sws_step t₅ (W2 _ (by rfl))
  intro l₆ t₆
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  apply sws_q
  beta_reduce

  apply sws_refused true
  · simp [links, ca_asked, caUpd, Log.after]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, ite_false]
  apply sws_act
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, cw_act_mute, swEA]
  apply sws_ite_t true
  · rw [pa_silent _ (pa_olds _) _ _ ?hw]
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · intro j
      exact ca_ite_mem (Finset.mem_univ j)
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, sw_br_found, ByteBlame.lifetime, Sum.getLeft?, Option.elim, caHubMap, ca_up_ret, ca_meet_ret]
  refine sws_ret t₆ _ _ _ ⟨_, Prod.ext rfl (Prod.ext rfl ?odd), ?mis, rfl, ?tail⟩
  case odd =>
    clear * - t₆
    simp [caUpd, Log.after, Rare]
    repeat' apply And.intro
    all_goals exact Bool.eq_false_iff.2 fun h => False.elim (@of_decide_eq_true _ (Classical.propDecidable _) h)
  case tail =>
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · have e := core3'
      rw [core, core] at e
      exact e
    · exact pr_grow_trans kit _ _ _ gr0 (pr_grow_trans kit _ _ _ gr1 gr2)
    · simp [ggStart]
    · simp [ggStart]
    · simp [ggStart]
  case mis =>
    simp only [Option.map, Option.toList, List.append_nil, Bool.false_eq_true, if_false, ite_false]
    rw [pa_silent _ (pa_olds _) _ _ ?hw2]
    · apply ca_not_misled_of _ _ _ A.home
      clear * - t₆
      simp
    · intro j
      exact ca_ite_mem (Finset.mem_univ j)

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT gbCommon gbPrivate) in
theorem sw_walk_stop {g : (z : (whole kit 1).Z) → (whole kit 1).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt 1 g tab h pk S Lo ct d w m) (pz : PrZero kit tab) (Wk : ByteMove.Run.Walks)
    (st : ByteMove.Run.OnBytes.Steps S Lo) (hr : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid)
    (en : ByteMove.Run.OnBytes.EndsE Lo) (core : ∀ m, Lo.core m = m.1.2) {l₀ l : Seen (flagOr kit 1).V}
    (t : Tabled g l₀ l) :
    ∃ (d₁ d₂ : Hosts KG) (w₁ w₂ : Wires KG) (m₁ m₂ : ByteMove.Run.Below) (l₁ l₂ : Seen (flagOr kit 1).V)
      (y y' : Account KG), Tabled g l₀ l₁ ∧ Tabled g l₀ l₂ ∧ KlTail w m d w₁ m₁ d₁ ∧
      KlTail w m d w₂ m₂ d₂ ∧ BlameFails 1 y.1 ∧ ¬ BlameFails 1 y'.1 ∧ y.2 = [] ∧
      Goes (whole kit 1) g ((d, ((w, m.1), m.2)), l)
        (meetC kit true false (swTail (cwAct S.key (yOf h pk) (gbName S h pk)) (gbCommon S) (gbPrivate S)) (coordinator 1)
          { parties := [caS0, caS1, caS2] }) (far, some y, false) ((d₁, ((w₁, m₁.1), m₁.2)), l₁) ∧
      Goes (whole kit 1) g ((d, ((w, m.1), m.2)), l)
        (meetC kit true true (swTail (cwAct S.key (yOf h pk) (gbName S h pk)) (gbCommon S) (gbPrivate S)) (coordinator 1)
          { parties := [caS0, caS1, caS2] }) (far, some y', false) ((d₂, ((w₂, m₂.1), m₂.2)), l₂) := by
  obtain ⟨d₁, z₁, l₁, a, t₁, ⟨y, rfl, hm, hy, k₁⟩, g₁⟩ := sw_run_offE A Wk st hr en core pz t
  obtain ⟨d₂, z₂, l₂, a', t₂, ⟨y', rfl, hm', -, k₂⟩, g₂⟩ := sw_run_meet A Wk st hr en core pz t
  exact ⟨d₁, d₂, z₁.1.1, z₂.1.1, (z₁.1.2, z₁.2), (z₂.1.2, z₂.2), l₁, l₂, y, y', t₁, t₂, k₁, k₂, hm, hm', hy, g₁, g₂⟩
end MoulinHelped.OnBytes.Witness
