import MoulinHelped.Witness.Bytes.CtlStopWCut
import MoulinHelped.Witness.Bytes.CtlStopWReply
import MoulinHelped.Witness.Bytes.CtlWalkBatch
import MoulinHelped.Witness.Bytes.RunHub
import MoulinHelped.Witness.Bytes.RunVerdict
open MoulinHelped.ByteBlame MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (kit)

theorem sw_trip_some (y₀ y₁ y₂ : Bytes) (c0 c1 c2 : ℕ) (i : Party KG) :
    ((caTrip (some y₀, c0) (some y₁, c1) (some y₂, c2) i).1.getD []) = caTrip y₀ y₁ y₂ i := by
  rw [ca_trip_fst]; unfold caTrip; split_ifs <;> rfl
theorem sw_nonce_len (y₀ y₁ y₂ : Bytes) (hW : ∀ j, (caTrip y₀ y₁ y₂ j).length = (caFirst j).length) (i : Party KG) :
    ((caTrip y₀ y₁ y₂ i).take 64).length = 64 := by
  rw [List.length_take, hW]; simp only [caFirst, List.length_replicate]; split_ifs <;> omega

theorem sw_trace45 (d : Hosts KG) (tl : d.traces.length = 3) (P0 P1 P2 : List Bytes) (r0 r1 r2 : Report) (ro : Bytes)
    (x0 x1 x2 : List Bytes) (y0 y1 y2 : Bytes) :
    (ggStart (ggStart (ggStart d caS0 P0 r0 ro x0 (some y0)) caS1 P1 r1 ro x1 (some y1)) caS2 P2 r2 ro x2 (some y2)).traces[4]? =
      some { party := caS1, parts := P1, r := r1, new := ro, makes := false, joins := false } ∧
    (ggStart (ggStart (ggStart d caS0 P0 r0 ro x0 (some y0)) caS1 P1 r1 ro x1 (some y1)) caS2 P2 r2 ro x2 (some y2)).traces[5]? =
      some { party := caS2, parts := P2, r := r2, new := ro, makes := false, joins := false } := by
  constructor <;> simp [ggStart, tl]

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT gbCommon gbPrivate) in
theorem sw_run_offE {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt Lv g tab h pk S Lo ct d w m) (Wk : ByteMove.Run.Walks) (st : ByteMove.Run.OnBytes.Steps S Lo)
    (hr : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid) (en : ByteMove.Run.OnBytes.EndsE Lo)
    (core : ∀ m, Lo.core m = m.1.2) (pz : PrZero kit tab) {l₀ l : Hop.Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) :
    SwGoes Lv g l₀ ((d, ((w, m.1), m.2)), l)
      (meetC kit true false (swTail (cwAct S.key (yOf h pk) (gbName S h pk)) (gbCommon S) (gbPrivate S)) (coordinator 1) { parties := [caS0, caS1, caS2] })
      (fun a df zf => ∃ y, a = (far, some y, false) ∧ BlameFails 1 y.1 ∧ y.2 = [] ∧ KlTail w m d zf.1.1 (zf.1.2, zf.2) df) := by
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
    · exact absurd hj (by simp only [ByteMove.Run.Tri, trio]; omega)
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

  refine sws_reply_meetE htab Wk A.sd A.home st hr en _ ?nl ?mates ?hl3 runs3 core3 q1 q2 q4 q6 q7 q8 q9 q10 ?r11 short named _
    (sw_trace3 d A.tl _ _ _ _ _ _ _ _ _ _ _ _ _) rfl rfl rfl rfl t₆ ?k
  case nl =>
    intro i
    simp only [swNonces, ca_asked, Option.bind, sw_trip_some]
    exact sw_nonce_len y₀ y₁ y₂ hW i
  case mates =>
    intro i
    simp only [swNonces, ca_asked, Option.bind, sw_trip_some]
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact ⟨L₀, by simp, q1, b0t.symm⟩
    · exact ⟨L₁, by simp, p1, b1t.symm⟩
    · exact ⟨L₂, by simp, p4, b2t.symm⟩
    · exact absurd hi (by simp only [ByteMove.Run.Tri, trio]; omega)
  case hl3 => simp [wl3]
  case r11 =>
    simp only [swNonces, ca_asked, Option.bind, sw_trip_some]
    exact b0t.symm

  case k =>
    intro y₃ y₄ d₄ w₄ w₅ m₄ m₅ lk τ' l' t' e3 lv se n0 mk jn eo ed ero esp a₃ a₄ ec3 er3 ec4 er4 b4 hlk hop hlen
    simp only [Option.isSome_some, if_true, ite_true, ca_after_reply]
    apply sws_pass
    apply sws_step t' (gw_stop kit g 3 d₄ τ' e3 lv b4)
    intro l₇ t₇
    simp only [ca_after_stop]
    apply sws_word
    apply sws_step t₇ (gw_restart kit g caS1 _ _)
    intro l₈ t₈
    apply sws_word
    apply sws_step t₈ (gw_restart kit g caS2 _ _)
    intro l₉ t₉
    apply sws_act
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, cw_act_mute, ca_after_restart, ca_host, ca_after_stop, ca_after_reply]

    simp only [swEA]
    apply sws_ite_p true
    · exact cw_first'' _ _ _ y₀ y₁ y₂ hW _ (by simp [caUpd, Holds])
    apply sws_ite_p true (by decide)
    apply sws_ite_p true (by split_ifs <;> decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, taking]
    apply sws_step t₉ (thw_hash kit g _ _ _)
    intro l₁₀ t₁₀
    apply sws_step t₁₀ (thw_hash kit g _ _ _)
    intro l₁₁ t₁₁
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
    apply sws_ite_p true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
    apply sws_ite_p true (by simp)
    apply sws_ite_p true (by decide)
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, hK1, sw_early]
    simp only [Nat.zero_add, Nat.one_ne_zero, one_ne_zero, if_false, ite_false, decide_false, Bool.false_eq_true]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, ByteBlame.gather, ca_each]

    have e3' : (ggRestarted kit caS2 (ggRestarted kit caS1 d₄)).traces[3]? =
        some { { τ' with live := τ'.live && decide (kit.host τ'.party ≠ caS1) } with
          live := (τ'.live && decide (kit.host τ'.party ≠ caS1)) && decide (kit.host τ'.party ≠ caS2) } := by
      rw [sw_restart_trace, sw_restart_trace, e3]; rfl
    have lv' : ((τ'.live && decide (kit.host τ'.party ≠ caS1)) && decide (kit.host τ'.party ≠ caS2)) = true := by
      simp [lv, se, kit, caS0, caS1, caS2]
    simp only [ca_in0 _ _ caS0, ↓reduceIte]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
    apply sws_step t₁₁ (gw_later kit g 3 _ _ _ _ e3' lv' n0 mk jn (gb_closed kit g 3 _ _ _ lk hlk hop))
    intro l₁₂ t₁₂

    simp only [ca_in0 _ _ caS1, ↓reduceIte]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
    apply sws_step t₁₂ (cww_dead g 4 _ _ _ ?hd4 _)
    case hd4 =>
      rw [(sw_after _ 3 _ _ _ e3').2.1 4 (by decide), sw_restart_trace, sw_restart_trace, eo 4 (by decide),
        (sw_trace45 d A.tl _ _ _ _ _ _ _ _ _ _ _ _ _).1]
      exact ⟨_, rfl, by simp [kit, caS1, caS2]⟩
    intro l₁₃ t₁₃
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
    simp only [ca_in0 _ _ caS2, ↓reduceIte]
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
    apply sws_step t₁₃ (cww_dead g 5 _ _ _ ?hd5 _)
    case hd5 =>
      rw [(sw_after _ 3 _ _ _ e3').2.1 5 (by decide), sw_restart_trace, sw_restart_trace, eo 5 (by decide),
        (sw_trace45 d A.tl _ _ _ _ _ _ _ _ _ _ _ _ _).2]
      exact ⟨_, rfl, by simp [kit, caS1, caS2]⟩
    intro l₁₄ t₁₄
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]

    apply sws_q
    beta_reduce
    apply sws_act
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, cw_act_mute, swEA]
    apply sws_ite_t true
    · rw [pa_silent _ (pa_olds _) _ _ ?hw]
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · intro j
        apply ca_ite_none
        rw [if_neg (Finset.notMem_empty j)]
        unfold caTrip
        split_ifs <;> rfl
    simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, sw_br_found, ByteBlame.lifetime, Sum.getLeft?, Option.elim, caHubMap, ca_up_ret, ca_meet_ret]
    refine sws_ret t₁₄ _ _ _ ⟨_, Prod.ext rfl (Prod.ext rfl ?odd), ?mis, rfl, ?tail⟩
    case odd =>
      clear * - t₁₄
      simp [caUpd, Log.after, Rare]
      repeat' apply And.intro
      all_goals exact Bool.eq_false_iff.2 fun h => False.elim (@of_decide_eq_true _ (Classical.propDecidable _) h)
    case tail =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e := ec4.trans (ec3.trans core3')
        rw [core, core] at e
        exact e
      · exact er4.trans er3
      · exact pr_grow_trans kit _ _ _ gr0 (pr_grow_trans kit _ _ _ gr1 (pr_grow_trans kit _ _ _ gr2
          (pr_grow_trans kit _ _ _ (pr_grow_answers pz (by trivial) a₃) (pr_grow_answers pz (by trivial) a₄))))
      · simp [ggAfter, ggRestarted, ed, ggStart]
      · simp [ggAfter, ggRestarted, ero, ggStart]
      · simp [ggAfter, ggRestarted, esp, ggStart]
    case mis =>
      simp only [Option.map, Option.toList, List.append_nil, Bool.false_eq_true, if_false, ite_false]
      rw [pa_silent _ (pa_olds _) _ _ ?hw2]
      · apply ca_misled_of _ _ _ A.home
        clear * - t₁₄
        simp only [ca_upd_ora_a, ca_upd_hash, ca_upd_start, ca_upd_reply]
        ext j
        fin_cases j <;> simp [caS0, caS1, caS2, List.range_succ, caTrip, ca_host, Holds, caUpd, Log.after]
      · intro j
        apply ca_ite_none
        rw [if_neg (Finset.notMem_empty j)]
        unfold caTrip
        split_ifs <;> rfl
end MoulinHelped.OnBytes.Witness
