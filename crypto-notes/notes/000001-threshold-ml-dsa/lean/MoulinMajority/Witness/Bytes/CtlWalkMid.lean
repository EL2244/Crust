import MoulinMajority.Witness.Bytes.CtlWalkPre
import MoulinMajority.Witness.Bytes.RunHub
open Common.Hop MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteMove.Run (kit)

open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwM1 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) :=
  fun j : Party KG => ((caTrip (some y₀) (some y₁) (some y₂) j).bind fun a => ByteBlame.parts (cwL0 h pk S X) j a).getD []
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwB1 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) : Party KG → Message KG :=
  fun j => (cwM1 h pk S X y₀ y₁ y₂ j).body (cwL0 h pk S X).task j
abbrev cwP0 (t : Task KG) : RoundLog KG := { rounds := ([] : ByteBlame.RoundLog KG).map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwV1 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) :=
  ByteBlame.formReply (cwL0 h pk S X) (cwM1 h pk S X y₀ y₁ y₂)
    (pack [(false, (cwL0 h pk S X).task.slots * Packed.openedIn (cwL0 h pk S X).task 11)] ((cwP0 (cwL0 h pk S X).task).clear (cwL0 h pk S X).task (cwB1 h pk S X y₀ y₁ y₂)))
    ((cwP0 (cwL0 h pk S X).task).gives (cwL0 h pk S X).task (0 + 1) (cwB1 h pk S X y₀ y₁ y₂))
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwX1 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) :=
  ((cwL0 h pk S X).cut (cwV1 h pk S X y₀ y₁ y₂).common ((cwV1 h pk S X y₀ y₁ y₂).own caS0)).getD { cs := [], ps := [] }
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwL1' (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X rid view : Dig) : Link KG :=
  { party := caS0, task := Task.batch [caS0, caS1, caS2].toFinset S.key 4, parts := cwParts h pk S (List.ofFn X),
    runBelow := Sum.inl 0, first := 0, keys := 0, sid := List.ofFn rid, digest := List.ofFn view, n := 0 + 1 }
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwR1 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X rid view : Dig) (y₀ y₁ y₂ : Bytes) :=
  (cwL1' h pk S X rid view).common (cwX1 h pk S X y₀ y₁ y₂) { pk := fun _ => [] } 0 (cwV1 h pk S X y₀ y₁ y₂).common
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwL1 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X rid view : Dig) (y₀ y₁ y₂ : Bytes) : Link KG :=
  { (cwL1' h pk S X rid view) with
    ditherSalt := (if 0 + 1 = 2 then (cwX1 h pk S X y₀ y₁ y₂).word else [])
    audited := (if 0 + 1 = 3 then (cwR1 h pk S X rid view y₀ y₁ y₂).audited else ∅) }
abbrev cwLog1 : Log KG :=
  { parties := ([caS0, caS1, caS2, caS0, caS1, caS2] : List (Party KG))
    dead := (List.filter (fun c => decide (∃ j ∈ [caS0, caS1, caS2, caS0, caS1, caS2][c]?, j = caS0)) (List.range 6) ++
    List.filter (fun c => decide (∃ j ∈ [caS0, caS1, caS2, caS0, caS1, caS2][c]?, j = caS1)) (List.range 6) ++
    List.filter (fun c => decide (∃ j ∈ [caS0, caS1, caS2, caS0, caS1, caS2][c]?, j = caS2)) (List.range 6)) }

open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
theorem cw_mid {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt Lv g tab h pk S Lo ct d w m) {Q : (Bool → Aim × Option (Account KG) × Bool) → Hosts KG → (game kit Lv).σ → Prop}
    {K0 : Broadcast KG → (Party KG → Vals) → PreCommit KG (PrepResult KG)}
    {K' : (Finding KG ⊕ PrepResult KG × Link KG × ByteBlame.RoundLog KG × (Party KG → ℕ)) × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (ByteBlame.CoordRuns KG × ByteBlame.View KG)) (Two ByteMove.Reply (Asks KG)) ((KeyInfo × Selector KG × List (List (Party KG) × Finding KG) × List Bytes) × ByteBlame.CoordRuns KG)}
    (hK1 : ∀ r l, ∃ s K', K0 r l = .send s K')
    (X : Dig) {l₀ l₆ : Seen (flagOr kit Lv).V} (d₆ : Hosts KG) (z₆ : (game kit Lv).σ) (y₀ y₁ y₂ : Bytes)
    (t₆ : Tabled g l₀ l₆)
    (hdead : ∀ c, 3 ≤ c ∧ c < 6 → ∃ τ, (ggRestarted kit caS2 (ggRestarted kit caS1 (ggRestarted kit caS0 d₆))).traces[c]? = some τ ∧ τ.live = false)
    (hW : ∀ j, (caTrip y₀ y₁ y₂ j).length = (caFirst j).length)
    (H2 : ∀ (l₁₁ : Seen (flagOr kit Lv).V) (rid view : Dig), Tabled g l₀ l₁₁ →
      CwGoes Lv g l₀ (((ggRestarted kit caS2 (ggRestarted kit caS1 (ggRestarted kit caS0 d₆))), z₆), l₁₁)
        (fun rule => upToC kit rule (fun hh ss => meetC kit rule true (.ask (.inr (cwAct S.key (yOf h pk) (gbName S h pk) ∅)) fun _ => .ret far) hh ss)
          (caHubMap <$> (ByteBlame.coordBeforeCommit S.key (encode (cwParts h pk S (List.ofFn X)))
            (K0 (cwR1 h pk S X rid view y₀ y₁ y₂) (cwR1 h pk S X rid view y₀ y₁ y₂).list) (cwL1 h pk S X rid view y₀ y₁ y₂)
            [(cwL0 h pk S X, cwM1 h pk S X y₀ y₁ y₂, cwV1 h pk S X y₀ y₁ y₂, cwR1 h pk S X rid view y₀ y₁ y₂)]
            (cwV1 h pk S X y₀ y₁ y₂) (cwR1 h pk S X rid view y₀ y₁ y₂) (fun j => (caTrip (some y₀, 3) (some y₁, 4) (some y₂, 5) j).2)
            (List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6,
              {x ∈ (Task.batch [caS0, caS1, caS2].toFinset S.key 4).parties | decide True = true ∧ caTrip (some y₀) (some y₁) (some y₂) x = none})).bind
            K')
          cwLog1) Q) :
    CwGoes Lv g l₀ ((d₆, z₆), l₆) (fun rule => upToC kit rule (fun hh ss => meetC kit rule true (Prog.ask (Sum.inl (Sum.inl (OperatorCall.restart caS0))) fun _ => Prog.ask (Sum.inl (Sum.inl (OperatorCall.restart caS1))) fun _ => Prog.ask (Sum.inl (Sum.inl (OperatorCall.restart caS2))) fun _ => Prog.ask (Sum.inr (cwAct S.key (yOf h pk) (gbName S h pk) ∅)) fun _ => Prog.ask (Sum.inr (cwAct S.key (yOf h pk) (gbName S h pk) ∅)) fun _ => Prog.ret far) hh ss)
        (Prog.ask (.inr (some ((List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6, ∅), { said := fun j => caTrip (some y₀) (some y₁) (some y₂) j })))
          fun a => caHubMap <$> ((cwGTail (cwL0 h pk S X) {} (decide True) (caTrip (some y₀, 3) (some y₁, 4) (some y₂, 5)) a
            (List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6, ∅)).bind fun r =>
              (cwRest S.key (encode (cwParts h pk S (List.ofFn X))) K0 (cwL0 h pk S X) [] {} {} 0 r.1 r.2).bind K'))
        { parties := [caS0, caS1, caS2, caS0, caS1, caS2] }) Q := by
  apply cw_q
  beta_reduce
  apply cw_word
  apply cw_stepG t₆ (gw_restart kit g caS0 d₆ z₆)
  intro l₇ u₇ d₇ z₇ hu₇ hd₇ hz₇ t₇
  subst u₇ z₇
  apply cw_word
  apply cw_stepG t₇ (gw_restart kit g caS1 d₇ z₆)
  intro l₈ u₈ d₈ z₈ hu₈ hd₈ hz₈ t₈
  subst u₈ z₈
  apply cw_word
  apply cw_stepG t₈ (gw_restart kit g caS2 d₈ z₆)
  intro l₉ u₉ d₉ z₉ hu₉ hd₉ hz₉ t₉
  subst u₉ z₉
  apply cw_act
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, cw_act_mute, ca_after_restart, ca_host, cwGTail, cwRest]

  apply cw_ite_p (fun _ => cw_first'' _ _ _ y₀ y₁ y₂ hW ∅ rfl)
  apply cw_ite_p (fun _ => by decide)
  apply cw_ite_p (fun _ => by split_ifs <;> decide)
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, taking, Finset.notMem_empty, if_false, ite_false]
  apply cw_stepG t₉ (thw_hash kit g _ d₉ z₆)
  intro l₁₀ rid d₁₀ z₁₀ hrid hd₁₀ hz₁₀ t₁₀
  subst d₁₀ z₁₀
  apply cw_stepG t₁₀ (thw_hash kit g _ d₉ z₆)
  intro l₁₁ view d₁₁ z₁₁ hview hd₁₁ hz₁₁ t₁₁
  subst d₁₁ z₁₁
  try simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, Finset.notMem_empty, if_false, ite_false]
  apply cw_ite_p (fun _ => by decide)
  try simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, Finset.notMem_empty, if_false, ite_false]
  apply cw_ite_p (fun _ => by simp)
  apply cw_ite_p (fun _ => by decide)
  try simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, Finset.notMem_empty, if_false, ite_false]
  subst d₉ d₈ d₇
  exact H2 l₁₁ rid view t₁₁
end MoulinMajority.OnBytes.Witness
