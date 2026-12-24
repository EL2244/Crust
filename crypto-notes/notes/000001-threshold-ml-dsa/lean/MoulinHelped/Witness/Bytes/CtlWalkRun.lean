import MoulinHelped.Witness.Bytes.CtlWalkLast
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (kit)

theorem cw_upd_odd (rule : Bool) (s : Log KG) (c : ℕ) (a b : Bytes) :
    (caUpd kit rule s (.reply c a b) none).odd = s.odd := by
  have hR : ¬ Rare (G := KG) (.reply c a b) none := fun h => h
  unfold caUpd
  rw [decide_eq_false hR, Bool.or_false]
theorem cw_odd (rule : Bool) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : ByteMove.Run.OnBytes.Script) (X : Dig)
    (y₀ y₁ y₂ : Bytes) : (cwLog2 rule h pk S X y₀ y₁ y₂).odd = false := by
  simp only [cwLog2, cwLB, cwLA, cwRe, cw_upd_odd]
theorem cw_misled_miss (key : KeyInfo) (p : Selector KG) (missed : Finset (Party KG)) (h0 : caS0 ∉ missed) :
    BlameFails 1 ((key, p, [(taS, ({ silent := taS } : Finding KG))], missed) : RunSummary KG) := by
  simp only [BlameFails]
  refine Or.inl ⟨le_refl 1, Or.inr (Or.inr (Or.inl ⟨_, List.mem_singleton_self _, fun hT => h0 ?_⟩))⟩
  have := (hT.2.2.1.2 caS0 (by simp [taS])).2
  simpa [ta_C] using this

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
theorem cw_walk {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt Lv g tab h pk S Lo ct d w m) {l₀ l : Hop.Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) :
    CwGoes Lv g l₀ ((d, ((w, m.1), m.2)), l)
        (fun rule => meetC kit rule true (cwK S.key (yOf h pk) (gbName S h pk)) (coordinator 1) { parties := [caS0, caS1, caS2] })
        (fun a df zf => (∀ rule, (a rule).1 = far) ∧ (∀ rule, (a rule).2.2 = false) ∧
          (∃ y, (a false).2.1 = some y ∧ y.2 = [] ∧ BlameFails 1 y.1) ∧ (∃ y, (a true).2.1 = some y ∧ y.2 = [] ∧ ¬ BlameFails 1 y.1) ∧
          CwSt tab h pk S Lo d w m df zf) := by
  obtain ⟨M, hM⟩ := ca_life_pick (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { parties := [caS0, caS1, caS2] })
    (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { ({ parties := [caS0, caS1, caS2] } : Log KG) with cut := ∅ })
    (caK (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { parties := [caS0, caS1, caS2] })) 0 A.home rfl
  have hK : caK (caUp (cwAct S.key (yOf h pk) (gbName S h pk) ∅) { parties := [caS0, caS1, caS2] }) = 4 := by simp [caK, cwAct]
  have hmem : ∃ K0, (Task.plan (.batch [caS0, caS1, caS2].toFinset S.key { attempts := 4, signers := {1, 2, 3} } : Task KG)).party
      (.batch [caS0, caS1, caS2].toFinset S.key { attempts := 4, signers := {1, 2, 3} }) caS0 = .send {} K0 ∧ ∀ r l, ∃ s K', K0 r l = .send s K' :=
    ⟨_, rfl, fun _ _ => ⟨_, _, rfl⟩⟩
  have hK0 := hmem.choose_spec.1
  simp only [cwK, cw_two]
  simp only [hM]
  simp only [caBranch, ByteBlame.batch, LawfulMonad.bind_assoc, hK, Bool.false_eq_true, if_false, cw_up_key, cw_up_roster,
    cw_up_name, cw_act_key, cw_act_roster, cw_act_name, cw_chosen]
  rw [hK0]
  simp only [ca_sbind, ByteBlame.oracles, call, Prog.via, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move]
  apply cw_stepG t (thw_ora kit g _ d _)
  intro l₁ aA d₁ z₁ hA hd₁ hz₁ t₁
  subst d₁ z₁
  simp only [ca_upd_ora_a, hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move]
  apply cw_stepG t₁ (thw_hash kit g _ d _)
  intro l₂ aH d₂ z₂ hH hd₂ hz₂ t₂
  subst d₂ z₂
  simp only [ca_upd_hash, hashAt, ca_smap, ca_smove, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move]
  apply cw_stepG t₂ (thw_hash kit g _ d _)
  intro l₃ aX d₃ z₃ hXe hd₃ hz₃ t₃
  subst d₃ z₃
  have hXk : List.ofFn aX = Approvals.keyOf S.g h S.key.rho S.key.t := by
    subst hA hH hXe; exact gb_keyAt A.sd m g A.table ⟨[], [], S.key.rho, S.key.t, []⟩ rfl rfl
  clear hA hH hXe
  have ks : ({1, 2, 3} : Finset ℕ).sort (· ≤ ·) = [1, 2, 3] := by
    rw [Finset.sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 1) (s := insert 2 {3}) (fun b hb => by simp at hb; omega) (by decide),
      Finset.sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 2) (s := {3}) (fun b hb => by simp at hb; omega) (by decide),
      Finset.sort_singleton]
  simp only [ks, if_true, List.append_nil, List.cons_append, List.nil_append]
  refine cw_pre A aX hXk t₃ (fun l₆ d₆ z₆ y₀ y₁ y₂ t₆ hdead hW hst => ?_)
  refine cw_mid A (fun r l => hmem.choose_spec.2 r l) aX d₆ z₆ y₀ y₁ y₂ t₆ hdead hW (fun l₁₁ rid view t₁₁ => ?_)
  refine cw_last (fun r l => hmem.choose_spec.2 r l) aX _ z₆ y₀ y₁ y₂ rid view t₁₁ hdead (fun l₁₄ t₁₄ => ?_)
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, Sum.getLeft?, Option.elim, ByteBlame.lifetime, caHubMap]
  simp only [ca_up_ret, ca_meet_ret, Bool.false_eq_true, if_false, Option.map, Option.toList, List.append_nil, cw_act_mute,
    Finset.empty_union]
  refine cw_ret t₁₄ _ _ _ ⟨fun _ => rfl, fun rule => ?_, ⟨_, rfl, rfl, ?_⟩, ⟨_, rfl, rfl, ?_⟩, ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2⟩⟩
  · exact cw_odd _ _ _ _ _ _ _ _
  · exact cw_misled_miss _ _ _ (by simp [cwLog2, cwLB, cwLA, caUpd, cwLog1, caTrip, caS0])
  · exact ca_not_misled_of _ _ _ A.home (by
      ext j
      fin_cases j <;> simp [cwLog2, cwLB, cwLA, cwRe, caUpd, cwLog1, Log.after, Holds, caTrip, caS0, caS1, caS2,
        List.range_succ])
end MoulinHelped.OnBytes.Witness
