import MoulinMajority.Witness.Bytes.CtlWalkMid
open Common.Hop MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteMove.Run (kit)

open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwRe (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) (j : Party KG) : ByteMove KG :=
  ByteMove.reply (caTrip (some y₀, 3) (some y₁, 4) (some y₂, 5) j).2 (cwV1 h pk S X y₀ y₁ y₂).common ((cwV1 h pk S X y₀ y₁ y₂).own j)
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwLA (rule : Bool) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) : Log KG :=
  caUpd kit rule cwLog1 (cwRe h pk S X y₀ y₁ y₂ caS0) none
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwLB (rule : Bool) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) : Log KG :=
  caUpd kit rule (cwLA rule h pk S X y₀ y₁ y₂) (cwRe h pk S X y₀ y₁ y₂ caS1) none
open MoulinMajority.ByteMove.Run.OnBytes (Script) in
abbrev cwLog2 (rule : Bool) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) : Log KG :=
  caUpd kit rule (cwLB rule h pk S X y₀ y₁ y₂) (cwRe h pk S X y₀ y₁ y₂ caS2) none
open MoulinMajority.ByteMove.Run.OnBytes (Script yOf gbName) in
abbrev cwMine2 (rule : Bool) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) (y₀ y₁ y₂ : Bytes) :
    ByteBlame.CoordRuns KG :=
  (List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6 ++ List.Ico (1 + 1 + 1 + 1 + 1 + 1) (cwLA rule h pk S X y₀ y₁ y₂).parties.length ++
      List.Ico (cwLA rule h pk S X y₀ y₁ y₂).parties.length (cwLB rule h pk S X y₀ y₁ y₂).parties.length ++
      List.Ico (cwLB rule h pk S X y₀ y₁ y₂).parties.length (cwLog2 rule h pk S X y₀ y₁ y₂).parties.length,
    {x ∈ (Task.batch [caS0, caS1, caS2].toFinset S.key 4).parties | decide True = true ∧ caTrip (some y₀) (some y₁) (some y₂) x = none} ∪
      ((cwAct S.key (yOf h pk) (gbName S h pk) ∅).mute ∪ (cwLog2 rule h pk S X y₀ y₁ y₂).cut) ∪
      {x ∈ (Task.batch [caS0, caS1, caS2].toFinset S.key 4).parties | decide False = true ∧ caTrip (none : Option Bytes) none none x = none})

open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
theorem cw_last {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Q : (Bool → Aim × Option (Account KG) × Bool) → Hosts KG → (game kit Lv).σ → Prop}
    {K0 : Broadcast KG → (Party KG → Vals) → PreCommit KG (PrepResult KG)}
    {K' : (Finding KG ⊕ PrepResult KG × Link KG × ByteBlame.RoundLog KG × (Party KG → ℕ)) × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (ByteBlame.CoordRuns KG × ByteBlame.View KG)) (Two ByteMove.Reply (Asks KG)) ((KeyInfo × Selector KG × List (List (Party KG) × Finding KG) × List Bytes) × ByteBlame.CoordRuns KG)}
    (hK1 : ∀ r l, ∃ s K', K0 r l = .send s K')
    (X : Dig) {l₀ l₁₁ : Seen (flagOr kit Lv).V} (D : Hosts KG) (z₆ : (game kit Lv).σ) (y₀ y₁ y₂ : Bytes) (rid view : Dig)
    (t₁₁ : Tabled g l₀ l₁₁)
    (hdead : ∀ c, 3 ≤ c ∧ c < 6 → ∃ τ, D.traces[c]? = some τ ∧ τ.live = false)
    (H3 : ∀ l₁₄ : Seen (flagOr kit Lv).V, Tabled g l₀ l₁₄ →
      CwGoes Lv g l₀ ((D, z₆), l₁₄) (fun rule => upToC kit rule (fun hh ss => meetC kit rule true (.ret far) hh ss)
        (caHubMap <$> K' (.inl { silent := [caS0, caS1, caS2] }, cwMine2 rule h pk S X y₀ y₁ y₂))
        { cwLog2 rule h pk S X y₀ y₁ y₂ with cut := ∅ }) Q) :
      CwGoes Lv g l₀ ((D, z₆), l₁₁)
        (fun rule => upToC kit rule (fun hh ss => meetC kit rule true (.ask (.inr (cwAct S.key (yOf h pk) (gbName S h pk) ∅)) fun _ => .ret far) hh ss)
          (caHubMap <$> (ByteBlame.coordBeforeCommit S.key (encode (cwParts h pk S (List.ofFn X)))
            (K0 (cwR1 h pk S X rid view y₀ y₁ y₂) (cwR1 h pk S X rid view y₀ y₁ y₂).list) (cwL1 h pk S X rid view y₀ y₁ y₂)
            [(cwL0 h pk S X, cwM1 h pk S X y₀ y₁ y₂, cwV1 h pk S X y₀ y₁ y₂, cwR1 h pk S X rid view y₀ y₁ y₂)]
            (cwV1 h pk S X y₀ y₁ y₂) (cwR1 h pk S X rid view y₀ y₁ y₂) (fun j => (caTrip (some y₀, 3) (some y₁, 4) (some y₂, 5) j).2)
            (List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6,
              {x ∈ (Task.batch [caS0, caS1, caS2].toFinset S.key 4).parties | decide True = true ∧ caTrip (some y₀) (some y₁) (some y₂) x = none})).bind
            K')
          cwLog1) Q := by
  obtain ⟨s₂, K₂, hs₂⟩ := hK1 (cwR1 h pk S X rid view y₀ y₁ y₂) (cwR1 h pk S X rid view y₀ y₁ y₂).list
  rw [hs₂, cw_early, cw_gather]
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, ca_each, Finset.notMem_empty, if_false, ite_false, zero_add, one_ne_zero]

  apply cw_stepG t₁₁ (cww_dead g _ _ _ D (hdead _ (by simp [caTrip, caS0, caS1, caS2])) z₆)
  intro l₁₂ u₁₂ d₁₂ z₁₂ hu₁₂ hd₁₂ hz₁₂ t₁₂
  subst u₁₂ d₁₂ z₁₂
  apply cw_stepG t₁₂ (cww_dead g _ _ _ D (hdead _ (by simp [caTrip, caS0, caS1, caS2])) z₆)
  intro l₁₃ u₁₃ d₁₃ z₁₃ hu₁₃ hd₁₃ hz₁₃ t₁₃
  subst u₁₃ d₁₃ z₁₃
  apply cw_stepG t₁₃ (cww_dead g _ _ _ D (hdead _ (by simp [caTrip, caS0, caS1, caS2])) z₆)
  intro l₁₄ u₁₄ d₁₄ z₁₄ hu₁₄ hd₁₄ hz₁₄ t₁₄
  subst u₁₄ d₁₄ z₁₄
  apply cw_q
  beta_reduce
  apply cw_act
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, Finset.notMem_empty, if_false, ite_false, zero_add, one_ne_zero, cwGTail, cwRest]
  apply cw_ite_t
  · intro rule
    rw [pa_silent _ (pa_olds _) _ _ (fun j => by
      split
      · rfl
      · unfold caTrip; split_ifs <;> rfl)]
    exact Or.inr (Or.inr (Or.inl (by simp)))
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, Finset.notMem_empty, if_false, ite_false, zero_add, one_ne_zero]
  have hY : ∀ C : Finset (Party KG), ByteBlame.sortMessages (cwL1 h pk S X rid view y₀ y₁ y₂)
      (fun j => if j ∈ (cwAct S.key (yOf h pk) (gbName S h pk) ∅).mute ∪ C then none else caTrip none none none j)
      (fun j d => (ByteBlame.parts (cwL1 h pk S X rid view y₀ y₁ y₂) j d).isSome = true) = { silent := [caS0, caS1, caS2] } := by
    intro C
    exact pa_silent _ (pa_olds _) _ _ (fun j => by
      split
      · rfl
      · unfold caTrip; split_ifs <;> rfl)
  simp only [hY]
  exact H3 l₁₄ t₁₄
end MoulinMajority.OnBytes.Witness
