import Refine.MoulinMajorityFull.Proof.PartyRefWords
import Refine.MoulinMajorityFull.Proof.PartyRefWordsBack
open Refine.MoulinMajorityFull.Rel Rust
open moulin_majority_full.participant moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

theorem waiting_after {p : Signer} {q : SignerQ batch.Ready signing.Signing} {X' : Tables}
    (hm : PartyIs X' (Parts.DutyIs X) (@host.ChainDone.runOn X) p.participant q.party) (a : Std.Array U8 64#usize)
    (gl : List participant.Run)
    (hgl : gl = (p.participant.waiting.items.filter fun e => @Map.look _ _ Rel.runOrder p.participant.signings.items e.1 = some a).map (·.1)) :
    (fun r => if ∃ k ∈ gl, Rel.num k = r then none else q.party.waiting r) =
      fun r => match q.party.phases r with
        | some a' => if a' = Rel.dig a then none else q.party.waiting r
        | none => q.party.waiting r := by
  subst hgl
  funext r
  by_cases hW : q.party.waiting r = none
  · rw [hW]; split_ifs <;> (try split) <;> simp_all
  obtain ⟨k, rfl⟩ : ∃ k, Rel.num k = r := by
    by_contra c; exact hW (hm.waiting.onto r fun k e => c ⟨k, e⟩)
  have hk := hm.waiting.holds k
  have hv := hm.phases.holds k
  obtain ⟨e, he⟩ : ∃ e, @Map.look _ _ Rel.runOrder p.participant.waiting.items k = some e := by
    rcases hz : @Map.look _ _ Rel.runOrder p.participant.waiting.items k with _ | e
    · rw [hz] at hk
      rcases hw : q.party.waiting (Rel.num k) with _ | w
      · exact absurd hw hW
      · rw [hw] at hk; cases hk
    · exact ⟨e, rfl⟩
  have mem : (k, e) ∈ p.participant.waiting.items := by
    simp only [Map.look, Option.map_eq_some_iff] at he
    obtain ⟨x, hx, rfl⟩ := he
    have := List.mem_of_find?_eq_some hx
    have hk' : x.1 = k := by simpa using List.find?_some hx
    rwa [← hk']
  have gone : (∃ k' ∈ (p.participant.waiting.items.filter fun e => @Map.look _ _ Rel.runOrder p.participant.signings.items e.1 = some a).map (·.1),
      Rel.num k' = Rel.num k) ↔ @Map.look _ _ Rel.runOrder p.participant.signings.items k = some a := by
    constructor
    · rintro ⟨k', hk', e'⟩
      obtain rfl := Rel.num_inj e'
      simp only [List.mem_map, List.mem_filter] at hk'
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hk'
      simpa using hx
    · intro c
      exact ⟨k, List.mem_map.2 ⟨(k, e), List.mem_filter.2 ⟨mem, by simpa using c⟩, rfl⟩, rfl⟩
  by_cases c : @Map.look _ _ Rel.runOrder p.participant.signings.items k = some a
  · rw [if_pos (gone.2 c)]
    rw [c] at hv
    rcases hw : q.party.phases (Rel.num k) with _ | d
    · rw [hw] at hv; cases hv
    · rw [hw] at hv
      cases hv with
      | some hd => simp [← hd]
  · rw [if_neg (mt gone.1 c)]
    rcases hw : q.party.phases (Rel.num k) with _ | d
    · rfl
    · rw [hw] at hv
      rcases hl : @Map.look _ _ Rel.runOrder p.participant.signings.items k with _ | a1
      · rw [hl] at hv; cases hv
      · rw [hl] at hv c
        cases hv with
        | some hd =>
          have : ¬ d = Rel.dig a := fun e' => c (by rw [Rel.dig_inj (hd.trans e')])
          simp [this]

theorem take_back_spec {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (nm : Std.Array U8 64#usize) (msg : Slice U8) :
    Signer.take_back p nm msg ⦃ r =>
      SIs r.2 (Words.takeBack q (· = Words.approval X.toTables (Rel.dig nm) (bytes msg.val))) ∧
        r.2.participant.waiting.items.length ≤ p.participant.waiting.items.length ⦄ := by
  unfold Signer.take_back Participant.withdraw approval
  simp only [Std.lift, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (hash_spec (spells_toStr _ (by decide +kernel)) _) fun a ha => ?_
  have hdig : Rel.dig a = Words.approval X.toTables (Rel.dig nm) (bytes msg.val) := by
    have e1 : List.ofFn (Rel.dig nm) = bytes nm.val := ofFn_fixed _ _ (by simp)
    rw [ha, Words.approval, e1]
    simp [Rel.dig, fixed, parts, Array.make]
    exact fixed_arr 64#usize _
  refine spec_bind (Rel.MapIs.remove Rel.dig_inj Rel.dig_cmp h.party.messages a) fun res hres => ?_
  obtain ⟨o, bm⟩ := res
  obtain ⟨-, hbm⟩ := hres
  have ha0 := hdig
  refine spec_bind (Pₘ := fun m => m = { p.participant with messages := bm, waiting := m.waiting } ∧
      Rel.MapIs Rel.runOrder Rel.num (Rel.WaitIs (Parts.DutyIs X) (@host.ChainDone.runOn X)) m.waiting
        (Words.takeBack q (· = Words.approval X.toTables (Rel.dig nm) (bytes msg.val))).party.waiting ∧
      m.waiting.items.length ≤ p.participant.waiting.items.length) ?_ fun m hm => ?_
  · refine spec_bind (Pₘ := fun c => c = ⟨p.participant.waiting.items⟩) ((spec_ok _).2 rfl) fun ch hch => ?_
    subst hch
    refine spec_bind (withdraw_loop_spec _ h.party.phases.rises a _ hf) fun g hg => ?_
    refine spec_mono (forget_spec { p.participant with messages := bm } h.party.waiting _) fun m' ⟨hm1, hm2, hm3⟩ => ⟨?_, ?_, hm3⟩
    · exact hm1
    · rw [waiting_after h.party a _ (by rw [Code.deref_val, hg])] at hm2
      unfold Words.takeBack
      rw [hdig] at hm2
      convert hm2 using 1
      funext r
      rcases hw : q.party.phases r with _ | a' <;> simp [hw]
  obtain ⟨hm1, hm2, hm3⟩ := hm
  refine spec_bind (hash_spec (spells_toStr _ (by decide +kernel)) _) fun a2 ha2 => ?_
  have e2 : a2 = a := ha2.trans ha.symm
  subst e2
  refine spec_bind (Rel.MapIs.remove Rel.dig_inj Rel.dig_cmp h.messages a2) fun res hres => ?_
  obtain ⟨o2, bm2⟩ := res
  obtain ⟨-, hbm2⟩ := hres
  refine (spec_ok _).2 ⟨?_, hm3⟩
  rw [hdig] at hbm hbm2
  have hmsg : Rel.MapIs Rel.digOrder Rel.dig (fun _ _ => True) bm
      (fun d => if (Words.takeBack q (· = Words.approval X.toTables (Rel.dig nm) (bytes msg.val))).party.messages d = true
        then some () else none) := by
    convert hbm using 1
    funext d
    unfold Words.takeBack
    by_cases c : d = Words.approval X.toTables (Rel.dig nm) (bytes msg.val)
    · subst c; simp
    · simp [c]
  have hs : Rel.MapIs Rel.digOrder Rel.dig (fun x y => Rel.dig x.1 = y.1 ∧ Option.map (fun h => bytes h.val) x.2 = y.2) bm2
      (Words.takeBack q (· = Words.approval X.toTables (Rel.dig nm) (bytes msg.val))).messages := by
    convert hbm2 using 1
    funext d
    unfold Words.takeBack
    by_cases c : d = Words.approval X.toTables (Rel.dig nm) (bytes msg.val)
    · subst c; simp
    · simp [c]
  have hmem : PartyIs X.toTables (Parts.DutyIs X) (@host.ChainDone.runOn X) m
      (Words.takeBack q (· = Words.approval X.toTables (Rel.dig nm) (bytes msg.val))).party := by
    rw [hm1] at hm2 ⊢
    exact ⟨h.party.host, h.party.committee, h.party.keyGens, hmsg, h.party.phases, h.party.approvals, hm2,
      h.party.ready, h.party.started⟩
  exact ⟨hmem, h.number, h.committee, h.title, h.keyGens, hs⟩
end RefWords
end Refine.MoulinMajorityFull
