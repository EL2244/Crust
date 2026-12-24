import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlyPure
import Refine.MoulinMajorityFull.Proof.BatchEarlySplit
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import Refine.MoulinMajorityFull.Proof.WireRounds
open MoulinMajority
open moulin_majority_full.dist moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} {Self : Type}

theorem word_fieldIs (t : MoulinMajority.Task G) (c : wire.Field) {v : wire.Vector} {n : ℕ} (hv : OctetsIs v n)
    (h1 : c.kind.val = 7) (h3 : c.entry.val = [v]) (h5 : c.from = .Coordinator) (h6 : c.to = .Old) (m : ℕ) (kept : Bool) :
    FieldIs t m kept c (.word n) := by
  refine ⟨by rw [h5]; rfl, fun _ => by rw [h5, h6]; simp, ?_⟩
  exact ⟨h1, ⟨v, h3, hv⟩, h5⟩

variable [X : MoulinMajority.Rust.Ext]

theorem round2_send_spec (I : prep.Running Self) (x : Self) {t : MoulinMajority.Task G} {cr : alloc.sync.Arc quorum.Quorum}
    (hcr : I.quorum x = ok cr) (hc : QuorumIs cr.val t) (hs : Small t) (hk0 : t.slots = 0) {tries : Usize} (htries : tries.val = t.attempts)
    (hK : t.attempts ≤ 32) (hold : 1 ≤ t.partyList.length) (hbig : 192 * t.partyList.length ≤ Usize.max) (hub : Option batch.CoordinatorPart) {o1 : Option link.Link} {v3 : alloc.vec.Vec U8}
    (hl : I.link x = ok o1) (hk : batch.key_hashes_of o1 = ok v3) :
    round2 I x tries hub ⦃ r => r.1.val = 5632 * t.attempts ∧ (∀ n kept, FieldIs t n kept r.2.1 (.word 64)) ∧
      r.2.1.other_entry.val.length ≤ 4 ∧
      List.Forall₂ (FieldIs t 1 false) r.2.2.1.val [.octets t.partyList, .word 64] ∧ ThinFields r.2.2.1 ∧
      ∃ v4, r.2.2.2.val = [v3, v4] ∧ batch.fresh_of hub 0#usize = ok v4 ⦄ := by
  unfold round2
  have htold : link.TOLD.val = 192 := by simp [link.TOLD]
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  have hsm := hs
  simp only [Small, List.length_append] at hsm
  step as ⟨i, hi⟩
  step as ⟨count, hcount⟩
  step as ⟨v, hv⟩
  refine spec_bind (field_new_spec _ _) fun word hword => ?_
  rw [hcr, bind_tc_ok]
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_count_spec hc hs Side.Old as ⟨i1, hi1⟩
  simp only [sideParties] at hi1
  have hb1 : link.TOLD.val * i1.val ≤ Usize.max := by rw [htold, hi1]; exact hbig
  step as ⟨all, hall⟩
  step with quorum_count_spec hc hs Side.Dealers as ⟨i2, hi2⟩
  simp only [sideParties] at hi2
  have hdl : t.dealers.length ≤ t.partyList.length := by
    have e := placesOf_parties t Side.Dealers
    simp only [sideParties, placesOf, List.drop_zero, Nat.sub_zero] at e
    rw [← e, List.length_take]
    unfold dealersEnd; split <;> omega
  have hb2 : link.TOLD.val * i2.val ≤ Usize.max := by rw [htold, hi2]; omega
  step as ⟨dealers, hdealers⟩
  have hb3 : link.TOLD.val ≤ all.val := by rw [hall, htold, hi1]; omega
  step as ⟨i3, hi3⟩
  step as ⟨v1, hv1⟩
  refine spec_bind (field_new_spec _ _) fun f hf => ?_
  step as ⟨v2, hv2⟩
  simp only [Aeneas.Std.lift, bind_tc_ok]
  have hroute : routeOf f = .Told := routeOf_kind (k := 5) (by simpa [routeKind] using hf.1) (by norm_num)
  step with field_with_other_entry_spec f _ (Or.inr (Or.inr hroute)) as ⟨hashes, hhashes⟩
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨fields1, hfields1⟩
  rw [prep_field_clone, bind_tc_ok]
  step as ⟨fields2, hfields2⟩
  rw [hl, bind_tc_ok, hk, bind_tc_ok]
  step as ⟨data1, hdata1⟩
  obtain ⟨v4, ev4, -⟩ := spec_imp_exists (fresh_of_spec hub 0#usize (by decide))
  rw [ev4, bind_tc_ok]
  step as ⟨data2, hdata2⟩
  have hwordIs : ∀ n kept, FieldIs t n kept word (.word 64) := fun n kept =>
    word_fieldIs t word hv (by simpa [routeKind] using hword.1) (by rw [hword.2.2.1]; rfl) hword.2.2.2.2.1
      hword.2.2.2.2.2 n kept
  have hlen : t.partyList.length = t.parties.card := Finset.length_sort _
  have hent : hashes.entry.val = [v1] := by rw [hhashes, hf.2.2.1]; rfl
  have hoth : hashes.other_entry.val = [v2] := by rw [hhashes]; rfl
  have hfrom : hashes.from = .Old := by rw [hhashes, hf.2.2.2.2.1]; rfl
  have hto : hashes.to = .Coordinator := by rw [hhashes, hf.2.2.2.2.2]; rfl
  have hkind : hashes.kind.val = 5 := by rw [hhashes]; simpa [routeKind] using hf.1
  have hhashIs : FieldIs t 1 false hashes (.octets t.partyList) := by
    refine ⟨by rw [hfrom]; rfl, fun _ => by rw [hfrom, hto]; simp, hkind, ⟨v1, hent, ?_⟩, ⟨v2, hoth, ?_⟩⟩
    · have : i3.val = octetsAt t 1 true := by
        rw [hi3, hall, htold, hi1]; simp only [octetsAt]; simp; rw [hlen]; omega
      rw [← this]; exact hv1
    · have : dealers.val = octetsAt t 1 false := by
        rw [hdealers, htold, hi2]; simp only [octetsAt]; simp [hk0]
      rw [← this]; exact hv2
  refine ⟨?_, hwordIs, by rw [hword.2.2.2.1, hword.2.2.1]; simp, ?_, ?_, ?_⟩
  · rw [hcount, hi, hco, htries]; ring
  · rw [hfields2, hfields1]
    simp only [alloc.vec.Vec.new]
    exact .cons hhashIs (.cons (hwordIs 1 false) .nil)
  · intro c hcm
    rw [hfields2, hfields1] at hcm
    simp [alloc.vec.Vec.new] at hcm
    rcases hcm with rfl | rfl
    · rw [hoth]; simp
    · rw [hword.2.2.2.1, hword.2.2.1]; simp
  · rw [hdata2, hdata1]; simp [alloc.vec.Vec.new]
end Refine.MoulinMajorityFull.Batch
