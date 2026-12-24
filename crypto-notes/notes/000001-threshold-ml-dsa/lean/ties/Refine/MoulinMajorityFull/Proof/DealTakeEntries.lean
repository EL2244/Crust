import Refine.MoulinMajorityFull.Proof.DealTakePoints
open Common Rust Moulin MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pts_bits_p : field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS.val = 44 := by
  unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS; rfl
omit X in
theorem pts_bits_q : field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS.val = 23 := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS; rfl

omit X in
theorem pts_within_spec (r : core.ops.range.Range Usize) (p : Usize) :
    engine.deal.within r p ⦃ v => v = decide (r.start.val ≤ p.val ∧ p.val < r.end.val) ⦄ := by
  unfold engine.deal.within
  split
  · rename_i h; simp only [spec_ok]; rw [decide_eq_decide]; scalar_tac
  · rename_i h; simp only [spec_ok]; symm; rw [decide_eq_false_iff_not]; scalar_tac

section
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]
def dealPointsL (L : Laws I m) (H : Here G) (b : Bool) (bits me : ℕ) (got : Bytes) (own : List F) :
    List (ZMod m) :=
  (List.range (dealCount H.l.task b m)).map fun n => ∑ k ∈ range (dealersEnd H.l.task),
    ((G.point (placeParty H.l.task k H.l.party) : ℕ) : ZMod m) ^ (n % H.l.task.width) *
      heldFin L H b bits me (dealSize H.l.task b) (dealStart H.l.task b m) (dealLength H.l.task b m) got own k (n / H.l.task.width)
end

theorem deal_take_entries_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage}
    (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task)
    (hnp : NewPoints H.l.task) {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (hu : DealUnspent H b)
    (hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party)
    (hrun : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (own : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq))
    (hown : x.place.val < dealersEnd H.l.task →
      ((show alloc.vec.Vec field.Fp from own.1).val.length = ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ∧
        Goods fpLaws (show alloc.vec.Vec field.Fp from own.1).val) ∧
      ((show alloc.vec.Vec field.Fq from own.2).val.length = ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from own.2).val))
    (form : Slice wire.Vector) (hform : List.Forall₂ VecIs form.val (dealForm H.l.task b)) (got : Slice U8)
    (hgot : ∀ m ∈ [Moulin.P, q], ∀ k < dealersEnd H.l.task, k ≠ x.place.val → dealsOf H.l.task b x.place.val k →
      dealSize H.l.task b * sentBefore x.place.val (dealsOf H.l.task b x.place.val) k + dealStart H.l.task b m +
        dealLength H.l.task b m ≤ got.val.length)
    (room : Usize) (hroom : (H.l.task.plan.count H.l.task b).1 + room.val ≤ Usize.max)
    (hcap : (H.l.task.plan.count H.l.task b).1 ≤ 4194302 ∧ (H.l.task.plan.count H.l.task b).2 ≤ 4194302) :
    d.take_entries x own form got room ⦃ p =>
      (inSide H.l.task (dealSide H.l.task b) x.place.val →
        Goods fpLaws (show alloc.vec.Vec field.Fp from p.1).val ∧
        (show alloc.vec.Vec field.Fp from p.1).val.map fpLaws.val =
          dealPointsL fpLaws H b 44 x.place.val (bytes got.val) (show alloc.vec.Vec field.Fp from own.1).val ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from p.2).val ∧
        (show alloc.vec.Vec field.Fq from p.2).val.map fqLaws.val =
          dealPointsL fqLaws H b 23 x.place.val (bytes got.val) (show alloc.vec.Vec field.Fq from own.2).val) ∧
      (¬ inSide H.l.task (dealSide H.l.task b) x.place.val →
        (show alloc.vec.Vec field.Fp from p.1).val = [] ∧ (show alloc.vec.Vec field.Fq from p.2).val = []) ⦄ := by
  have hq : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  unfold engine.deal.Deal.take_entries
  obtain ⟨own1, own2⟩ := own
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_places_spec hx.group hs d.«to» as ⟨r, hr1, hr2⟩
  step with pts_within_spec r x.place as ⟨v, hv⟩
  have hside : d.«to» = dealSide H.l.task b := by rw [hd.side]; rfl
  rw [hside] at hr1 hr2
  split
  · rename_i hin
    have hin' : inSide H.l.task (dealSide H.l.task b) x.place.val := by
      rw [hv] at hin; simp only [decide_eq_true_eq] at hin; unfold inSide; omega
    step with deal_points_spec fpLaws (.inl rfl) (bw := field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS) rfl
      (by rw [pts_bits_p]; omega) (by rw [pts_bits_p]; omega) (by rw [pts_bits_p]; simp [show Moulin.P ≠ q from hq.symm]; rfl)
      ok f hx hl hn ht hs hnp hd hu hpart hrun own1
      (fun h => by simpa [dealCount] using (hown h).1) form hform got
      (fun k hk hne hdk => hgot Moulin.P (by simp) k hk hne hdk) room (by simpa [dealCount] using hroom) hcap
      as ⟨s1, hs1a, hs1b⟩
    step with deal_points_spec fqLaws (.inr rfl) (bw := field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS) rfl
      (by rw [pts_bits_q]; omega) (by rw [pts_bits_q]; omega) (by rw [pts_bits_q]; simp; rfl)
      ok f hx hl hn ht hs hnp hd hu hpart hrun own2
      (fun h => by simpa [dealCount, hq] using (hown h).2) form hform got
      (fun k hk hne hdk => hgot q (by simp) k hk hne hdk) 0#usize
      (by simp [dealCount, hq]; have := hcap.2; scalar_tac) hcap
      as ⟨s2, hs2a, hs2b⟩
    refine ⟨fun _ => ⟨hs1a, ?_, hs2a, ?_⟩, fun h => absurd hin' h⟩
    · rw [hs1b, pts_bits_p]; rfl
    · rw [hs2b, pts_bits_q]; rfl
  · rename_i hin
    have hin' : ¬ inSide H.l.task (dealSide H.l.task b) x.place.val := by
      rw [hv] at hin; simp only [decide_eq_true_eq] at hin; unfold inSide; omega
    step*
end Refine.MoulinMajorityFull
