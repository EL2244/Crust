import Refine.MoulinMajorityFull.Proof.LinkPadsLoop
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.QuorumCalls
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem run_key_block_spec (x : link.Link) {t : MoulinMajority.Task G} (hcr : QuorumIs x.quorum.val t) (hs : Small t) (other : Usize)
    (hd : x.place.val < dealersEnd t ∨ other.val < dealersEnd t ∨ t.slots ≠ 0)
    (hlen : 64 * other.val + 64 ≤ x.run_keys.val.length) :
    x.run_key other ⦃ r => r.val = (x.run_keys.val.drop (64 * other.val)).take 64 ⦄ := by
  obtain ⟨b, e0, hb⟩ := spec_imp_exists (quorum_is_dealer_spec hcr hs x.place)
  obtain ⟨b1, e1, hb1⟩ := spec_imp_exists (quorum_is_dealer_spec hcr hs other)
  have kp := kindOf_packed (t := t)
  rw [← hcr.kind] at kp
  have pre : ∃ d : Bool, (if b = true then ok true else x.quorum.val.is_dealer other) = ok d ∧ (t.slots = 0 → d = true) := by
    split
    · exact ⟨_, rfl, fun _ => rfl⟩
    · refine ⟨_, e1, fun z => ?_⟩
      rcases hd with h | h | h <;> simp_all
  obtain ⟨d, e2, e3⟩ := pre
  unfold link.Link.run_key
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDeref.deref, link.RUN_KEY, e0, e2,
    bind_tc_ok]
  cases e : x.quorum.val.kind <;> simp only [bind_tc_ok] <;> (try obtain rfl := e3 (not_not.1 fun z => task.Kind.noConfusion (e.symm.trans (kp.2 z)))) <;>
    simp only [massert, Bool.or_true, Bool.true_or, if_true, bind_tc_ok] <;> step*
  all_goals first
    | (rw [r_post, s_post, i_post]; simp [List.slice])
    | scalar_tac

def otherOf (x : link.Link) (i j : Usize) : Usize := if i = x.place then j else i

theorem stream_of_block_spec (gok : G.Ok) (x : link.Link) {t : MoulinMajority.Task G} (hcr : QuorumIs x.quorum.val t) (hs : Small t)
    (ht : t.Ok) (hnp : NewPoints t) (label : Str) (w : String) (hsp : Spells label w) (i j : Usize) (more : Slice U8)
    (hi : i.val < (allParties t).length) (hj : j.val < (allParties t).length)
    (hd : x.place.val < dealersEnd t ∨ (otherOf x i j).val < dealersEnd t ∨ t.slots ≠ 0)
    (hlen : 64 * (otherOf x i j).val + 64 ≤ x.run_keys.val.length) :
    x.stream_of label i j more ⦃ st => Opens st (X.gOf w (bytes ((x.run_keys.val.drop (64 * (otherOf x i j).val)).take 64) ::
      MoulinMajority.le 2 (t.number (allParties t)[i.val]) :: MoulinMajority.le 2 (t.number (allParties t)[j.val]) :: [bytes more.val])) ⦄ := by
  unfold link.Link.stream_of
  have eo : (if i = x.place then Result.ok j else Result.ok i : Result Usize) = Result.ok (otherOf x i j) := by
    unfold otherOf; split <;> rfl
  rw [eo, bind_tc_ok]
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_wide_spec gok ht hnp hcr i hi as ⟨a1, h1⟩
  step with quorum_wide_spec gok ht hnp hcr j hj as ⟨a2, h2⟩
  step with run_key_block_spec x hcr hs (otherOf x i j) hd hlen as ⟨k, hk⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (g_under_spec k hsp _) fun r hr => ?_
  rw [hk] at hr
  simpa [parts, Array.to_slice, Array.make, h1, h2] using hr

def placeParty (t : MoulinMajority.Task G) (p : ℕ) (d : Party G) : Party G := (allParties t).getD p d

theorem pad_stream_run_spec (gok : G.Ok) (x : link.Link) {t : MoulinMajority.Task G} (hcr : QuorumIs x.quorum.val t) (hs : Small t)
    (ht : t.Ok) (hnp : NewPoints t) (label : Str) (w : String) (hsp : Spells label w) (a : Std.Array U8 2#usize)
    (q : Usize) (d : Party G) (hq : q.val < (allParties t).length) (hp : x.place.val < (allParties t).length)
    (hqp : q.val ≠ x.place.val) (hd : x.place.val < dealersEnd t ∨ q.val < dealersEnd t ∨ t.slots ≠ 0)
    (hlen : 64 * q.val + 64 ≤ x.run_keys.val.length) :
    x.pad_stream label (.Run a) q ⦃ st => Opens st (X.gOf w (bytes ((x.run_keys.val.drop (64 * q.val)).take 64) ::
      MoulinMajority.le 2 (t.number (placeParty t (min x.place.val q.val) d)) :: MoulinMajority.le 2 (t.number (placeParty t (max x.place.val q.val) d)) ::
      [bytes a.val])) ⦄ := by
  unfold link.Link.pad_stream
  step with link.lower_first_spec x.place q as ⟨lf, hlf⟩
  have l2 : lf.val.length = 2 := by have := congrArg List.length hlf; simpa using this
  step as ⟨low, hlow⟩
  step as ⟨high, hhigh⟩
  have vl : low.val = min x.place.val q.val := by
    have := congrArg (·[0]?) hlf; simp only [List.getElem?_map] at this
    rw [hlow]; simpa [List.getElem?_eq_getElem (by omega : 0 < lf.val.length)] using this
  have vh : high.val = max x.place.val q.val := by
    have := congrArg (·[1]?) hlf; simp only [List.getElem?_map] at this
    rw [hhigh]; simpa [List.getElem?_eq_getElem (by omega : 1 < lf.val.length)] using this
  have eo : otherOf x low high = q := by
    unfold otherOf
    split
    · rename_i e
      have : x.place.val < q.val := by
        have h : low.val = x.place.val := by rw [e]
        omega
      exact UScalar.eq_of_val_eq (by rw [vh]; omega)
    · rename_i e
      have : q.val < x.place.val := by
        by_contra h
        exact e (UScalar.eq_of_val_eq (by rw [vl]; omega))
      exact UScalar.eq_of_val_eq (by rw [vl]; omega)
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (stream_of_block_spec gok x hcr hs ht hnp label w hsp low high _ (by rw [vl]; omega) (by rw [vh]; omega)
    (by rw [eo]; exact hd) (by rw [eo]; exact hlen)) fun st hst => ?_
  rw [eo] at hst
  have e1 : (allParties t)[low.val]'(by rw [vl]; omega) = placeParty t (min x.place.val q.val) d := by
    simp only [placeParty, vl]; rw [List.getD_eq_getElem]
  have e2 : (allParties t)[high.val]'(by rw [vh]; omega) = placeParty t (max x.place.val q.val) d := by
    simp only [placeParty, vh]; rw [List.getD_eq_getElem]
  rw [e1, e2] at hst
  simpa [Array.to_slice] using hst

omit X in
theorem key_block_spec (x : link.Link) (other : Usize) (hlen : 64 * other.val + 64 ≤ x.keys.val.val.length) :
    x.key other ⦃ r => r.val = (x.keys.val.val.drop (64 * other.val)).take 64 ⦄ := by
  unfold link.Link.key
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    link.PAIR_KEY]
  step*
  all_goals first
    | (rw [r_post, s1_post, i_post]; simp [List.slice])
    | scalar_tac

theorem pad_stream_pair_spec (gok : G.Ok) (x : link.Link) {t : MoulinMajority.Task G} (hcr : QuorumIs x.quorum.val t)
    (ht : t.Ok) (hnp : NewPoints t) (label : Str) (a : Std.Array U8 8#usize)
    (q : Usize) (d : Party G) (hq : q.val < (allParties t).length) (hp : x.place.val < (allParties t).length)
    (hlen : 64 * q.val + 64 ≤ x.keys.val.val.length) :
    x.pad_stream label (.Pair a) q ⦃ st => Opens st (X.prfOf (bytes ((x.keys.val.val.drop (64 * q.val)).take 64)) "pad"
      [bytes x.rid.val, t.part (placeParty t (min x.place.val q.val) d), t.part (placeParty t (max x.place.val q.val) d),
        bytes a.val]) ⦄ := by
  unfold link.Link.pad_stream
  step with link.lower_first_spec x.place q as ⟨lf, hlf⟩
  have l2 : lf.val.length = 2 := by have := congrArg List.length hlf; simpa using this
  step as ⟨low, hlow⟩
  step as ⟨high, hhigh⟩
  have vl : low.val = min x.place.val q.val := by
    have := congrArg (·[0]?) hlf; simp only [List.getElem?_map] at this
    rw [hlow]; simpa [List.getElem?_eq_getElem (by omega : 0 < lf.val.length)] using this
  have vh : high.val = max x.place.val q.val := by
    have := congrArg (·[1]?) hlf; simp only [List.getElem?_map] at this
    rw [hhigh]; simpa [List.getElem?_eq_getElem (by omega : 1 < lf.val.length)] using this
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_part_spec gok ht hnp hcr low (by rw [vl]; omega) as ⟨p1, h1⟩
  step with quorum_part_spec gok ht hnp hcr high (by rw [vh]; omega) as ⟨p2, h2⟩
  step with key_block_spec x q hlen as ⟨k, hk⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (prf_spec k (spells_toStr "pad" (by decide +kernel)) _) fun r hr => ?_
  rw [hk] at hr
  have e1 : (allParties t)[low.val]'(by rw [vl]; omega) = placeParty t (min x.place.val q.val) d := by
    simp only [placeParty, vl]; rw [List.getD_eq_getElem]
  have e2 : (allParties t)[high.val]'(by rw [vh]; omega) = placeParty t (max x.place.val q.val) d := by
    simp only [placeParty, vh]; rw [List.getD_eq_getElem]
  rw [e1] at h1; rw [e2] at h2
  simpa [parts, Array.to_slice, Array.make, pads_vec_deref_val, h1, h2] using hr
end Refine.MoulinMajorityFull
