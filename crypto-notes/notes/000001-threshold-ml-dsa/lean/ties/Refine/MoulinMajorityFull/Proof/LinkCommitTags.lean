import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
open Common _root_.Rust MoulinMajority
open moulin_majority_full.link moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def commitTag (H : Here G) (before : Bytes) (q : ℕ) : Bytes :=
  (X.prfOf (H.keys (placeParty H.l.task q H.l.party)) "echo"
    [text "locked", H.l.task.part (placeParty H.l.task q H.l.party), H.l.task.part H.l.party, before, []]).read 0 32

theorem link.Link.committed_tags_loop_spec {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hb : ¬ H.bare) (ld : Received) (before : Std.Array U8 64#usize) (testers : alloc.vec.Vec Usize)
    (own : alloc.vec.Vec U8) (hown : bytes own.val = H.l.task.part H.l.party) (T : ℕ → Slice U8)
    (hs : ∀ k < testers.val.length, testers.val[k]!.val < (allParties H.l.task).length ∧ testers.val[k]!.val ≠ x.place.val ∧
      (H.keys (placeParty H.l.task testers.val[k]!.val H.l.party)).length = 64)
    (hT : ∀ k : Usize, k.val < testers.val.length → ld.tag 0#usize k = ok (T k.val))
    (all : Bool) (k : Usize) (hk : k.val ≤ testers.val.length)
    (ha : all = (List.range k.val).all fun k => decide (commitTag H (bytes before.val) testers.val[k]!.val = bytes (T k).val)) :
    Link.committed_tags_loop x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals ld
      before testers own all k ⦃ r => r = (List.range testers.val.length).all fun k =>
        decide (commitTag H (bytes before.val) testers.val[k]!.val = bytes (T k).val) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have nd := allParties_nodup f.task
  have hc := hx.group
  unfold Link.committed_tags_loop
  refine loop.spec_decr_nat (fun y => testers.val.length - y.2.val)
    (fun y => y.2.val ≤ testers.val.length ∧ y.1 = (List.range y.2.val).all fun k =>
      decide (commitTag H (bytes before.val) testers.val[k]!.val = bytes (T k).val)) _ _ _ ?_ ⟨hk, ha⟩
  rintro ⟨a', k'⟩ ⟨a1, a2⟩
  unfold Link.committed_tags_loop.body
  dsimp only at *
  split
  · rename_i hlt
    have hk' : k'.val < testers.val.length := by scalar_tac
    obtain ⟨h1, h2, h3⟩ := hs k'.val hk'
    step as ⟨i5, hi5⟩
    have e5 : i5 = testers.val[k'.val]! := by rw [getElem!_pos testers.val k'.val hk']; simpa using hi5
    subst e5
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    rw [placeParty_eq _ h1] at h3
    have ne : (allParties H.l.task)[testers.val[k'.val]!.val] ≠ H.l.party := by
      rw [← hseat]; intro e; exact h2 ((List.Nodup.getElem_inj_iff nd).1 e)
    step with link.Link.key_spec hx hb testers.val[k'.val]! (partyOfPlace_get h1) ne h3 as ⟨key, hkey⟩
    step with name_bytes_spec wire.Name.Committed as ⟨v, hv⟩
    step with quorum_part_spec f.ok f.task f.points hc testers.val[k'.val]! h1 as ⟨a, ha⟩
    rw [hT k' hk']
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [k1_post, List.range_succ, List.all_append, ← a2]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    congr 1
    rw [b_post]
    refine decide_eq_decide.mpr ?_
    have e : bytes s7.val = commitTag H (bytes before.val) testers.val[k'.val]!.val := by
      have e7 : s7.val = a4.val := by rw [s7_post]; simp [Std.Array.to_slice]
      rw [e7, a4_post, s6_post]
      rw [commitTag, placeParty_eq _ h1]
      simp only [alloc.vec.Vec.deref, hkey, hv, ha, hown, nameOf, Std.Array.empty, Std.Array.to_slice, Slice.from_val]
      rfl
    rw [← bytes_inj, e]
  · simp only [spec_ok]
    have : k'.val = testers.val.length := by scalar_tac
    rw [← this]; exact a2

theorem link.Link.committed_tags_spec {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hb : ¬ H.bare) (ld : Received) (before : Std.Array U8 64#usize) (fl : wire.Field)
    (hfl : ld.field 0#usize = ok fl) (T : ℕ → Slice U8)
    (hT : ∀ k : Usize, k.val < (LinkMath.othersUpTo (placesOf H.l.task fl.from).1
      ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1) x.place.val).length → ld.tag 0#usize k = ok (T k.val))
    (hk : ∀ q ∈ LinkMath.othersUpTo (placesOf H.l.task fl.from).1 ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1)
      x.place.val, (H.keys (placeParty H.l.task q H.l.party)).length = 64) :
    x.committed_tags ld before ⦃ r => r = (List.range (LinkMath.othersUpTo (placesOf H.l.task fl.from).1
      ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1) x.place.val).length).all fun k =>
        decide (commitTag H (bytes before.val) (LinkMath.othersUpTo (placesOf H.l.task fl.from).1
          ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1) x.place.val)[k]! = bytes (T k).val) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hc := hx.group
  unfold Link.committed_tags
  simp only [hfl, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step with quorum_places_spec hc f.small fl.from as ⟨rg, hr1, hr2⟩
  have hle : rg.start.val ≤ rg.end.val := by
    rw [hr1, hr2]; exact placesOf_le _ _
  step with link.others_spec rg x.place hle as ⟨tv, htv⟩
  step with quorum_part_spec f.ok f.task f.points hc x.place hpl as ⟨own, hown⟩
  rw [hr1, hr2] at htv
  have hlen : tv.val.length = (LinkMath.othersUpTo (placesOf H.l.task fl.from).1
      ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1) x.place.val).length := by
    rw [← htv, List.length_map]
  have hget (k : ℕ) : tv.val[k]!.val = (LinkMath.othersUpTo (placesOf H.l.task fl.from).1
      ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1) x.place.val)[k]! := by
    rw [← htv]
    by_cases hk' : k < tv.val.length
    · rw [getElem!_pos _ k hk', getElem!_pos _ k (by simpa using hk')]; simp
    · rw [getElem!_neg _ k hk', getElem!_neg _ k (by simpa using hk')]; rfl
  have hspec := committed_tags_loop_spec f hx hb ld before tv own (by rw [hown, hseat]) T
    (fun k hk' => by
      have hm : tv.val[k]!.val ∈ LinkMath.othersUpTo (placesOf H.l.task fl.from).1
          ((placesOf H.l.task fl.from).2 - (placesOf H.l.task fl.from).1) x.place.val := by
        rw [hget k, getElem!_pos _ k (by rw [← hlen]; exact hk')]; exact List.getElem_mem _
      rw [LinkMath.mem_othersUpTo] at hm
      exact ⟨by have := placesOf_le_length H.l.task fl.from; omega, hm.2.2, hk _ (by rw [LinkMath.mem_othersUpTo]; exact hm)⟩)
    (fun k hk' => hT k (by rw [← hlen]; exact hk')) true 0#usize (by simp) (by simp)
  refine spec_mono hspec fun r hr => ?_
  rw [hr, hlen]
  congr 1
  funext k
  rw [hget k]

omit X in
theorem cut_congr {l₁ l₂ : MoulinMajority.Link G} (hf : l₁.fields = l₂.fields) (ht : l₁.task = l₂.task) (hs : l₁.party = l₂.party)
    (common private' : Bytes) : l₁.cut common private' = l₂.cut common private' := by
  unfold Link.cut
  rw [hf, ht, hs]

end Refine.MoulinMajorityFull
