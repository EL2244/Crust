import Refine.MoulinMajorityFull.Proof.LinkKeysBase
import Refine.MoulinMajorityFull.Proof.LinkPads
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

variable {x : link.Link} {H : Here G} {s : Stage}

omit X in
@[step] theorem link.Link.key_spec (hx : LinkIs x H s) (hb : ¬ H.bare) (p : Usize) {j : Party G}
    (hp : partyOfPlace H.l.task p.val = some j) (hj : j ≠ H.l.party) (hk : (H.keys j).length = 64) :
    x.key p ⦃ r => bytes r.val = H.keys j ⦄ := by
  have e := hx.keys hb p.val j hp hj (by rw [← List.length_pos_iff]; omega)
  have hl : 64 * p.val + 64 ≤ (bytes x.keys.val.val).length := by
    have := congrArg List.length e
    simp only [blockAt, List.length_take, List.length_drop] at this
    omega
  simp only [bytes, List.length_map] at hl
  have hpk : link.PAIR_KEY.val = 64 := by simp [link.PAIR_KEY]
  have hmax : x.keys.val.val.length ≤ Usize.max := x.keys.val.property
  unfold link.Link.key
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*
  all_goals try scalar_tac
  rw [← e, r_post, s1_post, i_post, hpk]
  simp [blockAt, bytes, List.slice, List.map_take, List.map_drop]

omit X in
@[step] theorem link.Link.run_key_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (p : Usize) {j : Party G} (hp : partyOfPlace H.l.task p.val = some j) (hj : j ∈ H.l.task.partners H.l.party)
    (hr : (H.runs j).length = 64) :
    x.run_key p ⦃ r => bytes r.val = H.runs j ⦄ := by
  have e := hx.runs hl hn p.val j hp hj
  have hlen : 64 * p.val + 64 ≤ (bytes x.run_keys.val).length := by
    have := congrArg List.length e
    simp only [blockAt, List.length_take, List.length_drop] at this
    omega
  simp only [bytes, List.length_map] at hlen
  refine spec_mono (run_key_block_spec x hx.group f.small p (dealer_of_partner f.task hp hx.place hj) hlen) fun r hr => ?_
  rw [← e, hr]
  simp [blockAt, bytes, List.map_take, List.map_drop]

@[step] theorem link.Link.stream_of_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    {label : Str} {w : String} (hw : Spells label w) (i j : Usize) (more : Slice U8)
    (hi : i.val < (allParties H.l.task).length) (hj : j.val < (allParties H.l.task).length)
    (hme : i.val = x.place.val ∨ j.val = x.place.val)
    (hpart : placeParty H.l.task (if i.val = x.place.val then j.val else i.val) H.l.party ∈ H.l.task.partners H.l.party)
    (hr : (H.runs (placeParty H.l.task (if i.val = x.place.val then j.val else i.val) H.l.party)).length = 64) :
    x.stream_of label i j more ⦃ r => Opens r (runStream H.l.task H.runs H.l.party w (placeParty H.l.task i.val H.l.party)
      (placeParty H.l.task j.val H.l.party) [bytes more.val]) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have nd := allParties_nodup f.task
  have hc := hx.group
  unfold link.Link.stream_of
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.lift, Array.to_slice]
  by_cases h1 : i = x.place
  · have h1' : i.val = x.place.val := by rw [h1]
    simp only [h1, if_true, bind_tc_ok]
    rw [if_pos h1'] at hpart hr
    step with quorum_wide_spec f.ok f.task f.points hc x.place hpl as ⟨a, ha⟩
    step with quorum_wide_spec f.ok f.task f.points hc j hj as ⟨b, hb⟩
    step with link.Link.run_key_spec f hx hl hn j (partyOfPlace_get hj) (by rwa [placeParty_eq _ hj] at hpart) (by rwa [placeParty_eq _ hj] at hr) as ⟨k, hk⟩
    step with g_under_spec k hw _ as ⟨r, hr'⟩
    simp only [runStream, placeParty_eq _ hpl, placeParty_eq _ hj, hseat, if_true]
    simpa [parts, ha, hb, hk, hseat] using hr'
  · have h1' : i.val ≠ x.place.val := by intro e; apply h1; scalar_tac
    have h2 : j.val = x.place.val := hme.resolve_left h1'
    simp only [h1, if_false, bind_tc_ok]
    rw [if_neg h1'] at hpart hr
    step with quorum_wide_spec f.ok f.task f.points hc i hi as ⟨a, ha⟩
    step with quorum_wide_spec f.ok f.task f.points hc j hj as ⟨b, hb⟩
    step with link.Link.run_key_spec f hx hl hn i (partyOfPlace_get hi) (by rwa [placeParty_eq _ hi] at hpart) (by rwa [placeParty_eq _ hi] at hr) as ⟨k, hk⟩
    step with g_under_spec k hw _ as ⟨r, hr'⟩
    have ne : (allParties H.l.task)[i.val] ≠ H.l.party := by
      rw [← hseat]; intro e; exact h1' ((List.Nodup.getElem_inj_iff nd).1 e)
    simp only [runStream, placeParty_eq _ hi, placeParty_eq _ hj, if_neg ne]
    simpa [parts, ha, hb, hk] using hr'

@[step] theorem link.Link.stream_of_two_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    {label : Str} {w : String} (hw : Spells label w) (i j : Usize) (more last : Slice U8)
    (hi : i.val < (allParties H.l.task).length) (hj : j.val < (allParties H.l.task).length)
    (hme : i.val = x.place.val ∨ j.val = x.place.val)
    (hpart : placeParty H.l.task (if i.val = x.place.val then j.val else i.val) H.l.party ∈ H.l.task.partners H.l.party)
    (hr : (H.runs (placeParty H.l.task (if i.val = x.place.val then j.val else i.val) H.l.party)).length = 64) :
    x.stream_of_two label i j more last ⦃ r => Opens r (runStream H.l.task H.runs H.l.party w (placeParty H.l.task i.val H.l.party)
      (placeParty H.l.task j.val H.l.party) [bytes more.val, bytes last.val]) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have nd := allParties_nodup f.task
  have hc := hx.group
  unfold link.Link.stream_of_two
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.lift, Array.to_slice]
  by_cases h1 : i = x.place
  · have h1' : i.val = x.place.val := by rw [h1]
    simp only [h1, if_true, bind_tc_ok]
    rw [if_pos h1'] at hpart hr
    step with quorum_wide_spec f.ok f.task f.points hc x.place hpl as ⟨a, ha⟩
    step with quorum_wide_spec f.ok f.task f.points hc j hj as ⟨b, hb⟩
    step with link.Link.run_key_spec f hx hl hn j (partyOfPlace_get hj) (by rwa [placeParty_eq _ hj] at hpart) (by rwa [placeParty_eq _ hj] at hr) as ⟨k, hk⟩
    step with g_under_spec k hw _ as ⟨r, hr'⟩
    simp only [runStream, placeParty_eq _ hpl, placeParty_eq _ hj, hseat, if_true]
    simpa [parts, ha, hb, hk, hseat] using hr'
  · have h1' : i.val ≠ x.place.val := by intro e; apply h1; scalar_tac
    have h2 : j.val = x.place.val := hme.resolve_left h1'
    simp only [h1, if_false, bind_tc_ok]
    rw [if_neg h1'] at hpart hr
    step with quorum_wide_spec f.ok f.task f.points hc i hi as ⟨a, ha⟩
    step with quorum_wide_spec f.ok f.task f.points hc j hj as ⟨b, hb⟩
    step with link.Link.run_key_spec f hx hl hn i (partyOfPlace_get hi) (by rwa [placeParty_eq _ hi] at hpart) (by rwa [placeParty_eq _ hi] at hr) as ⟨k, hk⟩
    step with g_under_spec k hw _ as ⟨r, hr'⟩
    have ne : (allParties H.l.task)[i.val] ≠ H.l.party := by
      rw [← hseat]; intro e; exact h1' ((List.Nodup.getElem_inj_iff nd).1 e)
    simp only [runStream, placeParty_eq _ hi, placeParty_eq _ hj, if_neg ne]
    simpa [parts, ha, hb, hk] using hr'

@[step] theorem link.Link.tag_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hb : ¬ H.bare) (hn : H.l.n ≠ 0)
    (nm : wire.Name) (more : Slice U8) (hm : bytes more.val = H.l.picks) (hml : H.l.picks.length ≤ 8192) (i j : Usize) (xs : Slice U8)
    (hi : i.val < (allParties H.l.task).length) (hj : j.val < (allParties H.l.task).length) (hij : i.val ≠ j.val)
    (hk : (H.keys (placeParty H.l.task (if i.val = x.place.val then j.val else i.val) H.l.party)).length = 64) :
    x.tag nm more i j xs ⦃ r => bytes r.val =
      (X.prfOf (H.keys (placeParty H.l.task (if i.val = x.place.val then j.val else i.val) H.l.party)) "echo"
        (H.l.tagged (nameOf nm) (placeParty H.l.task i.val H.l.party) (placeParty H.l.task j.val H.l.party) (bytes xs.val))).read 0 32 ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have nd := allParties_nodup f.task
  have hc := hx.group
  have hd := hx.digest hn
  have hml' : more.val.length ≤ 8192 := by rw [← hm] at hml; simpa [bytes] using hml
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (name_bytes_spec nm)
  have hvl : v.val.length ≤ 8 := by
    have : (text (nameOf nm)).length ≤ 8 := by cases nm <;> decide
    rw [← hv] at this; simpa [bytes] using this
  obtain ⟨v1, ev1, hv1⟩ := spec_imp_exists (Code.extend_spec v more (by scalar_tac))
  unfold link.Link.tag
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  by_cases h1 : i = x.place
  · have h1' : i.val = x.place.val := by rw [h1]
    have hj' : j.val ≠ x.place.val := fun e => hij (h1'.trans e.symm)
    simp only [h1, if_true, ev, ev1, bind_tc_ok]
    rw [if_pos h1'] at hk
    rw [placeParty_eq _ hj] at hk
    have ne : (allParties H.l.task)[j.val] ≠ H.l.party := by
      rw [← hseat]; intro e; exact hj' ((List.Nodup.getElem_inj_iff nd).1 e)
    step with link.Link.key_spec hx hb j (partyOfPlace_get hj) ne hk as ⟨k, hk'⟩
    step with quorum_part_spec f.ok f.task f.points hc x.place hpl as ⟨a, ha⟩
    step with quorum_part_spec f.ok f.task f.points hc j hj as ⟨b, hb'⟩
    step with link.tag_of_spec as ⟨r, hr⟩
    rw [hr]
    simp only [placeParty_eq _ hj, placeParty_eq _ hpl, Link.tagged, hseat]
    simp [alloc.vec.Vec.deref, hk', hv, hv1, hm, ha, hb', hd, hseat]
  · have h1' : i.val ≠ x.place.val := by intro e; apply h1; scalar_tac
    simp only [h1, if_false, ev, ev1, bind_tc_ok]
    rw [if_neg h1'] at hk
    rw [placeParty_eq _ hi] at hk
    have ne : (allParties H.l.task)[i.val] ≠ H.l.party := by
      rw [← hseat]; intro e; exact h1' ((List.Nodup.getElem_inj_iff nd).1 e)
    step with link.Link.key_spec hx hb i (partyOfPlace_get hi) ne hk as ⟨k, hk'⟩
    step with quorum_part_spec f.ok f.task f.points hc i hi as ⟨a, ha⟩
    step with quorum_part_spec f.ok f.task f.points hc j hj as ⟨b, hb'⟩
    step with link.tag_of_spec as ⟨r, hr⟩
    rw [hr]
    simp only [if_neg h1', placeParty_eq _ hi, placeParty_eq _ hj, Link.tagged]
    simp [alloc.vec.Vec.deref, hk', hv, hv1, hm, ha, hb', hd]

omit X in
@[step] theorem link.Link.drop_run_keys_spec :
    x.drop_run_keys ⦃ x' => x' = { x with run_keys := alloc.vec.Vec.new U8 } ⦄ := by
  unfold link.Link.drop_run_keys
  simp [secret_default_vec]

omit X in
@[step] theorem link.Link.new_spec (l : link.line.Line) (c : alloc.sync.Arc quorum.Quorum) (p : Usize)
    (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) :
    link.Link.new l c p keys ⦃ x' => x'.line = l ∧ x'.quorum = c ∧ x'.place = p ∧ x'.keys = keys ∧
      x'.rid.val = List.replicate 64 0#u8 ∧ x'.digest.val = List.replicate 64 0#u8 ∧ x'.round.val = 1 ∧
      x'.run_keys.val = [] ∧ x'.seeds.val = [] ∧ x'.mode = link.CLOSED ∧ x'.passed.val = 0 ⦄ := by
  rw [new_eq]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit X in
@[step] theorem link.Link.base_spec :
    x.base ⦃ b => b.quorum = x.quorum ∧ b.place = x.place ∧ b.keys = x.keys ∧ b.rid = x.rid ∧ b.digest = x.digest ⦄ := by
  unfold link.Link.base
  simp [alloc.sync.Arc.Insts.CoreCloneClone.clone]

@[step] theorem link.Base.online_spec (b : link.Base) (tries message : Slice U8) :
    b.signing tries message ⦃ w => w.quorum = b.quorum ∧ w.place = b.place ∧ w.keys = b.keys ∧ w.rid = b.rid ∧
      w.digest = arr 64#usize (X.hashOf "sign" [bytes b.digest.val, bytes tries.val, bytes message.val]) ⦄ := by
  have hw := spells_toStr "sign" (by decide +kernel)
  unfold link.Base.signing
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok, Std.lift, Array.to_slice]
  step*
  all_goals simp_all [parts]
omit X in
@[step] theorem link.Base.link_spec (b : link.Base) (l : link.line.Line) :
    b.link l ⦃ x' => x'.line = l ∧ x'.quorum = b.quorum ∧ x'.place = b.place ∧ x'.keys = b.keys ∧ x'.rid = b.rid ∧
      x'.digest = b.digest ∧ x'.round.val = 1 ∧ x'.run_keys.val = [] ∧ x'.seeds.val = [] ∧ x'.mode = link.CLOSED ∧
      x'.passed.val = 0 ⦄ := by
  unfold link.Base.link
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, new_eq, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Refine.MoulinMajorityFull
