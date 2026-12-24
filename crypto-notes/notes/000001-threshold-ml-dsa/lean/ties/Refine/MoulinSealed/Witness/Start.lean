import Refine.MoulinSealed.Proof.Start
import Refine.MoulinSealed.Witness.Round
import Refine.MoulinMajority.Witness.Party
import Refine.MoulinMajority.Proof.Task.Read
import Refine.MoulinMajority.Proof.Task.Spec
import Refine.MoulinMajority.Proof.Rounding.Dither
import Refine.MoulinMajority.Proof.Task.Greet
/-! # A sealed batch starts, and a party of key generation greets -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority

/-- One of five parties starts a sealed batch for a small program, on a share of a committee whose scheme has the lengths of ML-KEM-1024, so the premises of Seats hold together. -/
def Starts : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) (I : prepare.Program Unit)
    (share : committee.Share) (task : committee.Task) (x : sealed.Source) (s : Sealed.Source) (L : List (Party G)) (key : Slice U8) (t : Task G),
  Sized R.X.K ∧ t.Ok ∧ L.length = 5 ∧ Indexed task.group share.public.committee share.public.committee ∧ Batched R task.group L L ∧ Owns i keys share L ∧
      SourceIs x hedge s ∧
  share.public.committee.key share.index = .ok key ∧ bytes key.val = R.key i ∧ R.purpose = [kindByte task.group.kind, 0] ∧ L.toFinset = t.parties ∧
  ∃ z m, sealed.party.Prepare.start_on (X := R.X.ext) I share task x = .ok (.Ok (z, m))
theorem suits_sealed [X : moulin_majority.Ext] {c : committee.Task} {parts : alloc.vec.Vec Octets} {e} (h : parts.val = c.parts.val ++ [e]) (hl : 6 ≤
    c.parts.val.length) (on) :
    committee.Task.suits { c with sealed := true, parts := parts } on = c.suits on := by
  have at' (n : Usize) (hn : n.val < 6) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Octets) parts n =
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Octets) c.parts n := by
    obtain ⟨a, u, ha⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec parts n (by simp [h]; omega))
    obtain ⟨b, v, hb⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec c.parts n (by simp; omega))
    rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_slice_index, u, v, ha, hb]
    simp [h, List.getElem_append_left (show n.val < c.parts.val.length by omega)]
  unfold committee.Task.suits
  simp only [at' 3#usize (by simp), at' 5#usize (by simp), show parts.len > 5#usize by have := congrArg List.length h; simp at this; scalar_tac,
    show c.parts.len > 5#usize by scalar_tac]
theorem new_returns {G : Setup} {R : Reading G} {L : List (Party G)} {t : committee.Task} {ch : channel.Channel} (h : Grouped R t.group L []) {i} (me :
    L[ch.me.val]? = some i) (on : t.sealed = true) (k) {nonce : Slice U8} (hn : nonce.val.length = 64) {d} (hd : rounding.Dithers.new t ch.session =
        ok d) :
    ∃ q, prepare.Prepare.new (X := R.X.ext) sevens t ch k nonce (alloc.vec.Vec.new U8) = ok q := by
  have lt := (List.getElem?_eq_some_iff.1 me).1
  obtain ⟨a, ea, -⟩ := spec_imp_exists (h.number_spec (p := ch.me) (by simpa using me))
  obtain ⟨c, ec, -⟩ := spec_imp_exists (show prepare.seed_commitments (X := R.X.ext) (alloc.vec.Vec.new U8).deref nonce a ⦃ _ => True ⦄ by
    unfold prepare.seed_commitments prepare.seed_commitments_loop
    have kv := key_val
    simp only [empty_eq, bind_tc_ok]
    step as ⟨n, en⟩
    refine never _ (by simp [en, alloc.vec.Vec.deref]) _ _ fun it it' u => ?_
    simp only [prepare.seed_commitments_loop.body, u, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, trivial⟩)
  obtain ⟨f, ef, r, o, w, hw, en⟩ := spec_imp_exists (nonces_field h)
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (to_vec' core.clone.CloneU8 (fun _ => rfl) nonce)
  obtain ⟨⟨fields, entries⟩, es, s1, s2⟩ := spec_imp_exists (single_spec f v)
  have lf : ch.me.val < f.entry.val.length := by have := congrArg List.length en; simp at this; omega
  obtain ⟨⟨y, c'⟩, u, -⟩ := spec_imp_exists (send_one (X := R.X.ext) ch s1 s2 (.inl r) (by rw [o]; simpa) (List.getElem?_eq_getElem lf) (v := w)
    (by have := List.getElem_of_eq en (i := ch.me.val) (by simpa); rwa [List.getElem_map, List.getElem_replicate] at this) (by rwa [hv, hn])
        (by rw [hv, hn]; decide))
  unfold prepare.Prepare.new
  simp only [secret_deref, secret_new, bind_tc_ok, ea, ec, ef, ev, es, uncurry_apply_pair, sevens, hd, rounding.Audit.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, empty_eq, on, if_true]
  erw [u]
  exact ⟨_, bind_tc_ok ..⟩
open Refine.Moulin.Witness in
theorem starts : Starts := by
  intro bits
  have hw : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  obtain ⟨c, hc⟩ := committee 0 5 0 (by rw [on_zero]; rfl) (by omega) (by omega)
  obtain ⟨share, hs⟩ := Witness.share c hc
  have card : (parties.members 0).card = 5 := by rw [on_zero]; rfl
  let t : Task parties := .batch (parties.members 0) key ⟨4, 0, 0⟩
  have fine : t.Ok := ⟨subset_rfl, hc.2.2.1, card.ge.trans' (by decide), by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  let L : List (Party parties) := [0, 1, 2, 3, 4]
  have eL : t.partyList = L := by
    show (parties.members 0).sort _ = L
    rw [on_zero, show ({0, 1, 2, 3, 4} : Finset (Fin 8)) = L.toFinset by decide]; exact sort_rising (by decide)
  let set : Slice U8 := (vecOf [1#u8, 2#u8, 3#u8, 4#u8, 5#u8]).deref
  obtain ⟨_, -, h, -⟩ := spec_imp_exists (batch_spec Witness.tables bits laid hs.shared set 4#usize 0#usize 0#usize (by simp))
  obtain ⟨task, -, T⟩ := h (parties.members 0) fine (by rw [show set.val = _ from (Slice.from_val ..).trans (vecOf_val ..)]; exact eL ▸ rfl)
  have g : GroupIs task.group t := T.group
  have none : t.receiverList = [] := Finset.sort_empty _
  have old : nats task.group.old.val = L.map parties.point := eL ▸ g.old
  have join : nats task.group.joining.val = [] := by rw [g.joining, none]; rfl
  have ec : share.public.committee.bytes.val.length = 3 + 1568 * 5 + 96 := by rw [← bytes_length, hs.shared.2.1.1]; exact (committee_formed 0 (by omega)).2.1
  obtain ⟨k, ek, -⟩ := spec_imp_exists (key_raw share.public.committee hs.shared.2.1.2.2.2.1.1 share.index (hs.index ▸ le_rfl) (by rw [ec, hs.index]; decide))
  let R : Reading parties := ⟨Witness.tables, [2, 0], fun _ => bytes k.val, parties.point, fun _ => [], fun _ _ => [], L, fun x => x.law.support_nonempty.some⟩
  have lists : Lists R task.group L [] := ⟨by decide, by decide, old, ⟨g.new, join⟩, fun _ _ => rfl, nofun⟩
  have gr : Grouped R task.group L [] := ⟨lists.rising, lists.few, lists.old, lists.new, lists.number⟩
  have own : Owns 0 (0 : Party parties → Dig) share L := ⟨by decide, hs.index, by decide, by
    rw [show bytes (show Octets from share.pair_keys).val = _ from hs.keys, show (parties.members key.committee).card = 5 from card]; decide +kernel⟩
  have keysIn : KeysIn share.public.committee 5 := ⟨hs.shared.2.1.2.2.2.1.1, by omega, by
    rw [hs.shared.2.1.1]; exact ((committee_formed 0 (by omega)).head (by omega) (by omega)).2.1⟩
  have kind : task.group.kind = .Plain := g.kind
  have places : nats task.group.holders.val = [0, 1, 2, 3, 4] := by
    rw [g.holders, show t.signers.sort _ = L from eL, placesOf]
    rw [show placeOf t = (L.idxOf ·) from funext fun j => by rw [placeOf, partyList, eL, none, List.append_nil]]; decide
  have C := layer_claim (R := R) (i := 0) (keys := 0) (hedge := digest (arr _ 0)) bits
  obtain ⟨x, -, src⟩ := spec_imp_exists (C.source (arr _ 0) (arr _ 0) 0#u64)
  obtain ⟨drawn, -, hd⟩ := spec_imp_exists (C.draw x _ task.group.kind false k src rfl (by rw [kind]; rfl))
  have lp : 6 ≤ task.parts.val.length ∧ task.parts.val.length ≤ 8 := by have := congrArg List.length T.bytes; have := T.count; simp [owned] at *; omega
  obtain ⟨t', et, e1, e2⟩ := spec_imp_exists (C.marks task (by omega))
  obtain ⟨e, ep⟩ : ∃ e, t'.parts.val = task.parts.val ++ [e] := by
    obtain ⟨a, b, u, v, w⟩ := List.map_eq_append_iff.1 e2
    obtain ⟨e, rfl, -⟩ := List.map_eq_singleton_iff.1 w
    exact ⟨e, by rw [u, List.map_injective_iff.2 (fun _ _ => vec_ext) v]⟩
  have tg : t'.group = task.group := by rw [e1]
  obtain ⟨me, em, hm⟩ := spec_imp_exists (own_place gr own)
  obtain ⟨n, en, hn⟩ := spec_imp_exists gr.size_spec
  obtain ⟨_, es, rfl⟩ := spec_imp_exists (suits_spec Witness.tables laid hs.shared T)
  obtain ⟨held, eh, -⟩ := spec_imp_exists (keys_by_place gr own)
  obtain ⟨ch, ech, m1⟩ : ∃ ch, channel.Channel.new t'.group me held = ok ch ∧ ch.me = me := ⟨_, by
    simp only [channel.Channel.new, secret_new, bind_tc_ok]; rfl, rfl⟩
  have ld : (show Octets from drawn).val.length = 128 := by simpa using congrArg List.length hd
  obtain ⟨d, ed, -⟩ := spec_imp_exists (Audit.new_spec g.sound t' (e1 ▸ T.row) (tg ▸ g.f) ch.session)
  obtain ⟨⟨p, m⟩, ep'⟩ := new_returns (R := R) (t := t') (ch := ch) (tg ▸ gr) (m1 ▸ hm) (by rw [e1]) share.public.key
    (nonce := .from ((show Octets from drawn).val.take 64) (by simp [hw])) (by simp [ld]) ed
  obtain ⟨_, eq, a, b, rfl, -⟩ := spec_imp_exists (((start_claim bits C).inner sevens share t' drawn me n true (tg ▸ em) (tg ▸ en)
      (by rw [e1, suits_sealed (X := R.X.ext) ep lp.1]; exact es)).2
    held ch _ p m (show me.val < n.val from hn ▸ (List.getElem?_eq_some_iff.1 hm).1) rfl (tg ▸ eh) ech (Slice.from_val ..) (ld.ge.trans' (by decide)) ep'
    (by simpa [HoldsP] using (congrArg List.length hs.modP).ge) (by simpa [HoldsQ] using (congrArg List.length hs.modQ).ge))
  obtain ⟨_, ez, z, rfl, -⟩ := spec_imp_exists ((batch_claim C sevens).start share task x _ k t' drawn _ src ek rfl (by rw [kind]; rfl) et hd eq)
  refine ⟨parties, R, 0, 0, _, sevens, share, task, x, _, L, k, t, sized, fine, rfl, ⟨5, 5, keysIn, keysIn, ?_, ?_, by rw [old]; decide, by rw [join]; nofun⟩,
    ⟨lists, by rw [kind]; nofun, ?_, by decide, fun _ => rfl⟩, own, src, ek, rfl, by rw [kind]; rfl, by rw [show t.parties = _ from on_zero]; decide, z, m, ez⟩
  · rw [gr.lengths.2.1, gr.new.1]
  · rw [placeCount, gr.lengths.1, gr.new.1]; decide
  · rw [show task.group.holders.val.map (fun x => L[x.val]?) = (nats task.group.holders.val).map (L[·]?) by simp [nats], places]; rfl
/-- On the task of key generation for the same committee, the premises of the claim greet hold, and the call gives a channel. -/
def Greets : Prop := System.Platform.numBits = 64 → ∃ (X : Tables) (c : committee.Committee) (t : committee.Task) (kem : Std.Array U8 64#usize) (draw : Slice
    U8) (w : Octets),
  letI := X.ext; Sized X.K ∧ committee.Task.keygen c = ok t ∧ placeCount t.group = 5 ∧ Indexed t.group c c ∧ t.write = ok w ∧ 64 ≤ draw.val.length ∧
  (∀ a b, ∃ q, pairs.Greeting.fields t.group a b = ok q) ∧ ∃ z, pairs.Greeting.sealed t c c false kem (alloc.vec.Vec.new U8) draw = ok (.Ok z)
open Refine.Moulin.Witness in
theorem greets_met : Greets := by
  intro bits
  obtain ⟨c, hc⟩ := committee 0 5 0 (by rw [on_zero]; rfl) (by omega) (by omega)
  obtain ⟨t, et, T⟩ := spec_imp_exists (keygen_spec Witness.tables bits laid hc)
  obtain ⟨w, ew, -⟩ := spec_imp_exists (task_write T)
  have g := T.group
  have eL : (Task.keygen 0 : Task parties).partyList = [0, 1, 2, 3, 4] := by
    show (parties.members 0).sort _ = _
    rw [on_zero, show ({0, 1, 2, 3, 4} : Finset (Fin 8)) = ([0, 1, 2, 3, 4] : List (Party parties)).toFinset by decide]; exact sort_rising (by decide)
  have old : nats t.group.old.val = [1, 2, 3, 4, 5] := by rw [g.old, eL]; rfl
  have join : t.group.joining.val = [] := List.map_eq_nil_iff.1 (g.joining.trans
      (by rw [show (Task.keygen 0 : Task parties).receiverList = [] from Finset.sort_empty _]; rfl))
  have new : t.group.new.val = 0 := g.new
  have five : t.group.old.val.length = 5 := by simpa using congrArg List.length old
  have count : placeCount t.group = 5 := by rw [placeCount, five, new]
  have keysIn : KeysIn c 5 := ⟨hc.2.2.2.1.1, by rw [← bytes_length, hc.1, (committee_formed 0 (by omega)).2.1]; omega, by
    rw [hc.1]; exact ((committee_formed 0 (by omega)).head (by omega) (by omega)).2.1⟩
  have I : Indexed t.group c c := ⟨5, 5, keysIn, keysIn, by rw [new, join]; rfl, by omega, by rw [old]; decide, by rw [join]; nofun⟩
  have key (p) (hp : p < 5) : keyAt t.group c c p = List.replicate 1568 (.ofNat 256 p) := by
    rw [keyAt, ite_self, keyOf, hc.1, indexAt, join, List.append_nil, old, show [1, 2, 3, 4, 5].getD p 0 - 1 = p
        by interval_cases p <;> rfl, committee_key 0 hp]
  let R : Reading parties := ⟨Witness.tables, [], fun _ => [], parties.point, fun _ => [], fun _ _ => [], [], fun x => x.law.support_nonempty.some⟩
  have fields (a b) : ∃ q, pairs.Greeting.fields t.group a b = ok q := by
    refine (spec_imp_exists (P := fun _ => True) ?_).imp fun _ h => h.1
    unfold pairs.Greeting.fields
    refine spec_bind (nonces_field (R := R) (olds := [0, 1, 2, 3, 4])
      ⟨by decide, by decide, old, ⟨new, by rw [join]; rfl⟩, fun _ _ => rfl, nofun⟩) fun f _ => spec_bind (single_spec _ _) fun ⟨fs, es⟩ ⟨e1, e2⟩ => spec_bind
          (octets_spec _) fun v _ => ?_
    dsimp only at e1 e2
    simp only [uncurry_apply_pair, Std.lift, bind_tc_ok, secret_new, show ¬ t.group.new > 0#usize by scalar_tac, if_false]
    refine spec_bind g.olds_spec fun _ _ => spec_bind g.olds_spec fun _ _ => spec_bind (Moulin.new_spec g ..) fun _ _ => ?_
    step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  have ld : 64 ≤ (Array.repeat 128#usize 0#u8).to_slice.val.length := by simp
  obtain ⟨r, e, h⟩ := spec_imp_exists ((start_claim bits (layer_claim (R := R) (i := 0) (keys := 0) (hedge := 0) bits)).greet t c c false (arr _ 0)
      (alloc.vec.Vec.new U8) _ w sized I ew ld fields)
  refine ⟨_, c, t, arr _ 0, _, w, sized, et, count, I, ew, ld, fields, ?_⟩
  obtain ⟨me, em⟩ : ∃ me, placeWith t.group c c false (R.X.K.gen (digest (arr _ 0))).1 = some me := by
    refine Option.ne_none_iff_exists'.1 fun u => List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 u) 0 (by simp [count]) (decide_eq_true
        ⟨by simp [five], ?_⟩)
    rw [key 0 (by omega), show digest (arr _ 0) = 0 from fixed_arr 64#usize 0]; rfl
  rw [em] at h
  dsimp only at h
  rw [if_pos fun p hp => by
    rw [greets, if_neg (by omega), count] at hp
    rw [key p (List.mem_range.1 (List.mem_filter.1 hp).1)]; exact List.length_replicate] at h
  obtain ⟨_, _, _, _, rfl, -⟩ := h
  exact ⟨_, e⟩
end Refine.MoulinSealed
