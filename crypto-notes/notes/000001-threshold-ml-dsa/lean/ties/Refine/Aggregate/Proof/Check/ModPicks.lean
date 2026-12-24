import Refine.Aggregate.Proof.Check.ModIndices
import Refine.Aggregate.Proof.Check.Picks
open Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Reader Refine.Aggregate.Codes Refine.Aggregate.Messages aggregate_verify.forms.two_layer aggregate_verify.pair_list

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {c : header.Header} {com : Words Nw}

theorem count_le {n} {x : forms.two_layer.Entry} (hx : EntOk n x) : x.count.val + 64 ≤ 2 ^ (classOf n).ln := by
  have h := hx.step4.2.2.2
  rw [← hx.count, Mod.Indices.Class.H'] at h
  rcases class_cases n with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at h ⊢ <;> simp at h ⊢ <;> omega

theorem ln_le (n : ℕ) : 8 ≤ (classOf n).ln ∧ (classOf n).ln ≤ 12 := by
  rcases class_cases n with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> simp

theorem pick_in_spec (h : HeaderOk c com) (all : Slice PairList) (ha : ∀ s ∈ all.val, PairListOk s) (x : forms.two_layer.Entry)
    (hx : EntOk (listSize com) x) (hr : x.pair_list.val < all.length)
    (hs : (classOf (listSize com)).named (entOf x) ⊆ listed ((all.val.map pairsOf).getD x.pair_list.val [])) :
    picked_in all c x ⦃ r => ∃ y, r = some y ∧ MessageListOk (held y) ∧
      messagesOf (held y) = (classOf (listSize com)).msgList (Call.each (all.val.map pairsOf)) (entOf x) ⦄ := by
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice PairList) all x.pair_list =
      ok (some (all.val[x.pair_list.val]'(by scalar_tac))) := by
    simp [core.slice.Slice.get, hr]
  have hg := pairList_get hr
  generalize hsh : all.val[x.pair_list.val]'(by scalar_tac) = sh at hget hg
  have hok : PairListOk sh := ha sh (hsh ▸ List.getElem_mem _)
  unfold picked_in
  simp only [bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair, hget,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  step with entry_indices_spec h x hx as ⟨indices, hindices⟩
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  step as ⟨s1, hs1⟩
  step with core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ u32_ne_spec as ⟨b, hb⟩
  have hrise : (u32s indices.val).Pairwise (· < ·) := hindices ▸ sort_rising _
  have hlen : indices.val.length ≤ 2 ^ 12 := by
    have e : indices.val.length = #((classOf (listSize com)).named (entOf x)) := by
      rw [← Finset.length_sort (· ≤ ·), ← hindices, u32s, List.length_map]
    have := count_le hx
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (ln_le (listSize com)).2
    have : #((classOf (listSize com)).named (entOf x)) ≤ #(entOf x).bm := card_image_le
    have := hx.count
    omega
  split
  · have e : indices.val = s1.val := by rw [← hb.1 ‹_›]; rfl
    simp only [PairList.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok, WP.spec_ok]
    refine ⟨_, rfl, hok.listed, ?_⟩
    have e2 : (entOf x).r = x.pair_list.val := rfl
    rw [pick_whole (by rw [e2, hg, hok.fst, ← hindices, e, hs1]; rfl), e2, hg, hok.snd]
    rfl
  · step as ⟨l, hl⟩
    subst hl
    have hin : ∀ w ∈ u32s indices.val, w ∈ indicesIn sh := fun w hw => by
      rw [hindices, Finset.mem_sort] at hw
      have := hs hw
      rwa [hg, listed, hok.fst, List.mem_toFinset] at this
    step with places_spec sh indices.deref hok (by rw [deref_val]; exact hrise) as ⟨o1, ho1⟩
    have hp := placesOf_some hin
    rw [deref_val] at ho1
    have ho := ho1.trans hp
    obtain ⟨ps, rfl, hps⟩ := Option.map_eq_some_iff.1 ho
    have hlt := placesOf_lt hp
    rw [← hps] at hp hlt
    simp only
    step with picked_spec sh.val.messages ps.deref hok.listed as ⟨o2, ho2⟩
    · have : ps.val.length = indices.val.length := by simpa [u32s] using hlt.1
      rw [Slice.length, deref_val]
      omega
    rw [deref_val] at ho2
    cases o2 with
    | none =>
      obtain ⟨p, hp1, hp2⟩ := ho2
      have := hlt.2 p hp1
      have := hok.count
      omega
    | some y =>
      simp only [bind_tc_ok, WP.spec_ok]
      refine ⟨_, rfl, ho2.2.1, ?_⟩
      rw [← hok.fst] at hp
      have e := pick_picked (pairsOf sh) hp
      rw [hok.snd] at e
      have e2 : (entOf x).r = x.pair_list.val := rfl
      rw [pick_each, e2, hg, ← hindices, ← e]
      exact ho2.2.2

theorem pick_spec (h : HeaderOk c com) (a : Asked) (ha : AskedOk a) (x : forms.two_layer.Entry) (hx : EntOk (listSize com) x)
    {k es i} (hi : i < k) (he : entOf x = es i) (h5 : (classOf (listSize com)).Step5 k es (callOf a)) :
    Asked.picked_for a c x ⦃ r => ∃ y, r = some y ∧ PickIs (callOf a) (listSize com) es y i ⦄ := by
  unfold PickIs
  rw [← he]
  cases a with
  | One m need =>
    unfold Asked.picked_for
    have := count_le hx
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (ln_le (listSize com)).2
    step with one_spec m x.count ha (by omega) as ⟨l, h1, h2⟩
    exact ⟨_, rfl, h1, by rw [callOf, pick_one, ← hx.count]; exact h2⟩
  | PairLists all =>
    unfold Asked.picked_for
    have h1 := h5.1 i hi
    have h2 := indices_listed h5 hi
    rw [← he] at h1 h2
    exact pick_in_spec h all ha x hx (by simpa [entOf] using h1) h2

theorem picks_spec (h : HeaderOk c com) (a : Asked) (ha : AskedOk a) (v : Slice forms.two_layer.Entry) {es}
    (hv : Reads (listSize com) v.val es) (hk : v.length ≤ 4)
    (h5 : (classOf (listSize com)).Step5 v.length es (callOf a)) :
    Asked.picked_lists a c v ⦃ r => ∃ picks of, r = .Ok (picks, of) ∧
      Shared (PickIs (callOf a) (listSize com) es) picks.val (nats of.val) v.length ⦄ := by
  unfold Asked.picked_lists Asked.picked_lists_loop
  refine range_loop _ _ (fun k (q : alloc.vec.Vec Picked × alloc.vec.Vec Usize) => k ≤ v.length ∧
    Shared (PickIs (callOf a) (listSize com) es) q.1.val (nats q.2.val) k) _ ?_ ?_ _ _
    ⟨by simp, by simpa [nats] using Shared.nil _⟩
  · rintro i it it' ⟨picks, of⟩ hi ⟨-, hS⟩ e
    have hi' : i.val < v.val.length := by simpa using hi
    have h1 := hS.len
    have h2 := hS.le
    simp only [nats_length] at h1 h2
    simp only [Asked.picked_lists_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨o, ho⟩
    cases o with
    | none =>
      simp only
      step as ⟨of1, hof⟩
      step as ⟨x, hx⟩
      subst hx
      step with pick_spec h a ha _ (hv _ hi').1 hi' (hv _ hi').2 h5 as ⟨o2, y, ho2, hy⟩
      subst ho2
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨picks1, hr⟩
      refine .inl ⟨_, rfl, hi', ?_⟩
      have := hS.new hy
      simpa [hr, hof, nats] using this
    | some j =>
      simp only
      obtain ⟨hj, e2⟩ := ho j rfl
      step as ⟨i1, hi1⟩
      step as ⟨of1, hof⟩
      refine .inl ⟨_, rfl, hi', ?_⟩
      have e3 : es j.val = es i.val := by rw [← (hv _ hi').2, ← (hv _ (hj.trans hi')).2, e2]
      have := hS.again hj (fun x hx => by unfold PickIs at hx ⊢; rwa [← e3])
      have e4 : (nats of.val).getD j.val 0 = i1.val := by
        rw [hi1, List.getD_eq_getElem _ _ (by simp; omega)]; simp [nats]
      simpa [hof, nats, ← e4] using this
  · rintro it it' ⟨picks, of⟩ k hk1 ⟨hk2, hS⟩ e
    simp only [Asked.picked_lists_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    obtain rfl : k = v.length := le_antisymm hk2 (by simpa using hk1)
    exact ⟨_, rfl, picks, of, rfl, hS⟩

theorem payload_of_spec (F : Mod.Scheme.Fixed Nw) (h : HeaderOk c com) (v : Slice forms.two_layer.Entry) {es}
    (hv : Reads (listSize com) v.val es) (hk : v.length ≤ 4) (of : Slice Usize) (digests : Slice (Array U64 7#usize))
    (stated : Usize) (nm : ℕ → Entries.Entry × MsgList) (hl : of.length = v.length) (hn : ∀ i < v.length, (nm i).1 = es i)
    (hd : ∀ i < v.length, ∃ d, digests.val[(nats of.val).getD i 0]? = some d ∧
      wds d.val = List.ofFn (F.dig (saltOf com) (code (nm i).2))) :
    payload_of c v of digests stated ⦃ r => ∃ p, r = .Ok p ∧
      wds p.val = payloadTo F (classOf (listSize com)) v.length com nm ⦄ := by
  unfold payload_of payload_of_loop
  refine range_loop _ _ (fun k (p : alloc.vec.Vec U64) => k ≤ v.length ∧ p.val.length ≤ 100 * k ∧
    wds p.val = payloadTo F (classOf (listSize com)) k com nm) _ ?_ ?_ _ _
    ⟨by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity, wds]; rfl⟩
  · rintro i it it' p hi ⟨-, hb, hp⟩ e
    have hi' : i.val < v.val.length := by simpa using hi
    obtain ⟨d, hd1, hd2⟩ := hd i hi'
    obtain ⟨hx, hxe⟩ := hv _ hi'
    simp only [payload_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx1⟩
    step with put_digits_spec h as ⟨p1, hp1⟩
    step as ⟨x1, hx2⟩
    rw [← hx1] at hx hxe hx2
    subst hx2
    have hlen := hx.len
    have hw : 2 ^ (classOf (listSize com)).ln / 64 ≤ 64 ∧ (classOf (listSize com)).lc - (classOf (listSize com)).ln ≤ 2 := by
      rcases class_cases (listSize com) with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> simp
    have hl1 : p1.val.length ≤ p.val.length + 2 := by
      have := congrArg List.length hp1
      simp only [wds_length, List.length_append, digits, List.length_map, List.length_range] at this
      omega
    have hum : 2 ^ 20 ≤ Usize.max := by scalar_tac
    step with Table.extend_words_spec p1 x1.bits.deref (by rw [deref_val]; scalar_tac) as ⟨p2, hp2⟩
    step as ⟨j, hj⟩
    have ej : (nats of.val).getD i.val 0 = j.val := by
      rw [hj, List.getD_eq_getElem _ _ (by simp; scalar_tac)]; simp [nats]
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Array U64 7#usize)) digests j =
        ok (some d) := by rw [ej] at hd1; simp [core.slice.Slice.get, hd1]
    have hl2 : p2.val.length ≤ p.val.length + 66 := by
      rw [hp2, List.length_append, deref_val]; scalar_tac
    simp only [hget, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨s1, hs1⟩
    step with Table.extend_words_spec as ⟨p3, hp3⟩
    refine .inl ⟨_, rfl, hi', ?_, ?_⟩
    · rw [hp3, List.length_append, hs1]; simp; omega
    · have hbits : bitWords (nm i.val).1.bm (2 ^ (classOf (listSize com)).ln / 64) = wds x1.bits.val :=
        bitWords_wds hlen (by rw [hn _ hi', ← hxe]; rfl)
      have ht : (nm i.val).1.t = x1.shard.val := by rw [hn _ hi', ← hxe]; rfl
      refine Eq.trans ?_ (payload_succ F _ _ com nm).symm
      rw [hbits, ht, ← hd2, ← hp, hp3, Table.wds_append, hp2, Table.wds_append, hp1, hs1]
      simp [alloc.vec.Vec.deref]
  · rintro it it' p k hk1 ⟨hk2, -, hp⟩ e
    simp only [payload_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    obtain rfl : k = v.length := le_antisymm hk2 (by simpa using hk1)
    exact ⟨_, rfl, p, rfl, hp⟩

end Refine.Aggregate.Check.Mod
