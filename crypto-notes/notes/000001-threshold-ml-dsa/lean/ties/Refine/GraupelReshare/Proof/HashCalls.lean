import Refine.GraupelReshare.Proof.HashBase
import Refine.GraupelReshare.Proof.Values
import Refine.GraupelFhe.Witness
/-! # The hashes of resharing are the standard functions -/
noncomputable section
namespace Refine.GraupelReshare.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Hash (Stream two start below xof hashBytes standardPrf dig_bytes row_entries_le numbers_le entries_le
  vals_below start_read)
open Fips204.Keccak (sha3 kmacXof256)
open graupel_reshare_hash
variable (K : graupel_reshare.Ext)

theorem committee_spec (t : U8) (o : U64) (keys : Slice (alloc.vec.Vec U8)) (hl : keys.length ≤ 2 ^ 10)
    (hk : ∀ k ∈ keys.val, k.length ≤ 2 ^ 12) : hash.committee t o keys ⦃ d => bytes d.val = sha3 64 (hashBytes
      ("graupel/committee", two t.val :: two keys.length :: le 8 o.val :: keys.val.map (bytes ·.val))) ⦄ := by
  unfold hash.committee graupel_reshare_hash.graupel.hash.committee
  step with new_spec as ⟨p0, h0⟩
  step as ⟨i, ei⟩
  step with parts_number_spec _ i h0 (by simp) (by scalar_tac) as ⟨p1, h1⟩
  step with parts_number_spec _ keys.len h1 (by simp) (by scalar_tac) as ⟨p2, h2⟩
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  step with part_spec _ _ h2 (by simp) (show bytes s.val = le 8 o.val by rw [es, to_slice_val, ea]; exact toLE_bytes 8 o.bv)
    (by simp) as ⟨p3, h3⟩
  have main : graupel_reshare_hash.graupel.hash.committee_loop ⟨0#usize, keys.len⟩ keys p3 ⦃ p => bytes p.val.val =
      Graupel.Hash.parts (two t.val :: two keys.length :: le 8 o.val :: keys.val.map (bytes ·.val)) ⦄ := by
    unfold graupel_reshare_hash.graupel.hash.committee_loop
    refine index_loop _ (fun k (p : graupel_reshare_hash.graupel.wire.Parts) => p.val.val.length ≤ 2 ^ 27 + 2 ^ 13 * k ∧
      bytes p.val.val = Graupel.Hash.parts (two t.val :: two keys.length :: le 8 o.val :: (keys.val.take k).map (bytes ·.val))) _ _ _ _
      (by simp) ⟨by have := h3.2; simp at this ⊢; omega, by rw [h3.1, ei]; simp⟩ ?_ ?_
    · rintro k it it' p hk' hn ⟨l1, l2⟩
      have hk2 : k.val < keys.val.length := by scalar_tac
      simp only [graupel_reshare_hash.graupel.hash.committee_loop.body, hn, bind_tc_ok]
      step as ⟨v, ev⟩
      have hv : v.val.length ≤ 2 ^ 12 := hk v (ev ▸ List.getElem_mem hk2)
      step with part_any p v.deref l2 (by simp only [Slice.length] at hl; omega) (show _ = bytes v.val by simp [alloc.vec.Vec.deref])
        (by rw [bytes_length]; omega) as ⟨p', e1, e2⟩
      refine ⟨_, rfl, by rw [bytes_length] at e2; omega, ?_⟩
      rw [e1, List.take_add_one, List.getElem?_eq_getElem hk2, ← ev]; simp
    · rintro it it' p hn ⟨-, l2⟩
      simp only [graupel_reshare_hash.graupel.hash.committee_loop.body, hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using l2⟩
  step with main as ⟨p, hp⟩
  exact core_sha3_spec _ _ _ hp (by unfold graupel_reshare_hash.graupel.hash.label.COMMITTEE; decide) (by decide)
theorem listsBytes_le (l : ByParty Values) : (listsBytes l).length ≤ 2 ^ 24 := by
  rw [listsBytes, Refine.Graupel.Hash.flatMap_length listBytes 840 _ fun a _ => limbBytes_length 40 _]
  have := entries_le l; omega

theorem ring_limb (y : RQ) : ringBytes y = limbBytes 15360 (coefficient y) := by
  obtain ⟨v, hv⟩ := held.2.2.1 15360 (by decide) (coefficient y)
  rw [← limbBytes_of_limbs hv, ← (ringBytes_of_limbs hv).2]
theorem hashes (L : Line) (τ) (H : RunInput L → Digest) (hH : StandardHash τ H) : Hashes (own K) H where
  committee x hl hk := by
    refine spec_mono (committee_spec x.threshold x.order x.keys.deref (by simpa [alloc.vec.Vec.deref] using hl)
      (by simpa [alloc.vec.Vec.deref] using hk)) fun d hd => ?_
    simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length] at hd
    rw [hH (.committee _ _ _ _) _ (if_pos ⟨by scalar_tac, by scalar_tac, by scalar_tac, fun k h => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      have : v.val.length ≤ 2 ^ 12 := hk v hv
      rw [bytes_length]; omega⟩), dig, Rust.fixed, hd]
  task x handle old new S hx := by
    show hash.reshare_task x ⦃ _ ⦄
    unfold hash.reshare_task
    step with new_spec as ⟨p0, h0⟩
    step with with_spec _ _ h0 (by simp) hx (by
      have := numbers_le S; simp only [List.length_append, List.length_ofFn]; omega) as ⟨p1, h1⟩
    refine spec_mono (sha3_spec _ _ "graupel/reshare-task" h1 (by unfold hash.label.RESHARE_TASK; decide) (by decide)) fun d hd => ?_
    rw [hH (.task handle old new S) _ rfl, dig, Rust.fixed, hd]; rfl
  run tid s c u n hu hs hc := by
    show hash.reshare_id tid s c ⦃ _ ⦄
    unfold hash.reshare_id
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig tid) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) hs ((numbers_le _).trans (by decide)) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hc ((row_entries_le u).trans (by decide)) as ⟨p3, h3⟩
    refine spec_mono (sha3_spec _ _ "graupel/reshare-id" h3 (by unfold hash.label.RESHARE_ID; decide) (by decide)) fun d hd => ?_
    rw [hH (.run (dig tid) u) _ (if_pos ⟨n, hu⟩), dig, Rust.fixed, hd]; rfl
  view rid c x n hx hc := by
    show hash.reshare_view rid c ⦃ _ ⦄
    unfold hash.reshare_view
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig rid) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) hc ((row_entries_le x).trans (by decide)) as ⟨p2, h2⟩
    refine spec_mono (sha3_spec _ _ "graupel/reshare-view" h2 (by unfold hash.label.RESHARE_VIEW; decide) (by decide)) fun d hd => ?_
    rw [hH (.view (dig rid) x) _ (if_pos ⟨n, hx⟩), dig, Rust.fixed, hd]; rfl
  handle view c hc := by
    show hash.reshare_handle view c ⦃ _ ⦄
    unfold hash.reshare_handle
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig view) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) rfl (by simpa using hc) as ⟨p2, h2⟩
    refine spec_mono (sha3_spec _ _ "graupel/reshare-handle" h2 (by unfold hash.label.RESHARE_HANDLE; decide) (by decide)) fun d hd l n hl e => ?_
    rw [hH (.handle (dig view) l) _ (if_pos ⟨n, hl⟩), dig, Rust.fixed, hd, e]; rfl
  record x c share keys n hk hx hc := by
    show hash.record x c ⦃ _ ⦄
    unfold hash.record
    have e : bytes hash.label.RECORD.val = ascii "graupel/record" := by unfold hash.label.RECORD; decide
    have := Refine.Graupel.Hash.ascii_short e (by decide)
    have : x.val.length < 2 ^ 61 := by rw [← bytes_length, hx, Refine.Graupel.Hash.ringBytes_length]; decide
    have : c.val.length < 2 ^ 61 := by rw [← bytes_length, hc]; exact (row_entries_le keys).trans_lt (by decide)
    step as ⟨x0, h0⟩
    step as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    step as ⟨x3, h3⟩
    step as ⟨d, hd⟩
    replace hd : bytes d.val = sha3 64 (hashBytes ("graupel/record", [ringBytes share, row (entries keys)])) := by
      rw [hd, e, hx, hc]
      simp only [sha3, Refine.Mldsa.read, Nat.zero_add, Fips204.Keccak.sponge_eq_spongeP, hashBytes, Graupel.Hash.parts, List.flatMap_cons,
        List.nil_append, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [hH (.record share keys) _ (if_pos ⟨n, hk⟩), dig, Rust.fixed, hd]

theorem prfs (f) (hf : StandardPrf f) : Prfs (own K) f where
  draw k n fresh word view length key me string d hk hn hs hw hl := by
    show hash.reshare_draw k n fresh word 0#usize view length ⦃ _ ⦄
    unfold hash.reshare_draw
    step with new_spec as ⟨p0, h0⟩
    step with number_spec _ (hn.trans_lt (by have := me.2; omega)) as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = two (me.val + 1) by rw [e1, to_slice_val, n1, hn]) (by simp [two]) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) hs (by simp) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hw (by cases d <;> decide) as ⟨p3, h3⟩
    step with number_spec 0#usize (by decide) as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = two (0) by rw [e4, to_slice_val, n4]) (by simp [two]) as ⟨p4, h4⟩
    step as ⟨s5, e5⟩
    step with with_spec _ _ h4 (by simp) (show bytes s5.val = List.ofFn (dig view) by rw [e5, to_slice_val, dig_bytes]) (by simp) as ⟨p5, h5⟩
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    step with kmac_spec _ hash.label.RESHARE_DRAW _ "graupel/reshare-draw" key hk h5 (by unfold hash.label.RESHARE_DRAW; decide) (by decide) as ⟨t, ht⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : z.val.slice.val.length = length.val := by rw [ez]; exact (congrArg List.length ev).trans (by simp)
    rw [show drawBytes d _ = _ from hf key (.draw me string d (dig view)), ← hl, ← ls]
    exact hy
  capsule k n fresh word m view key me string peer hk hn hs hw hm := by
    show hash.reshare_draw k n fresh word m view 32#usize ⦃ _ ⦄
    unfold hash.reshare_draw
    step with new_spec as ⟨p0, h0⟩
    step with number_spec _ (hn.trans_lt (by have := me.2; omega)) as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = two (me.val + 1) by rw [e1, to_slice_val, n1, hn]) (by simp [two]) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) hs (by simp) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hw (by decide) as ⟨p3, h3⟩
    step with number_spec _ (hm.trans_lt (by have := peer.2; omega)) as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = two (peer.val + 1) by rw [e4, to_slice_val, n4, hm]) (by simp [two]) as ⟨p4, h4⟩
    step as ⟨s5, e5⟩
    step with with_spec _ _ h4 (by simp) (show bytes s5.val = List.ofFn (dig view) by rw [e5, to_slice_val, dig_bytes]) (by simp) as ⟨p5, h5⟩
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    step with kmac_spec _ hash.label.RESHARE_DRAW _ "graupel/reshare-draw" key hk h5 (by unfold hash.label.RESHARE_DRAW; decide) (by decide) as ⟨t, ht⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : z.val.slice.val.length = 32 := by rw [ez]; exact (congrArg List.length ev).trans (by simp)
    rw [Are, show f key _ = _ from hf key (.capsule me string peer (dig view)), start_read, ← ls]
    exact hy
  pair k m n tid low high key a b c c' hk hm hn hc hc' := by
    show hash.pair_key_part k m n tid low high ⦃ _ ⦄
    unfold hash.pair_key_part
    step with new_spec as ⟨p0, h0⟩
    step with number_spec _ (hm.trans_lt (by have := a.2; omega)) as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = two (a.val + 1) by rw [e1, to_slice_val, n1, hm]) (by simp [two]) as ⟨p1, h1⟩
    step with number_spec _ (hn.trans_lt (by have := b.2; omega)) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = two (b.val + 1) by rw [e2, to_slice_val, n2, hn]) (by simp [two]) as ⟨p2, h2⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = List.ofFn (dig tid) by rw [e3, to_slice_val, dig_bytes]) (by simp) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) hc (by rw [List.length_ofFn]; decide) as ⟨p4, h4⟩
    step with with_spec _ _ h4 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hc'
      (by rw [List.length_ofFn]; decide) as ⟨p5, h5⟩
    step with kmac_spec _ hash.label.PAIR _ "graupel/pair" key hk h5 (by unfold hash.label.PAIR; decide) (by decide) as ⟨t, ht⟩
    refine spec_mono (bytes_spec 32#usize t ht) fun v hv => ?_
    rw [Are, hv, show f key (.pair a b (dig tid) c c') = _ from hf key (.pair a b (dig tid) c c')]; rfl
  tag k rid low high word sender view key x hk h1' h2' h3' hw h4' h5' := by
    obtain ⟨_, lo, hi, nm, who, _⟩ := x
    obtain rfl : _ = dig rid := h1'.symm
    obtain rfl : _ = dig view := h5'.symm
    dsimp only at h2' h3' hw h4'
    show hash.echo k rid low high word sender view ⦃ _ ⦄
    unfold hash.echo
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig rid) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (h2'.trans_lt (by have := lo.2; omega)) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = two (lo.val + 1) by rw [e2, to_slice_val, n2, h2']) (by simp [two]) as ⟨p2, h2⟩
    step with number_spec _ (h3'.trans_lt (by have := hi.2; omega)) as ⟨a3, n3⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = two (hi.val + 1) by rw [e3, to_slice_val, n3, h3']) (by simp [two]) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) hw (by cases nm <;> decide) as ⟨p4, h4⟩
    step with number_spec _ (h4'.trans_lt (by have := who.2; omega)) as ⟨a5, n5⟩
    step as ⟨s5, e5⟩
    step with with_spec _ _ h4 (by simp) (show bytes s5.val = two (who.val + 1) by rw [e5, to_slice_val, n5, h4']) (by simp [two]) as ⟨p5, h5⟩
    step as ⟨s6, e6⟩
    step with with_spec _ _ h5 (by simp) (show bytes s6.val = List.ofFn (dig view) by rw [e6, to_slice_val, dig_bytes]) (by simp) as ⟨p6, h6⟩
    step with kmac_spec _ hash.label.ECHO _ "graupel/echo" key hk h6 (by unfold hash.label.ECHO; decide) (by decide) as ⟨t, ht⟩
    refine spec_mono (bytes_spec 32#usize t ht) fun v hv => ?_
    rw [Are, hv, show f key (.tag ⟨dig rid, lo, hi, nm, who, dig view⟩) = _ from hf key (.tag ⟨dig rid, lo, hi, nm, who, dig view⟩)]; rfl
  point k rid low high word i count p key lo hi pad hk hl hh hw hi6 hc hp := by
    show hash.reshare_point k rid low high word i count p ⦃ _ ⦄
    unfold hash.reshare_point
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig rid) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (hl.trans_lt (by have := lo.2; omega)) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = two (lo.val + 1) by rw [e2, to_slice_val, n2, hl]) (by simp [two]) as ⟨p2, h2⟩
    step with number_spec _ (hh.trans_lt (by have := hi.2; omega)) as ⟨a3, n3⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = two (hi.val + 1) by rw [e3, to_slice_val, n3, hh]) (by simp [two]) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) hw (by cases pad <;> decide) as ⟨p4, h4⟩
    step with number_spec i (by omega) as ⟨a5, n5⟩
    step as ⟨s5, e5⟩
    step with with_spec _ _ h4 (by simp) (show bytes s5.val = two (i.val) by rw [e5, to_slice_val, n5]) (by simp [two]) as ⟨p5, h5⟩
    step with kmac_spec _ hash.label.RESHARE_POINT _ "graupel/reshare-point" key hk h5 (by unfold hash.label.RESHARE_POINT; decide) (by decide) as ⟨t, ht⟩
    have h2p := Residues.prime_bound i.val hi6
    refine spec_mono (below_spec t count p ht (by omega)) fun v hv => ?_
    haveI : NeZero (prime i.val) := ⟨by omega⟩
    rw [hv, hp, hc, ← vals_below, vals, Refine.Graupel.Hash.map_range_eq]
    exact congrArg List.ofFn (funext fun n => (hf key (.point (dig rid) lo hi pad) i.val hi6 n).symm)
  coin_key k handle record key hk := by
    show hash.reshare_coin_key k handle record ⦃ _ ⦄
    unfold hash.reshare_coin_key
    step as ⟨z, ez⟩
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig handle) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = List.ofFn (dig record) by rw [e2, to_slice_val, dig_bytes]) (by simp) as ⟨p2, h2⟩
    step with kmac_spec _ hash.label.RESHARE_COIN_KEY _ "graupel/coin-key" key hk h2 (by unfold hash.label.RESHARE_COIN_KEY; decide)
      (by decide) as ⟨t, ht⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    have e0 : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) z.val () =
        .ok (z.val.to_slice, fun s => z.val.from_slice s) := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeFullSlice.index_mut]
    change WP.spec (core.array.Array.index_mut _ z.val () >>= _) _
    rw [e0]
    simp only [bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : z.val.to_slice.val.length = 32 := by simp
    rw [Are, show f key _ = _ from hf key (.coinKey (dig handle) (dig record)), start_read,
      Array.from_slice_val _ _ (by rw [ly, ls]; rfl), hy, ls]
    rfl
  stored k rid low high key i j hk hl hh := by
    show hash.stored_pair_key k rid low high ⦃ _ ⦄
    unfold hash.stored_pair_key
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig rid) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (hl.trans_lt (by have := i.2; omega)) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = two (i.val + 1) by rw [e2, to_slice_val, n2, hl]) (by simp [two]) as ⟨p2, h2⟩
    step with number_spec _ (hh.trans_lt (by have := j.2; omega)) as ⟨a3, n3⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = two (j.val + 1) by rw [e3, to_slice_val, n3, hh]) (by simp [two]) as ⟨p3, h3⟩
    step with kmac_spec _ hash.label.STORED _ "graupel/stored" key hk h3 (by unfold hash.label.STORED; decide) (by decide) as ⟨t, ht⟩
    refine spec_mono (bytes_spec 32#usize t ht) fun v hv => ?_
    rw [Are, hv, show f key (.stored (dig rid) i j) = _ from hf key (.stored (dig rid) i j)]; rfl

theorem row_stream (a b c N : ℕ) (hc : c = b) (hN : N = a * b) (g : Stream) : (List.ofFn fun j : Fin N => g j) =
    row (List.ofFn fun (l : Fin a) (k : Fin c) => g (b * l.val + k.val)) := by
  subst hc hN
  rw [row, List.flatMap_def, List.map_ofFn]
  exact (Refine.Graupel.Hash.ofFn_flat a c g).symm
theorem weighs (W) (hW : StandardWeights W) : Weighs (own K) W := fun rid c length x n hx hc hl => by
    show hash.reshare_weights rid c length ⦃ _ ⦄
    unfold hash.reshare_weights
    step as ⟨v, ev⟩
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = List.ofFn (dig rid) by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) hc ((row_entries_le x).trans (by decide)) as ⟨p2, h2⟩
    step with cshake_spec hash.label.RESHARE_WEIGHTS _ "graupel/reshare-weights" h2 (by unfold hash.label.RESHARE_WEIGHTS; decide)
      (by decide) as ⟨t, ht⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : v.slice.val.length = 40 * 46080 := (congrArg List.length ev).trans (List.length_replicate.trans hl)
    have e : W (.inr (dig rid, x)) = _ := funext fun l => funext fun k => hW (dig rid) x ⟨n, hx⟩ l k
    rw [e]
    refine hy.trans ?_
    rw [ls, Refine.Mldsa.read]
    simp only [Nat.zero_add, List.nil_append, List.cons_append]
    exact row_stream 40 46080 (180 * 256) (40 * 46080) (by norm_num) rfl _
end Refine.GraupelReshare.Hash
