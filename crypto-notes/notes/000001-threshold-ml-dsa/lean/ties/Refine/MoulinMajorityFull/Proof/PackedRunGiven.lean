import Refine.MoulinMajorityFull.Proof.PackedRunGive
open Common Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {t : MoulinMajority.Task G} {i : Party G} {n : ℕ}

abbrev gotOf (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (b : Bool) : List ℕ := gotAt t i n (b, false, gives t b n)
abbrev partSize (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (b : Bool) : ℕ := Form.size [(false, (gotOf t i n b).length)]
theorem placed_give (hn : n ≠ 2) (y : Bytes) (g : ℕ) :
    (MoulinMajority.placed t i n y false g).1 = (if g ∈ gotOf t i n false then
      (MoulinMajority.unpack [(false, (gotOf t i n false).length)] (y.take (partSize t i n false)) ((gotOf t i n false).idxOf g)).1 else 0) ∧
    (MoulinMajority.placed t i n y true g).1 = if g ∈ gotOf t i n true then (MoulinMajority.unpack [(false, (gotOf t i n true).length)]
      ((y.drop (partSize t i n false)).take (partSize t i n true)) ((gotOf t i n true).idxOf g)).1 else 0 := by
  simp only [MoulinMajority.placed, vectors_give hn, List.map_cons, List.map_nil, pieces, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.sum_cons, List.sum_nil, Pi.add_apply, gotAt_none]
  constructor <;> split_ifs <;> simp_all
theorem fits_length (hn : n ≠ 2) {y : Bytes} (h : (cutBy [Field.pieceAt t i (.packed n)] y).isSome) :
    y.length = partSize t i n false + partSize t i n true := by
  obtain ⟨p, rfl, hp⟩ := (cut_isSome_iff _ _).1 h
  rw [cut_sizes hp]
  simp [sizeOf', Field.pieceAt, vectors_give hn, gotAt_none, Form.size]

variable [X : MoulinMajority.Rust.Ext]
omit X in
theorem filled_at (count : Usize) (places : Slice Usize) (x : Slice field.Fp) {b : Bool} (hc : count.val = gives t b n)
    (hp : places.val.map (·.val) = gotOf t i n b) {f} (hx : Audit.Tab IsP x.val (gotOf t i n b).length f) :
    packed.layout.filled field.Fp.Insts.Moulin_majority_fullFieldScalar count places x ⦃ r => Audit.Tab IsP r.val (gives t b n)
      fun g => if g ∈ gotOf t i n b then f ((gotOf t i n b).idxOf g) else 0 ⦄ := by
  have F := gotAt_facts (t := t) i n b (gives t b n)
  refine spec_mono (layout_filled_spec fpLaws count places x (by rw [hx.1, ← hp, List.length_map]) (hp ▸ F.1)
    (fun p m => hc ▸ F.2 _ (show p.val ∈ gotOf t i n b from hp ▸ List.mem_map_of_mem m)) (tab_words.1 hx).2) fun r ⟨g, e⟩ => tab_words.2 ⟨e.trans ?_, g⟩
  rw [hc, hp]
  refine List.map_congr_left fun j _ => ?_
  split
  · next h =>
    have := List.idxOf_lt_length_of_mem h
    rw [show x.val.map fpLaws.val = _ from (tab_words.1 hx).1, List.getD_eq_getElem _ _ (by simpa using this)]; simp
  · rfl

theorem given_points_spec (hw : System.Platform.numBits = 64) (ht : Ok t) (h3 : 3 ≤ n) (h11 : n ≤ 11) {r : Broadcast G}
    {shape : packed.shape.Shape} (hsh : ShapeIs shape t) (place : Usize) (hp : t.partyList[place.val]? = some i)
    (shows : Slice packed.reveal.Reveal) (hs : Packed.flat shows.val = Packed.opensIn t r n) (k : Usize) (hk : k.val = t.slots) (y : Slice U8)
    (hy : (cutBy [Field.pieceAt t i (.packed n)] (bytes y.val)).isSome) (a b : alloc.vec.Vec field.Fp) (hb : b.val = []) :
    packed.prepare.given_points shape place shows k y a b ⦃ z =>
      Audit.Tab IsP (show alloc.vec.Vec field.Fp from z.1).val (gives t false n) (fun g => (MoulinMajority.placed t i n (bytes y.val) false g).1) ∧
      Audit.Tab IsP (show alloc.vec.Vec field.Fp from z.2).val (if i ∈ t.signers then gives t true n else 0)
        fun g => (MoulinMajority.placed t i n (bytes y.val) true g).1 ⦄ := by
  have big := wide_max hw
  obtain ⟨hp', ei⟩ := List.getElem?_eq_some_iff.1 hp
  have hi : i ∈ t.parties := (Finset.mem_sort _).1 (ei ▸ List.getElem_mem hp')
  have len := fits_length (by omega) hy
  have vl : (bytes y.val).length = y.val.length := by simp [bytes]
  have l0 := (gotAt_le (t := t) i n false _).trans (gives_le ht false n)
  have l1 := (gotAt_le (t := t) i n true _).trans (gives_le ht true n)
  have z0 : partSize t i n false ≤ 2 ^ 26 := by rw [partSize, Bits.size_one]; simp only [MoulinMajority.width]; unfold gotOf; simp; omega
  have z1 : partSize t i n true ≤ 2 ^ 26 := by rw [partSize, Bits.size_one]; simp only [MoulinMajority.width]; unfold gotOf; simp; omega
  unfold packed.prepare.given_points
  refine spec_bind (counts_at hw ht h3 h11 shows hs k hk) ?_
  rintro ⟨sides, shown⟩ ⟨s0, s1, -, -⟩
  dsimp only at s0 s1
  simp only [Std.uncurry]
  refine spec_bind (Packed.shape_parties_spec hsh) fun seats hseats => ?_
  refine spec_bind (Packed.shape_parties_spec hsh) fun seats' hseats' => ?_
  have ls : seats'.val.length = t.partyList.length := by
    have := congrArg List.length hseats'; simpa [sPts, holders, Task.partyList] using this
  step as ⟨seat, hseat⟩
  have pt : seat.val = G.point i := by rw [hseat, party_point hseats' hp', ei]
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  have e0 : ∀ x : Usize, x = sides.val[0] → x.val = gives t false n := fun x e => by rw [e, ← s0]; simp
  have e1 : ∀ x : Usize, x = sides.val[1] → x.val = gives t true n := fun x e => by rw [e, ← s1]; simp
  refine spec_bind (form_at ht hsh hi seat pt (by omega : n ≠ 2) (e0 _ h0) (e1 _ h1)) fun f hf => ?_
  step as ⟨wide, hwide⟩
  step as ⟨kp, hkp⟩
  have ew : wide.val = (gotOf t i n false).length := by rw [hwide]; exact hf.1
  have ek : kp.val = (gotOf t i n true).length := by rw [hkp]; exact hf.2
  step as ⟨v, hv⟩
  refine spec_bind (vec_len hw (ew ▸ hv) (by unfold gotOf; omega)) fun first hfirst => ?_
  step as ⟨v1, hv1⟩
  refine spec_bind (vec_len hw (ek ▸ hv1) (by unfold gotOf; omega)) fun second hsecond => ?_
  have f1 : first.val = partSize t i n false := hfirst
  have f2 : second.val = partSize t i n true := hsecond
  step as ⟨i4, h4⟩
  step
  step as ⟨y0, hy0⟩
  have hy0 : y0.val = y.val.take first.val := by simpa using hy0
  refine spec_bind (read_any hw y0 (by rw [hy0, List.length_take]; omega)) fun v2 hv2 => ?_
  have hv2 := hv2 _ (show _ = partSize t i n false by rw [hy0, List.length_take]; omega)
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨y1, hy1⟩
  refine spec_bind (read_any hw y1 (by rw [hy1, List.length_drop]; omega)) fun v3 hv3 => ?_
  have hv3 := hv3 _ (show _ = partSize t i n true by rw [hy1, List.length_drop]; omega)
  step as ⟨i5, h5⟩
  refine spec_bind (shape_f_spec hsh) fun f6 h6 => ?_
  step as ⟨i7, h7⟩
  refine spec_bind (given_at_game ht false seats hseats f6 h6 hi seat pt (by omega : n ≠ 2) i7) fun v4 hv4 => ?_
  rw [e0 _ h7] at hv4
  step as ⟨s4, hs4⟩
  have t4 : s4.val = v2.val := by
    rw [show s4.val = v2.val.take wide.val by simpa using hs4, List.take_of_length_le (by rw [hv2.1, ew])]
  refine spec_bind (filled_at i5 _ s4 (e0 _ h5) (by rw [Audit.deref_val]; exact hv4) (t4 ▸ hv2)) fun v6 hv6 => ?_
  have A : Audit.Tab IsP v6.val (gives t false n) fun g => (MoulinMajority.placed t i n (bytes y.val) false g).1 := hv6.congr fun g _ => by
    rw [(placed_give (by omega) _ g).1, hy0, f1]; simp only [bytes, List.map_take]
  refine spec_bind (shape_keeps_spec hsh place) fun kb hkb => ?_
  have kp' : place.val < t.signers.card ↔ i ∈ t.signers := by
    have e : i ∈ t.signers ↔ i ∈ t.partyList.take t.signers.card := by rw [← Packed.signersSort]; exact (Finset.mem_sort _).symm
    rw [e, List.mem_take_iff_getElem]
    refine ⟨fun h => ⟨place.val, by omega, ei⟩, fun ⟨m, hm, e'⟩ => ?_⟩
    have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup t.parties _) (hi := (lt_min_iff.1 hm).2) (hj := hp')).1 (e'.trans ei.symm)
    omega
  by_cases hkeep : i ∈ t.signers
  · rw [hkb, if_pos (by simpa using kp'.2 hkeep), if_pos hkeep]
    step as ⟨i8, h8⟩
    refine spec_bind (Packed.shape_signers_spec hsh (Finset.card_le_card (sizes G t ht).sizes.2.2.2.2.2.2.1)) fun ks hks => ?_
    refine spec_bind (shape_f_spec hsh) fun f9 h9 => ?_
    step as ⟨i10, h10⟩
    refine spec_bind (given_at_game ht true ks hks f9 h9 hi seat pt (by omega : n ≠ 2) i10) fun v7 hv7 => ?_
    rw [e1 _ h10] at hv7
    step as ⟨s7, hs7⟩
    have t7 : s7.val = v3.val := by
      rw [show s7.val = v3.val.take kp.val by simpa using hs7, List.take_of_length_le (by rw [hv3.1, ek])]
    refine spec_bind (filled_at i8 _ s7 (e1 _ h8) (by rw [Audit.deref_val]; exact hv7) (t7 ▸ hv3)) fun v9 hv9 => ?_
    refine (spec_ok _).2 ⟨A, hv9.congr fun g _ => ?_⟩
    rw [(placed_give (by omega) _ g).2, hy1, f1, List.take_of_length_le (by rw [List.length_drop]; omega)]
    simp only [bytes, List.map_drop]
  · rw [hkb, if_neg (by simpa using fun h => hkeep (kp'.1 h)), if_neg hkeep]
    exact (spec_ok _).2 ⟨A, by rw [show (show alloc.vec.Vec field.Fp from b).val = [] from hb]; exact .nil _⟩

omit X in
theorem reads_spec (hw : System.Platform.numBits = 64) (held : Slice (alloc.vec.Vec U8)) (h : ∀ e ∈ held.val, e.val.length < 2 ^ 32)
    (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (hv : v.val = []) :
    exchange_packed_loop0 ⟨0#usize, held.len⟩ held v ⦃ r => List.Forall₂ (fun (x : alloc.vec.Vec field.Fp) (e : alloc.vec.Vec U8) =>
      ∀ m, e.val.length = Form.size [(false, m)] → Audit.Tab IsP x.val m fun j => (MoulinMajority.unpack [(false, m)] (bytes e.val) j).1) r.val held.val ⦄ := by
  unfold exchange_packed_loop0
  refine Turns.span_loop _ (fun p (u : alloc.vec.Vec (alloc.vec.Vec field.Fp)) => List.Forall₂ (fun (x : alloc.vec.Vec field.Fp)
    (e : alloc.vec.Vec U8) => ∀ m, e.val.length = Form.size [(false, m)] → Audit.Tab IsP x.val m fun j => (MoulinMajority.unpack [(false, m)] (bytes e.val) j).1)
    u.val (held.val.take p)) _ _ _ _ (by simp) (by rw [hv]; exact .nil) ?_ ?_
  · intro p it it' u hp e I
    have hp : p.val < held.val.length := by simpa using hp
    have l := I.length_eq
    have := held.property
    simp only [List.length_take] at l
    simp only [Std.uncurry, exchange_packed_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw'⟩
    refine spec_bind (read_any hw _ (by rw [Audit.deref_val, hw']; exact h _ (List.getElem_mem _))) fun x hx => ?_
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu', List.take_add_one, List.getElem?_eq_getElem hp]
    exact List.rel_append I (.cons (by simpa only [Audit.deref_val, hw'] using hx) .nil)
  · intro it it' u e I
    simp only [Std.uncurry, exchange_packed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
end Refine.MoulinMajorityFull.PackedRun
