import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundMisc
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundMsg
import Refine.MoulinMajorityFull.Proof.PackedCoverGame
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinator
import Refine.MoulinMajorityFull.Proof.PackedGivenGave
open Common Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {fl : wire.Field}
variable {M M' : Round G} {b : Board G} {p : ByteBlame.Parts G} {d : Bytes} {k m : ℕ}

theorem decodes_iff {x : packed.deal.Decoded} {B} : Decodes x t B ↔ DecodedIs x t B :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
theorem shown_small (ok : Ok t) (h3 : 3 ≤ m) (h11 : m ≤ 11) : openedIn t m ≤ 2 ^ 21 ∧ t.slots * openedIn t m ≤ 2 ^ 22 := by
  obtain ⟨h1, -, -, -, h2, -⟩ := (Packed.sizes G t ok).counts
  have : openedIn t m ≤ (Packed.count t false).1 := by
    rw [show (Packed.count t false).1 = Packed.rest t false + start t 11 + 24 from rfl, start_11]
    interval_cases m <;> simp <;> omega
  have := Nat.mul_le_mul_left t.slots this
  omega
theorem lens_sum {r l} (s : Shows t r m l) : (lensOf l).sum = openedIn t m := by
  have := congrArg List.length s.flat
  simpa [Packed.opensIn, lensOf, List.length_flatMap] using this
theorem find_packed (w : Msg b t j d p) (hk : b.fields[k]? = some (.packed m))
    (once : ∀ (k' : ℕ) m', b.fields[k']? = some (.packed m') → k' = k) : p.find? (·.1 matches .packed _) = some (.packed m, piece p k) := by
  have lt : k < p.length := w.length ▸ (List.getElem?_eq_some_iff.1 hk).1
  have e (a) (h : a < p.length) : b.fields[a]? = some p[a].1 := by rw [← w.fields, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
  refine List.find?_eq_some_iff_getElem.2 ⟨rfl, k, lt, Prod.ext (Option.some.inj ((e k lt).symm.trans hk)) (by simp [piece, lt]), fun a ha => ?_⟩
  have := e a (by omega)
  cases u : p[a].1 <;> first | rfl | (rw [u] at this; have := once a _ this; omega)
theorem told_nodup (i : Party G) (x : Bool × Bool × ℕ) : (MoulinMajority.toldAt t i x).Nodup := by
  unfold MoulinMajority.toldAt
  refine List.nodup_flatMap.2 ⟨fun j _ => (List.nodup_range.filter _).map fun a b e => (Prod.mk.inj e).2, ?_⟩
  refine (Finset.sort_nodup _ _).imp fun {a b} ne => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨_, -, rfl⟩ ⟨_, -, e⟩; exact ne (Prod.mk.inj e).1.symm
theorem pack_congr {x : Bool × ℕ} {v w : Vals} (h : ∀ e < x.2, (if x.1 then (v e).2 = (w e).2 else (v e).1 = (w e).1)) : MoulinMajority.pack [x] v = MoulinMajority.pack [x] w := by
  rw [Bits.pack_one, Bits.pack_one]
  congr 1
  refine List.map_congr_left fun e m => ?_
  have := h e (List.mem_range.1 m)
  split_ifs at this ⊢ <;> rw [this]
theorem unpack_half (x : Bool × ℕ) (y : Bytes) (e : ℕ) : if x.1 then (MoulinMajority.unpack [x] y e).1 = 0 else (MoulinMajority.unpack [x] y e).2 = 0 := by
  obtain ⟨a, n⟩ := x
  cases a <;> simp only [MoulinMajority.unpack, cat, span] <;> split_ifs <;> simp_all
theorem entry_body {q : List Bytes} (fd : p.find? (·.1 matches .packed _) = some (.packed 2, q))
    (w : List.Forall₂ Fills ((packing t j 2 {}).map fun x => ([x.1], 0)) q) : entryBytes t j (p.body t j) = q.flatten := by
  simp only [packing, vectors, ne_eq, not_true, if_false, if_true, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at w
  obtain ⟨y0, y1, y2, y3, rfl, w0, w1, w2, w3⟩ : ∃ y0 y1 y2 y3, q = [y0, y1, y2, y3] ∧ Fills _ y0 ∧ Fills _ y1 ∧ Fills _ y2 ∧ Fills _ y3 := by
    cases w with | cons a w => cases w with | cons b w => cases w with | cons c w => cases w with | cons d w => cases w; exact ⟨_, _, _, _, rfl, a, b, c, d⟩
  unfold Parts.body
  erw [fd]
  simp only [entryBytes, packing, vectors, ne_eq, not_true, if_false, if_true, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, List.getD_cons_succ, List.getD_cons_zero]
  have idx (x : Bool × Bool × ℕ) (e) (h : e < (MoulinMajority.toldAt t j x).length) : (MoulinMajority.toldAt t j x).idxOf (MoulinMajority.toldAt t j x)[e] = e := (told_nodup j x).idxOf_getElem e h
  congr 1
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, congrArg (· :: []) (repack w3).symm⟩⟩⟩
  · refine (pack_congr fun e h => ?_).trans (repack w0).symm
    simp [List.getElem?_eq_getElem h, idx _ e h]
  · refine (pack_congr fun e h => ?_).trans (repack w1).symm
    have := unpack_half (true, (MoulinMajority.toldAt t j (true, true, (Packed.count t true).2)).length) y2
    simp only [if_true] at this
    simp [List.getElem?_eq_getElem h, idx _ e h, apply_ite Prod.fst, this]
  · refine (pack_congr fun e h => ?_).trans (repack w2).symm
    have := unpack_half (false, (MoulinMajority.toldAt t j (true, false, gives t true 2)).length) y1
    simp only [Bool.false_eq_true, if_false] at this
    simp [List.getElem?_eq_getElem h, idx _ e h, apply_ite Prod.snd, this]
theorem shown_body {q : List Bytes} (fd : p.find? (·.1 matches .packed _) = some (.packed m, q)) (two : m ≠ 2) :
    (p.body t j).covered = MoulinMajority.unpack [(false, openedIn t m)] (q.headD []) := by
  unfold Parts.body
  erw [fd]
  split
  · rename_i e; cases e; exact (two rfl).elim
  · rename_i e; cases e; rfl
  · rename_i e; exact (e _ _ rfl).elim
variable [X : MoulinMajority.Rust.Ext]
theorem gives_is (ok : Ok t) {s g} (hs : ShapeIs s t) (e : packed.given.Gives.new s = .ok g) : GivesIs g t := by
  have := gives_new_spec ok hs; rw [e] at this; exact (spec_ok g).1 this
theorem new_packed (h : QuorumFits c t) (e : Stands t b.n b.summed fl (.packed m)) (tb : Tabled t b.covers fl (.packed m)) (mem : .packed m ∈ b.fields)
    (own : alloc.vec.Vec U8) (w : m ≠ 2 → bytes own.val = b.sums) (s : Usize) : Gathered.new fl own s ⦃ g => GatheredIs t (.new t b) k g (.packed m) ⦄ := by
  obtain ⟨z, m2, m11⟩ := e.formal
  have ok := Out.packed_ok h z
  have none' (j) : (Round.new t b).got j = none := rfl
  unfold Gathered.new
  rw [route_of e.is, bind_tc_ok]
  have tb := tb.2
  by_cases two : m = 2
  · subst two
    obtain ⟨x, ex, dx⟩ := tb
    simp only [routeFor, if_true, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show fl.packing.val.deals = some x from ex]
    refine spec_bind (decoded_room_spec h.wide ok dx) fun y hy => (spec_ok _).2 ⟨y, rfl, ?_⟩
    simpa only [none', Option.map_none] using decodes_iff.2 hy
  rw [if_neg two] at tb
  obtain ⟨-, ⟨g, eg, sh, hs, en⟩, r, sw, -⟩ := tb
  have gi := gives_is ok hs en
  have sm := shown_small ok (by omega) m11
  have big := usize_wide h.wide
  simp only [routeFor, if_neg two, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show fl.packing.val.gives = some g from eg, GatheredIs]
  refine spec_bind (unread_spec gi.shape (by omega) _ (by rw [Plan.deref_val, lens_sum sw]; omega)) fun v ⟨a, u⟩ => (spec_ok _).2 ⟨v, own, rfl, w two, u, ?_⟩
  rw [a, Plan.deref_val, lens_sum sw]
  refine (List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩).symm
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  simp [through, Round.m, none', Parts.body]
theorem take_packed (h : QuorumFits c t) (e : Stands t M.b.n M.b.summed fl (.packed m)) (tb : Tabled t M.b.covers fl (.packed m)) (u : Gets M M' j p)
    {pl} (hp : At t pl j) (w : Msg M.b t j d p) (hk : M.b.fields[k]? = some (.packed m))
    (once : ∀ (k' : ℕ) m', M.b.fields[k']? = some (.packed m') → k' = k) {g} (hg : GatheredIs t M k g (.packed m)) (y : Slice U8)
    (hy : bytes y.val = (piece p k).flatten) : Gathered.take g fl pl y ⦃ g' => GatheredIs t M' k g' (.packed m) ⦄ := by
  obtain ⟨z, m2, m11⟩ := e.formal
  have ok := Out.packed_ok h z
  have fd := find_packed w hk once
  have fill := w.at hk
  rw [form_on (f := .packed m) (at_mem hp)] at fill
  obtain ⟨lt, ej⟩ := List.getElem?_eq_some_iff.1 hp
  have tb := tb.2
  by_cases two : m = 2
  · subst two
    obtain ⟨x, ex, dx⟩ := tb
    obtain ⟨D, rfl, hD⟩ := hg
    simp only [Gathered.take, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show fl.packing.val.deals = some x from ex]
    refine spec_bind (decode_entry_spec h.wide ok dx (decodes_iff.1 hD) pl lt (p.body t j) y (by rw [ej, hy, entry_body fd fill])) fun D' hD' =>
      (spec_ok _).2 ⟨D', rfl, decodes_iff.2 ?_⟩
    convert hD' using 1
    funext i
    rw [u.got, ej]
    by_cases a : i = j
    · subst a; simp
    · simp [a]
  rw [if_neg two] at tb
  obtain ⟨-, ⟨g', eg, sh, hs, en⟩, -⟩ := tb
  have gi := gives_is ok hs en
  have sm := shown_small ok (by omega) m11
  simp only [GatheredIs, if_neg two] at hg ⊢
  obtain ⟨v, own, rfl, eo, fo, ev⟩ := hg
  have vl : v.val.length = t.slots * openedIn t m := by simpa using congrArg List.length ev
  obtain ⟨y0, ey, f0⟩ : ∃ y0, piece p k = [y0] ∧ Fills ([(false, openedIn t m)], 0) y0 := by
    simp only [onForm, packing, ne_eq, two, not_false_eq_true, if_true, List.map_cons, List.map_nil] at fill
    generalize piece p k = q at fill; cases fill with | cons a b => cases b; exact ⟨_, rfl, a⟩
  simp only [Gathered.take, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show fl.packing.val.gives = some g' from eg,
    packed.given.Gives.impl.shape, packed.shape.Shape.impl.k, alloc.vec.Vec.deref_mut, Std.lift, uncurry_apply_pair]
  have ek := gi.shape.k
  step as ⟨cnt, ec⟩
  have ec : cnt.val = openedIn t m := by rw [ec, ek]; simp [vl, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero z)]
  have ol : t.parties.card = t.partyList.length := (Finset.length_sort _).symm
  refine spec_bind (fold_entry_spec ok gi cnt pl (by omega) y (MoulinMajority.unpack [(false, openedIn t m)] y0) (by rw [hy, ey, ec]; simpa using repack f0)
    (by omega) v.slice fo (by rw [ec, Nat.mul_comm]; exact vl)) fun r ⟨a, b⟩ => (spec_ok _).2 ⟨_, own, rfl, u.b ▸ eo, a, b.trans ?_⟩
  show List.map _ (List.range v.val.length) = _
  rw [vl]
  refine List.map_congr_left fun x hx => ?_
  have hx := List.mem_range.1 hx
  rw [show (v.slice.val.map fpOf) = v.val.map fpOf from rfl, ev, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range,
    lagrL_sPts ok, List.getD_eq_getElem _ _ (by simpa [holders, ol] using lt), List.getElem_map]
  have hj : j ∈ t.parties := mem_olds.1 (at_mem hp)
  have e1 : (holders t false)[pl.val]'(by simpa [holders, ol] using lt) = j := ej
  rw [e1, through, through, ← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj, u.new, Function.update_self, shown_body fd two, ey, u.old,
    Finset.sum_congr (s₁ := t.parties.erase j) (f := fun i => MoulinMajority.weight G.point t.parties i (slotAt (x % t.slots)) • ((Function.update M.m j p i).body t i).covered) rfl
      fun i m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m)]]
  simp [Parts.body]; ring
end Refine.MoulinMajorityFull.Coordinator.Cf
