import Refine.MoulinMajorityFull.Proof.MixerPal
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedDealRunDefs
import Refine.MoulinMajorityFull.Proof.PackedDealRunGot2
import Refine.MoulinMajorityFull.Proof.PackedDealRunRows
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
open Common MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
theorem pairs_clone (v : alloc.vec.Vec (Array Usize 2#usize)) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize core.clone.CloneUsize) v = ok v := by
  have ha : ∀ a : Array Usize 2#usize, (core.clone.CloneArray 2#usize core.clone.CloneUsize).clone a = ok a := fun a => by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize a fun _ _ => rfl)
    exact e
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 2#usize core.clone.CloneUsize).clone)
    (s := v.slice) fun x _ => ha x)
  simp [alloc.vec.CloneVec.clone, e, ← h]

omit X in
theorem layout_points_absent {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {lay : packed.sums.Layout}
    {ds ss : List ℕ} {dg wd ct : ℕ} (h : SumsIs lay ds ss dg wd ct) (seat : U8) (hs : seat.val ∉ ss) (own streams sums : Slice F) :
    lay.points I seat own streams sums ⦃ v => Goods L v.val ∧ v.val.length = ct ∧ ∀ n < ct, (v.val.map L.val).getD n 0 = 0 ⦄ := by
  unfold packed.sums.Layout.points
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  simp only [ez, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ z lay.count (L.clone z) as ⟨v, ev, hvl⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step with sums_has_spec (alloc.vec.Vec.deref lay.parties) seat as ⟨b, hb⟩
  have hb' : b = false := by
    rw [hb]; simp only [decide_eq_false_iff_not]
    intro hm; apply hs; rw [← h.parties]; exact List.mem_map_of_mem (by simpa [alloc.vec.Vec.deref] using hm)
  subst hb'
  simp only [Bool.false_eq_true, if_false, spec_ok]
  have hvr : v.val = List.replicate lay.count.val z := by simpa using ev
  refine ⟨fun y hy => by rw [hvr] at hy; rw [List.eq_of_mem_replicate hy]; exact hz1, by rw [hvr, List.length_replicate, h.count],
    fun n hn => ?_⟩
  rw [hvr, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by rw [h.count]; exact hn)]
  exact hz2

theorem layout_points_guard {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (hw64 : System.Platform.numBits = 64)
    (L : Laws I m) {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ} (h : SumsIs lay ds ss dg wd ct)
    (hf : Fits ds ss wd ct) (hm : Distinct m ds) (hdg : dg ≤ 255) (seat : U8) (own streams sums : Slice F)
    (ho : ∀ x ∈ own.val, L.good x) (hs : ∀ x ∈ streams.val, L.good x) (hu : ∀ x ∈ sums.val, L.good x)
    (hol : seat.val ∈ ss → dealingsN wd ct ≤ own.val.length)
    (hsl : seat.val ∈ ss → dealingsN wd ct * (ds.length - 1) ≤ streams.val.length)
    (hul : seat.val ∈ ss → ((openD ss dg (dealingsN wd ct) seat.val).map (servedN wd ct)).sum ≤ sums.val.length)
    (hw : 0 < wd) (hc0 : 0 < ct) :
    lay.points I seat own streams sums ⦃ v =>
      let D := dealingsN wd ct; let j := seat.val
      let held : ℕ → ℕ → ZMod m := fun i g => if ds.getD i 0 = j then (own.val.map L.val).getD g 0 else
        (streams.val.map L.val).getD (D * (if i < ds.idxOf j then i else i - 1) + g) 0
      let before : ℕ → ℕ := fun g => (((openD ss dg D j).filter (· < g)).map (servedN wd ct)).sum
      (∀ x ∈ v.val, L.good x) ∧ v.val.length = ct ∧
      ∀ n < ct, (v.val.map L.val).getD n 0 = if j ∈ ss then
        (∑ i ∈ range ds.length, ((ds.getD i 0 : ZMod m) ^ (n % wd)) * held i (n / wd)) +
          (if n / wd ∈ openD ss dg D j then (sums.val.map L.val).getD (before (n / wd) + n % wd) 0 else 0)
        else 0 ⦄ := by
  by_cases hin : seat.val ∈ ss
  · exact layout_points_spec hw64 L h hf hm hdg seat own streams sums ho hs hu (hol hin) (hsl hin) (hul hin) hw hc0
  · refine spec_mono (layout_points_absent L h seat hin own streams sums) ?_
    rintro v ⟨v1, v2, v3⟩
    exact ⟨v1, v2, fun n hn => by rw [v3 n hn, if_neg hin]⟩

theorem streams_guard {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (hm : m = Moulin.P ∨ m = q)
    (ht : Ok t) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (htt : H.l.task = t) (hr64 : ∀ j ∈ t.partners H.l.party, (H.runs j).length = 64)
    (b : Bool) {label : Str} {w : String} (hw : Spells label w) (nm : Slice U8)
    (hname : Rust.bytes nm.val = text (if b then "kept" else "plain")) (from_s : alloc.vec.Vec (Array Usize 2#usize))
    (hfs : from_s.val.map pairOf = pairsN 0 (placesOf t (rowSide false)).2 x.place.val false)
    (D : Usize) (hD : D.val ≤ 2 ^ 21) (hbig : D.val * from_s.val.length ≤ Usize.max)
    (hU : ∀ j ∈ othersS t false H.l.party, (runStream t H.runs H.l.party w j H.l.party (dealMore b (m == q))).Unspent' m 0 D.val)
    (P : Prop) [Decidable P] :
    packed.deal.streams I x label nm (alloc.vec.Vec.deref (if P then from_s else alloc.vec.Vec.new (Array Usize 2#usize))) D ⦃ r =>
      Goods L r.val ∧ (P → r.val.length = D.val * (othersS t false H.l.party).length ∧
        ∀ o (ho : o < (othersS t false H.l.party).length), ∀ g < D.val, (r.val.map L.val).getD (D.val * o + g) 0 =
          ((runStream t H.runs H.l.party w (othersS t false H.l.party)[o] H.l.party (dealMore b (m == q))).draw m g : ZMod m)) ⦄ := by
  by_cases hP : P
  · simp only [hP, if_true]
    refine spec_mono (rows_spec L hm ht f hx hl hn htt hr64 b false false hw nm hname (alloc.vec.Vec.deref from_s)
      (by simpa [alloc.vec.Vec.deref] using hfs) D hD (by simpa [alloc.vec.Vec.deref] using hbig)
      (fun j hj => by simpa using hU j hj)) ?_
    rintro r ⟨r1, r2, r3⟩
    exact ⟨r2, fun _ => ⟨r1, fun o ho g hg => by
      have := r3 o ho g hg; simp only [Bool.false_eq_true, if_false] at this; exact this⟩⟩
  · simp only [hP, if_false]
    have hnil : (alloc.vec.Vec.deref (alloc.vec.Vec.new (Array Usize 2#usize))).val = [] := by rfl
    refine spec_mono (pk_streams_spec L hm f hx hl hn hw nm hname (alloc.vec.Vec.deref (alloc.vec.Vec.new (Array Usize 2#usize)))
      (fun a ha => by rw [hnil] at ha; exact (List.not_mem_nil ha).elim) D hD (by rw [hnil, List.length_nil, Nat.mul_zero]; exact Nat.zero_le _)
      (fun k hk => by rw [hnil] at hk; exact (Nat.not_lt_zero k hk).elim)) ?_
    rintro r ⟨-, r2, -⟩
    exact ⟨r2, fun h => h.elim⟩

omit X in
theorem coverCount_bounds (ht : Ok t) : 0 < coverCount t ∧ coverCount t ≤ 2 ^ 26 := by
  have hb := bounds ht
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.1
  have hB0 : 0 < polysPerVector t := by
    show 0 < 11 * polysPerUnit t * t.attempts
    have := hb.2.2.2.2.2.2.1; have := hb.2.2.2.2.2.2.2.2.2.1; positivity
  have hm := mixing_le ht
  have htd := tied_le ht
  have hT := hb.2.2.2.2.2.2.2.2.2.2.2
  have hw : Packed.width t * (mixing t + tied t) ≤ 128 * (128 * 352 + 2 ^ 16) := Nat.mul_le_mul hb.2.1 (by omega)
  unfold coverCount; rw [start_twelve]
  constructor <;> omega

omit X in
theorem poly_keys {i : Party G} {o o' : PartyState G} (hk : o.streams = o'.streams) (b : Bool) (x g : ℕ) :
    Packed.poly t i o b x g = Packed.poly t i o' b x g := by unfold Packed.poly; rw [hk]
omit X in
theorem cover_keys {i : Party G} {o o' : PartyState G} (hk : o.streams = o'.streams) : Packed.cover t i o i = Packed.cover t i o' i := by
  have htie : ∀ g s, tie t i o g s = tie t i o' g s := by intro g s; unfold tie; simp only [poly_keys hk]
  unfold Packed.cover; simp only [htie, hk]

omit X in
theorem made_own {i : Party G} {o o' : PartyState G} (hk : o.streams = o'.streams) (ht : Ok t) (L : List field.Fp) (b : Bool)
    (hL : L.map fpOf = (List.range (dealingsN (Packed.width t) (count t b).1)).map
      (fun g => (Packed.poly t i o' b (dealOwnAt t i b) g).1)) (hib : i ∈ holders t b) :
    ∀ g < ceilDiv (count t b).1 (Packed.width t), (L.map fpLaws.val).getD g 0 = (Packed.poly t i o b (G.point i) g).1 := by
  intro g hg
  show (L.map fpOf).getD g 0 = _
  rw [hL, dealingsN_pos (bounds ht).1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg, poly_keys hk]
  simp [dealOwnAt, hib]

omit X in
theorem got_len_sum (ht : Ok t) {i : Party G} (b q : Bool) (c : ℕ) (hib : i ∈ holders t b) :
    (gotAt t i 2 (b, q, c)).length = ((openD ((holders t b).map G.point) (degree t b) (ceilDiv c (Packed.width t))
      (G.point i)).map (servedN (Packed.width t) c)).sum := by
  rw [gotAt_blocks ht b q c hib, List.length_flatMap]; simp

omit X in
theorem from_len_le (ht : Ok t) (me : ℕ) (p : List (Array Usize 2#usize))
    (hp : p.map pairOf = pairsN (placesOf t Side.Old).1 (placesOf t Side.Old).2 me false) : p.length ≤ 128 := by
  have := congrArg List.length hp; simp only [List.length_map, pairsN] at this
  rw [this]; exact (List.length_filter_le _ _).trans (by simp [placesOf, Task.partyList]; exact (bounds ht).2.2.1)
end Refine.MoulinMajorityFull.Packed
