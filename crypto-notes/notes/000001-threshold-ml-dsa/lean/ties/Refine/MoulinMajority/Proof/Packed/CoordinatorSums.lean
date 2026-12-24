import Refine.MoulinMajority.Proof.Deal.Points
import Refine.MoulinMajority.Proof.Packed.CoordinatorRead
import Refine.MoulinMajority.Proof.Packed.CoordinatorShare
open Common Refine.Moulin.Coordinator MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Check MoulinMajority.Packed
/-! # The coordinator sums the entries of the deal -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
open MoulinMajority.Check (le_per_mul)
open Refine.Moulin.Audit (Tab Is IsP IsQ IsZ tab_slice tab_vec tab_iff tab_p tab_q)
open Refine.Moulin.Coordinator (CutsAre MsgIs Parted entryOf formK)
variable {G : Setup} {t : MoulinMajority.Task G} {y : packed.layout.Layout} {l : Link G} {cuts : Slice wire.Cut} {m : Party G → ByteBlame.Parts G}
  {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)} {g : group.Group}

/-- The forms of party j's entry in the deal's field, and the pieces of that field in a message. -/
def formsOf (t : MoulinMajority.Task G) (j : Party G) : Form := (packing t j 2 {}).map (·.1)
def firstOf (p : ByteBlame.Parts G) : List Bytes := p[0]?.elim [] (·.2)
theorem coordinator_told_spec (S : Side L h) (hy : LayoutIs y t) (ht : l.task = t) (h0 : l.attempts = 0) (hl : l.n = 1) (ok : RoundOk l) (hm : CutsAre l cuts.val m)
    {forms : Slice (alloc.vec.Vec pack.Vector)} (hf : List.Forall₂ (fun e j => ShapesAre e.val (entryShape l.task l.n j (.packed 2))) forms.val (partyList l.task))
    (v : Usize) {cnt : Party G → ℕ} (hv : ∀ j, (formsOf t j)[v.val]? = some (h, cnt j)) :
    packed.desk.told I forms v cuts ⦃ r => List.Forall₂ (fun (w : alloc.vec.Vec F) j =>
      HoldsIn L h w.val (cnt j) (MoulinMajority.unpack [(h, cnt j)] ((firstOf (m j)).getD v.val []))) r.val t.partyList ⦄ := by
  have Fa := hy.facts; have mx := hy.max; have se := parties_eq Fa
  obtain ⟨f1, f2⟩ := packed_field Fa ht h0 (n := 2) (by omega) (by omega)
  simp only [show (2 : ℕ) ≠ 7 by decide, if_false] at f1 f2
  have lc : cuts.len.val = t.partyList.length := by simp [hm.length, ht, se]
  have lo : t.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact Fa.old128
  have lf : forms.val.length = t.partyList.length := by rw [hf.length_eq, ht, se]
  unfold packed.desk.told packed.desk.told_loop
  refine index_loop _ (fun p (r : alloc.vec.Vec (alloc.vec.Vec F)) => List.Forall₂ (fun (w : alloc.vec.Vec F) j =>
    HoldsIn L h w.val (cnt j) (MoulinMajority.unpack [(h, cnt j)] ((firstOf (m j)).getD v.val []))) r.val (t.partyList.take p)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro i it it' r hi e J
    rw [lc] at hi
    simp only [packed.desk.told_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    have hw : ShapesAre w.val ((formsOf t t.partyList[i.val]).map .inl) := by
      have := (List.forall₂_iff_get.1 hf).2 i.val (by omega) (by rwa [ht, se])
      simpa only [List.get_eq_getElem, ← ew, ht, se, entryShape, formsOf, List.map_map, Function.comp_def] using this
    set j := t.partyList[i.val]
    have sm : shapeSize ((formsOf t j).map .inl) ≤ 2 ^ 32 := by
      have := (ok.small _ (List.mem_of_getElem? f1) j).2.1
      simpa only [ht, entryShape, formsOf, List.map_map, Function.comp_def] using this
    have sz (M : Form) : shapeSize (M.map .inl) = (M.map fun x => Form.size [x]).sum := by simp [shapeSize, Function.comp_def]
    obtain ⟨lv, ev⟩ := List.getElem?_eq_some_iff.1 (hv j)
    have lw : w.val.length = (formsOf t j).length := by simpa using hw.length_eq
    have split : (((formsOf t j).map fun x => Form.size [x]).take v.val).sum + Form.size [(h, cnt j)] ≤ 2 ^ 32 := by
      rw [← ev, ← List.getElem_map (fun x => Form.size [x]) (h := by simpa using lv), ← List.sum_take_succ]
      exact ((List.take_sublist _ _).sum_le_sum (by simp)).trans (sz _ ▸ sm)
    refine spec_bind (Pts.vec_to w v (by omega)) fun s es => spec_bind (ShapesAre.len_spec (s := ((formsOf t j).take v.val).map .inl)
      (by rw [es, List.map_take]; exact List.forall₂_take _ hw) (by rw [sz, List.map_take]; omega)) fun st est => ?_
    rw [sz, List.map_take] at est
    refine spec_bind (cut_at hm i (by rwa [ht, se])) fun c hc => ?_
    simp only [ht, se] at hc
    obtain ⟨z, e1, -, e3⟩ := find_packed hc.1 f1 f2
    rw [formK_packed Fa ht (good_olds.2 (List.getElem_mem hi))] at e3
    have lz : z.map List.length = (formsOf t j).map fun x => Form.size [x] := by
      rw [formsOf, List.map_map]
      rw [List.forall₂_map_left_iff, List.forall₂_iff_get] at e3
      exact List.ext_getElem (by rw [List.length_map, List.length_map]; exact e3.1.symm) fun k h1 h2 => by
        simpa using (e3.2 k (by simpa using h2) (by simpa using h1)).length
    refine spec_bind (hc.entry_spec (List.getElem?_eq_some_iff.1 f1).1 rfl) fun s1 es1 => ?_
    simp only [entryOf, e1, Option.elim, entryPart, isTagged, Bool.false_eq_true, if_false] at es1
    step as ⟨w2, ew2⟩
    obtain rfl : w = w2 := ew.trans ew2.symm
    step as ⟨v3, ev3⟩
    have fv : FormIs v3 (h, cnt j) := by
      have := (List.forall₂_iff_get.1 hw).2 v.val (by omega) (by simpa using lv)
      simpa only [List.get_eq_getElem, ← ev3, List.getElem_map, ev, ShapeIs] using this
    refine spec_bind (Bits.form_len_spec fv (by omega)) fun i1 e1' => ?_
    step as ⟨i2, e2⟩
    have l1 : s1.val.length = ((formsOf t j).map fun x => Form.size [x]).sum := by rw [← bytes_length, es1, List.length_flatten, lz]
    have le : i2.val ≤ s1.val.length := by
      rw [l1, e2, est, e1', ← ev, ← List.getElem_map (fun x => Form.size [x]) (h := by simpa using lv), ← List.sum_take_succ]
      exact (List.take_sublist _ _).sum_le_sum (by simp)
    step as ⟨s2, es2, ls2⟩
    have b2 : bytes s2.val = (firstOf (m j)).getD v.val [] := by
      rw [firstOf, e1, Option.elim, ← sliceAt_flatten, sliceAt, lz, ← es1, ← est, es2, List.slice, bytes_take, bytes_drop,
        List.getD_eq_getElem _ _ (by simpa using lv), List.getElem_map, ev, ← e1']
      congr 1; omega
    have l2 : s2.val.length = Form.size [(h, cnt j)] := by scalar_tac
    refine spec_bind (S.read_spec s2 l2 (by omega)) fun u hu => spec_bind (alloc.vec.Vec.push_spec r u (by rw [J.length_eq]; simp; omega)) fun r' er =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [er, List.take_succ_eq_append_getElem hi]
    exact List.rel_append J (.cons (b2 ▸ hu) .nil)
  · intro it it' r e J
    simp only [packed.desk.told_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lc] using J⟩

/-- The count of entries that dealer i tells for the first p parties of the side. -/
def before (t : MoulinMajority.Task G) (x : Bool × Bool × ℕ) (p : ℕ) (i : Party G) : ℕ := (((holders t x.1).take p).flatMap fun j =>
  ((List.range (ceilDiv x.2.2 (Packed.width t))).filter (j ∈ toldParties t x.1 i ·)).map (j, ·)).length
theorem mem_toldAt {x : Bool × Bool × ℕ} {i j : Party G} {c : ℕ} (hj : j ∈ holders t x.1) :
    (j, c) ∈ toldAt t i x ↔ c < ceilDiv x.2.2 (Packed.width t) ∧ j ∈ toldParties t x.1 i c := by simp [toldAt, hj]
theorem idxOf_toldAt {x : Bool × Bool × ℕ} {i : Party G} {p c : ℕ} (hp : p < (holders t x.1).length) (hc : (((holders t x.1)[p]), c) ∈ toldAt t i x) :
    (toldAt t i x).idxOf ((holders t x.1)[p], c) = before t x p i +
      ((List.range (ceilDiv x.2.2 (Packed.width t))).filter ((holders t x.1)[p] ∈ toldParties t x.1 i ·)).idxOf c := by
  have hc := (mem_toldAt (List.getElem_mem hp)).1 hc
  generalize hj : (holders t x.1)[p] = j at *
  have e : holders t x.1 = (holders t x.1).take p ++ j :: (holders t x.1).drop (p + 1) := by
    rw [← hj, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  rw [toldAt, e, List.flatMap_append, List.flatMap_cons, List.idxOf_append_of_notMem fun a => ?_, List.idxOf_append_of_mem (by simp [hc]), before]
  · congr 1
    generalize (List.range (ceilDiv x.2.2 (Packed.width t))).filter (j ∈ toldParties t x.1 i ·) = q
    induction q with
    | nil => rfl
    | cons a q ih =>
      rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]; by_cases e : a = c
      · subst e; simp
      · rw [beq_false_of_ne e, beq_false_of_ne fun z => e (Prod.ext_iff.1 z).2]
  · simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at a
    obtain ⟨_, a, _, -, rfl, -⟩ := a
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem a
    rw [List.getElem_take, ← hj, (Packed.seats_nodup x.1).getElem_inj_iff] at e; simp at hk; omega
theorem before_succ {x : Bool × Bool × ℕ} {i : Party G} {p : ℕ} (hp : p < (holders t x.1).length) : before t x (p + 1) i = before t x p i +
    ((List.range (ceilDiv x.2.2 (Packed.width t))).filter ((holders t x.1)[p] ∈ toldParties t x.1 i ·)).length := by
  rw [before, List.take_succ_eq_append_getElem hp, List.flatMap_append, List.length_append, List.flatMap_singleton, List.length_map]; rfl
def onParties (ls : List (Party G)) (f : Party G → ℕ) (k : ℕ) : ℕ := ls[k]?.elim 0 f
abbrev IsN (a : Usize) (n : ℕ) : Prop := a.val = n
set_option maxHeartbeats 800000 in
/-- The sums for the party at position p of the side of vector x. -/
theorem sums_for_spec [Fact (modulus h).Prime] (hy : LayoutIs y t) (hg : GroupIs g t) (v p : Usize) (hv : v.val < 3) {b : Bool} {N : ℕ}
    (hx : vecOf t 2 v.val = (b, h, N)) (hb : b = decide (v.val ≠ 0)) (hN : N ≤ 2 ^ 22) (hc : (nats y.counts.val)[v.val]? = some N)
    (hp : p.val < (holders t b).length) {told : Slice (alloc.vec.Vec F)} {U : Party G → Vals}
    (ht : List.Forall₂ (fun (w : alloc.vec.Vec F) j => HoldsIn L h w.val (toldAt t j (b, h, N)).length (U j)) told.val t.partyList)
    {next : Slice Usize} (hn : Moulin.Audit.Tab IsN next.val t.partyList.length (onParties t.partyList (before t (b, h, N) p.val))) {D : Party G → Party G → Vals}
    (hD : ∀ i ∈ t.partyList, ∀ j c, half h (D i j c) = if (j, c) ∈ toldAt t i (b, h, N) then half h (U i ((toldAt t i (b, h, N)).idxOf (j, c))) else 0) :
    packed.desk.sums_for I g y v p told next ⦃ r => let j := (holders t b)[p.val]
      HoldsIn L h r.1.val (gotAt t j 2 (b, h, N)).length (fun e => outputs t (fun i => D i j) ((gotAt t j 2 (b, h, N)).getD e 0)) ∧
      Moulin.Audit.Tab IsN r.2.val t.partyList.length (onParties t.partyList (before t (b, h, N) (p.val + 1))) ⦄ := by
  unfold packed.desk.sums_for
  have Fa := hy.facts; have mx := hy.max; have se := parties_eq Fa; have w1 := Fa.width_le; have ew := hy.width
  obtain ⟨-, f2⟩ := side_facts Fa b
  have lo : t.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact Fa.old128
  have lt : told.val.length = t.partyList.length := ht.length_eq
  refine spec_bind (hy.side_spec hg v) ?_
  rintro ⟨side, op⟩ ⟨es, eo⟩
  dsimp only at es eo
  rw [← hb] at es eo
  have ls : side.len.val = (holders t b).length := by simpa [placesOf] using congrArg List.length es
  set j := (holders t b)[p.val]
  have hj : j ∈ holders t b := List.getElem_mem hp
  have pj : pos t b j = p.val := (Packed.seats_nodup b).idxOf_getElem _ hp
  refine spec_bind (Pₘ := fun i => i.val = N) ?_ fun i ei => ?_
  · step as ⟨i, ei⟩
    simpa [nats, ei, List.getElem?_eq_getElem (show v.val < y.counts.val.length by simpa using hv)] using hc
  refine spec_bind (core.num.Usize.div_ceil_spec i y.width (by omega)) fun k ek => ?_
  replace ek : k.val = ceilDiv N (Packed.width t) := by rw [ek, ei, ew]; rfl
  have kN : k.val ≤ N := ek ▸ per_le_self _ _ w1.1
  set E := (List.range (ceilDiv N (Packed.width t))).filter (j ∈ openParties t b ·)
  refine spec_bind (?_ : _ ⦃ (d : alloc.vec.Vec Usize) => nats d.val = E ⦄) fun d ed => ?_
  · unfold packed.desk.sums_for_loop0
    refine index_loop _ (fun q (d : alloc.vec.Vec Usize) => nats d.val = (List.range q).filter (j ∈ openParties t b ·)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro c it it' d hc e J
      have ld : d.val.length ≤ c.val := by
        have := congrArg List.length J; simp only [nats, List.length_map] at this; exact this ▸ (List.length_filter_le ..).trans (by simp)
      simp only [packed.desk.sums_for_loop0.body, e, bind_tc_ok]
      refine spec_bind (rank_spec p c side.len (by omega) (by omega)) fun r er => ?_
      have := mem_opened t hj c.val
      rw [pj, ← ls, ← er, ← eo] at this
      split
      · refine spec_bind (alloc.vec.Vec.push_spec d c (by omega)) fun d' e' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [e', List.range_succ, List.filter_append, ← J]; simp [nats, this.2 ‹_›]
      · exact (spec_ok _).2 ⟨_, rfl, by rw [J, List.range_succ, List.filter_append]; simp [mt this.1 ‹_›]⟩
    · intro it it' d e J
      simp only [packed.desk.sums_for_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [J, ek]⟩
  have ld : d.len.val = E.length := by simpa [nats] using congrArg List.length ed
  have lE : E.length ≤ 2 ^ 22 := (List.length_filter_le ..).trans (by simp; omega)
  have big : E.length * t.partyList.length ≤ 2 ^ 22 * 128 := Nat.mul_le_mul lE lo
  have nE : E.Nodup := List.nodup_range.filter _
  refine spec_bind (Usize.mul_spec (x := told.len) (y := d.len) (by simp only [Slice.len_val, lt, ld]; rw [Nat.mul_comm]; omega)) fun i4 e4 => ?_
  replace e4 : i4.val = E.length * t.partyList.length := by rw [e4, ld, Nat.mul_comm]; simp [lt]
  refine spec_bind L.zero fun z hz => spec_bind (alloc.vec.from_elem_spec _ z i4 (L.clone z)) fun rows er => ?_
  set R := rowsOf t.partyList E.length fun i n => half h (D i j (E.getD n 0))
  have sub (i c) : j ∈ toldParties t b i c → j ∈ openParties t b c := fun a => (mem_opened t hj c).2 ((mem_told t hj c).1 a).1
  have ef (i) : (List.range (ceilDiv N (Packed.width t))).filter (j ∈ toldParties t b i ·) = E.filter (j ∈ toldParties t b i ·) := by
    rw [List.filter_filter]; exact List.filter_congr fun c _ => by by_cases a : j ∈ toldParties t b i c <;> simp [a, sub i c]
  refine spec_bind (?_ : _ ⦃ (s : Slice Usize × alloc.vec.Vec F) => Moulin.Audit.Tab IsN s.1.val t.partyList.length (onParties t.partyList (before t (b, h, N) (p.val + 1))) ∧
    Moulin.Audit.Tab (Is L) s.2.val (E.length * t.partyList.length) R ⦄) ?_
  · unfold packed.desk.sums_for_loop1
    refine index_loop _ (fun q (s : Slice Usize × alloc.vec.Vec F) => Moulin.Audit.Tab IsN s.1.val t.partyList.length (fun k =>
      onParties t.partyList (before t (b, h, N) (if k < q then p.val + 1 else p.val)) k) ∧ Moulin.Audit.Tab (Is L) s.2.val (E.length * t.partyList.length)
      fun x => if x < E.length * q then R x else 0) _ _ _ _ (by simp) ⟨by simpa using hn, by rw [er.1, e4]; exact Tab.replicate fun _ _ => by simpa [Is] using hz⟩ ?_ ?_
    · rintro a it it' ⟨nx, rw'⟩ ha e ⟨J1, J2⟩
      replace ha : a.val < t.partyList.length := by simpa [lt] using ha
      set i := t.partyList[a.val]
      have hi : i ∈ t.partyList := List.getElem_mem ha
      simp only [packed.desk.sums_for_loop1.body, e, bind_tc_ok]
      refine spec_bind (position_spec side.deref a (by rw [deref_val, es]; exact side_nodup t b)) fun at' eat => ?_
      have pa : placeOf t i = a.val := by have := hg.sound.placeOf_at (p := a.val) (se ▸ ha); simpa only [se] using this
      rw [deref_val, es, ← pa, idxOf_side b (good_olds.2 hi)] at eat
      have pi : pos t b i ≤ (holders t b).length := List.idxOf_le_length
      have room : E.length * a.val + E.length ≤ E.length * t.partyList.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
      obtain ⟨w, hw, tw⟩ : ∃ w, told.val[a.val]? = some w ∧ Moulin.Audit.Tab (Is L) w.val (toldAt t i (b, h, N)).length fun k => half h (U i k) :=
        ⟨_, List.getElem?_eq_getElem (lt ▸ ha), tab_iff.2 ((List.forall₂_iff_get.1 ht).2 a.val (lt ▸ ha) ha)⟩
      set nf : ℕ → ℕ → ℕ := fun n k => if k = a.val then before t (b, h, N) p.val i + ((E.take n).filter (j ∈ toldParties t b i ·)).length
        else onParties t.partyList (before t (b, h, N) (if k < a.val then p.val + 1 else p.val)) k
      refine spec_bind (?_ : _ ⦃ (s : Slice Usize × alloc.vec.Vec F) => Moulin.Audit.Tab IsN s.1.val t.partyList.length (nf E.length) ∧
        Moulin.Audit.Tab (Is L) s.2.val (E.length * t.partyList.length) fun x => if x < E.length * a.val + E.length then R x else 0 ⦄) ?_
      swap
      · rintro ⟨_, _⟩ ⟨K1, K2⟩
        refine (spec_ok _).2 ⟨_, rfl, K1.congr fun k _ => ?_, Nat.mul_succ _ _ ▸ K2⟩
        by_cases c : k = a.val
        · simp only [nf, c, if_true, Nat.lt_succ_self, onParties, List.getElem?_eq_getElem ha, Option.elim, List.take_length]
          rw [before_succ (x := (b, h, N)) hp, ef]
        · simp only [nf, c, if_false, show k < a.val + 1 ↔ k < a.val by omega]
      unfold packed.desk.sums_for_loop1_loop0
      refine index_loop _ (fun n (s : Slice Usize × alloc.vec.Vec F) => Moulin.Audit.Tab IsN s.1.val t.partyList.length (nf n) ∧
        Moulin.Audit.Tab (Is L) s.2.val (E.length * t.partyList.length) fun x => if x < E.length * a.val + n then R x else 0) _ _ _ _ (by simp)
        ⟨J1.congr fun k _ => ?_, J2⟩ ?_ ?_
      · by_cases c : k = a.val <;> simp [nf, c, onParties, List.getElem?_eq_getElem ha, i]
      · rintro n it it' ⟨nx, rw'⟩ hn' e ⟨K1, K2⟩
        rw [ld] at hn'
        simp only [packed.desk.sums_for_loop1_loop0.body, e, bind_tc_ok]
        refine spec_bind (Pₘ := fun c => c.val = E[n.val]) ?_ fun c ec => ?_
        · have : n.val < d.val.length := by simpa [← ld] using hn'
          step as ⟨c, ec⟩
          simp only [← ed, nats, List.getElem_map, ec]
        refine spec_bind (tells_spec at' p c side.len op (by omega) (by omega) (by omega)) fun q eq => ?_
        rw [eat, ← pj, ls, eo, ← mem_told t hj, ec] at eq
        have cE : E[n.val] < ceilDiv N (Packed.width t) := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem hn'))
        have rv : R (E.length * a.val + n.val) = half h (D i j E[n.val]) := by simp only [R, rowsOf_at ha hn', List.getD_eq_getElem _ _ hn', i]
        split
        · have tl := eq.1 ‹_›
          have mm : (j, E[n.val]) ∈ toldAt t i (b, h, N) := (mem_toldAt (x := (b, h, N)) hj).2 ⟨cE, tl⟩
          have ix : (toldAt t i (b, h, N)).idxOf (j, E[n.val]) = nf n.val a.val := by
            rw [idxOf_toldAt (x := (b, h, N)) hp mm, ef, idxOf_filter nE _ hn' (by simpa using tl)]; simp [nf]
          have il := List.idxOf_lt_length_of_mem mm
          have tb := toldAt_le Fa i (b, h, N)
          refine spec_bind (Pₘ := fun u => u = w) ?_ ?_
          · step as ⟨u, eu⟩
            exact eu.trans (List.getElem?_eq_some_iff.1 hw).2
          rintro _ rfl
          refine spec_bind (tab_slice nx a K1 ha) fun i3 e3 => spec_bind (tab_vec _ i3 tw (by rw [e3, ← ix]; exact il)) fun x hx =>
            spec_bind (Usize.mul_spec (x := d.len) (y := a) (by rw [ld]; omega)) fun i5 e5 => ?_
          rw [ld] at e5
          refine spec_bind (Usize.add_spec (x := i5) (y := n) (by omega)) fun i6 e6 => spec_bind (put_vec rw' i6 K2 (by omega)
            (g := fun x => if x < E.length * a.val + (n.val + 1) then R x else 0) fun x _ c => by
              simp only [show x < E.length * a.val + (n.val + 1) ↔ x < E.length * a.val + n.val by omega]) ?_
          rintro ⟨_, back⟩ hb'
          refine spec_bind (tab_slice nx a K1 ha) fun i7 e7 => spec_bind (Usize.add_spec (x := i7) (y := 1#usize) (by
            rw [e7, ← ix]; dsimp only at tb; simp; omega)) fun i8 e8 => ?_
          have := K1.1
          step as ⟨s, es'⟩
          refine ⟨_, rfl, ?_, hb' x ?_⟩
          · rw [es', Slice.set_val_eq]
            refine K1.set ?_ fun k _ c => by simp only [nf, c, if_false]
            simp only [IsN, e8, e7, nf, if_true, List.take_succ_eq_append_getElem hn', List.filter_append]; simp [tl, Nat.add_assoc]
          · rw [if_pos (by omega), show i6.val = E.length * a.val + n.val by omega, rv, hD i hi, if_pos mm, ix, ← e3]; exact hx
        · have tl := mt eq.2 ‹_›
          refine (spec_ok _).2 ⟨_, rfl, K1.congr fun k _ => ?_, K2.congr fun x _ => ?_⟩
          · simp only [nf, List.take_succ_eq_append_getElem hn', List.filter_append]; simp [tl]
          · by_cases c : x = E.length * a.val + n.val
            · rw [c, if_neg (by omega), if_pos (by omega), rv, hD i hi, if_neg fun a => tl ((mem_toldAt (x := (b, h, N)) hj).1 a).2]
            · simp only [show x < E.length * a.val + (n.val + 1) ↔ x < E.length * a.val + n.val by omega]
      · rintro it it' ⟨nx, rw'⟩ e K
        simp only [packed.desk.sums_for_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, ld ▸ K⟩
    · rintro it it' ⟨nx, rw'⟩ e ⟨J1, J2⟩
      simp only [packed.desk.sums_for_loop1.body, e, bind_tc_ok]
      have : told.len.val = t.partyList.length := by simpa using lt
      exact (spec_ok _).2 ⟨_, rfl, J1.congr fun k hk => by rw [this, if_pos hk], J2.congr fun x hx => by rw [this, if_pos hx]⟩
  rintro ⟨nx, rows1⟩ ⟨J1, J2⟩
  refine spec_bind (Pₘ := fun i => i.val = placeOf t j) ?_ fun i6 e6 => ?_
  · have : p.val < side.val.length := by simpa [← ls] using hp
    step as ⟨i, ei⟩
    have := congrArg (·[p.val]?) es
    simpa [nats, placesOf, ei, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem ‹p.val < side.val.length›] using this
  refine spec_bind (hy.got_spec hg 2#usize v i6 (by simp) (by simp) hv (side_sub b hj) e6) fun v1 e1 => ?_
  replace e1 : nats v1.val = gotAt t j 2 (b, h, N) := hx ▸ e1
  have l1 : v1.len.val = (gotAt t j 2 (b, h, N)).length := by simpa [nats] using congrArg List.length e1
  refine spec_bind L.zero fun z1 hz1 => spec_bind (alloc.vec.from_elem_spec _ z1 _ (L.clone z1)) fun out eout =>
    spec_bind (vandermonde_spec L _ y.width) fun ws ⟨gw, ews⟩ => ?_
  have fa {e} (he : e < (gotAt t j 2 (b, h, N)).length) := filter_at (fun c => decide (j ∈ openParties t b c)) (n := N) w1.1 he
  have lout : out.slice.val.length = (gotAt t j 2 (b, h, N)).length := eout.2.trans l1
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (mix_tab mx (ls := t.partyList) (sort_nodup _ _) (by omega) (s := t.parties) (fun j => mem_olds.symm) (rows := rows1.deref) (D := d.len)
    (W := y.width) (by rw [deref_val, ld]; exact J2) (ws := ws.deref) (w := fun r i => (G.point i : ZMod (modulus h)) ^ r) (by rwa [deref_val])
    (by rw [deref_val, ews, deref_val, hg.old]; simp [Function.comp_def]) (out := out.slice)
    (fun a ha => by rw [show out.slice.val = _ from eout.1] at ha; exact List.eq_of_mem_replicate ha ▸ hz1.1) ?_ (by omega) (by omega))
    fun o ho => (spec_ok _).2 ⟨tab_iff.1 (lout ▸ ho.congr fun e he => ?_), J1⟩
  · rw [lout, ew, ld]
    rcases Nat.eq_zero_or_pos (gotAt t j 2 (b, h, N)).length with c | c
    · omega
    · have := (fa (Nat.pred_lt c.ne')).1; simp only [Nat.pred_eq_sub_one] at this; exact Nat.le_of_pred_lt this
  · rw [lout] at he
    have a := Nat.mod_lt e w1.1
    rw [show (gotAt t j 2 (b, h, N)).getD e 0 = _ from (fa he).2, ew]
    simp only [outputs, map_sum, map_mul, map_pow, map_natCast, Nat.mul_add_mod, Nat.mod_mod, Nat.mul_add_div w1.1, Nat.div_eq_of_lt a, Nat.add_zero]
    rfl
end Refine.Moulin.Packed
