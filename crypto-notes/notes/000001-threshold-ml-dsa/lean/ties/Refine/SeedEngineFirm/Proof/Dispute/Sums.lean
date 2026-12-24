import Refine.SeedEngineFirm.Proof.Dispute.Blocks
/-! # Sums: their parts -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem On.framed (h : On C I u b) : Framed b.P := h.facts.plan.2.2.2.2.2.toFramed
theorem On.base (h : On C I u b) : field.Base.of u.plan.terms C.whole ⦃ r => IsBase C b.P r ⦄ := h.sees.1 ▸ h.laws.base h.framed.terms _ rfl
theorem ring_whole (r : Ring) : program.Ring.whole r ⦃ x => (x = true ↔ IsWhole r) ⦄ := by cases r <;> simp [program.Ring.whole, IsWhole]
theorem lower_spec (a c : Usize) : sums.lower a c ⦃ r => r.val = min a.val c.val ⦄ := by
  unfold sums.lower
  split <;> simp only [spec_ok] <;> scalar_tac
theorem read_range {α : Type} (l : Slice α) (a z : Usize) (h : a.val ≤ z.val) (hz : z.val ≤ l.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) l ⟨a, z⟩ ⦃ s => s.val = range' l.val a.val z.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, z⟩ l h hz) fun _ e => e.1
theorem node_mem {P : Plan} {w : ℕ} (h : w < P.nodes.val.length) : node P w ∈ P.nodes.val := by
  rw [node, getElem!_pos P.nodes.val w h]; exact List.getElem_mem h
/-- A wire of this class lies in the check ring or in a ring of small values. -/
theorem On.ring (h : On C I u b) {w : ℕ} (hw : w < b.P.nodes.val.length) (hr : classOf (node b.P w).ring = C.cls) :
    (node b.P w).ring = C.whole ∨ C.narrow (node b.P w).ring :=
  (Classical.em _).imp (h.laws.classes _ (h.facts.wires.2.2.2 _ (node_mem hw)) hr).1 (h.laws.classes _ (h.facts.wires.2.2.2 _ (node_mem hw)) hr).2
theorem getD_range' (l : List R) {a z i : ℕ} (h : i < z - a) : (range' l a z).getD i 0 = l.getD (a + i) 0 := by
  rw [range', getD_take, if_pos h, getD_drop]
theorem sum_range' (g : ℕ → R) (a n : ℕ) : ((List.range' a n).map g).sum = ∑ i ∈ range n, g (a + i) := by
  rw [List.range'_eq_map_range, List.map_map]; rfl

section
variable (h : On C I u b) {ring planes} {count : Usize} {d x} (hr : ring = C.whole ∨ C.narrow ring) (hp : planes = 1 ∨ planes = deg b.P)
  (hd : IsVec (deg b.P) planes ring count.val d x) (t : x.There) (hc : count.val < cap)
include h hr hp hd t hc
theorem weighed_spec {base} (hb : IsBase C b.P base) {f : Slice T} {y} (hf : C.Are f.val y) (first : Usize) (h0 : 0 < count.val)
    (hl : first.val + y.length ≤ count.val) : sums.weighed I base f d (ring, count) first ⦃ r =>
      C.Is r (∑ i ∈ range y.length, y.getD i 0 * C.lane ring x (first.val + i)) ⦄ := by
  have lf : f.val.length = y.length := Are.length hf
  have := cap_eq
  unfold sums.weighed
  refine spec_bind (ring_whole ring) fun w hw => ?_
  split
  · next c =>
    have c := hw.1 c
    obtain rfl : ring = C.whole := hr.resolve_right fun n => (h.laws.narrow _ n).1 c
    refine spec_bind (h.laws.whole.of _ _ _ _ _ hd t) fun s ⟨hs, ls⟩ => spec_bind (add_ok h.words _ _ (by simp; omega)) fun z ez => ?_
    have ez : z.val = first.val + y.length := by simpa [lf] using ez
    refine spec_bind (read_range s first z (by omega) (by omega)) fun s1 e1 => ?_
    have a1 : Are C.good C.el s1.val (range' (C.values x) first.val z.val) := e1 ▸ (hs.drop _).take _
    refine spec_mono (h.laws.whole.dot' hf a1 (by rw [e1, range'_length _ (by omega)]; omega)) fun r e => ?_
    rw [dot_getD _ _ (min_le_left ..)] at e
    refine ⟨e.1, e.2.trans (sum_congr rfl fun i hi => ?_)⟩
    rw [getD_range' _ (by have := mem_range.1 hi; omega), Dead.lane, if_pos c]
  · next c =>
    have c : ¬ IsWhole ring := fun n => c (hw.2 n)
    have n := hr.resolve_left fun e => c (e ▸ h.laws.shape.2.2.2.2.2.2.2.1)
    refine spec_mono (h.laws.lanes base ring planes count first d x f hb n hp hd t h0 hc (by omega) hf.1) fun r e => ?_
    simpa only [hf.2, lf, Dead.lane, if_neg c] using e
/-- The lanes a to z - 1 of a block, on a vector of points or of public values. -/
theorem sum_weigh {s : sums.Sum T} (hs : ∀ a ∈ s.table.val, C.good a) (k : sums.Block T) (g : C.good k.scale)
    (hk : ∀ i ∈ k.one.toList ++ k.two.toList, i.val + k.count.val ≤ s.table.val.length) (a z : Usize) (ha : a.val ≤ z.val)
    (hz : z.val ≤ k.count.val) (hl : k.first.val + z.val ≤ count.val) (h0 : 0 < count.val) : sums.Sum.weigh I s u k (d, ring, count) (a, z) ⦃ r =>
      C.Is r (∑ i ∈ range (z.val - a.val), C.el k.scale * inTable (s.table.val.map C.el) k (a.val + i) * C.lane ring x (k.first.val + (a.val + i))) ⦄ := by
  have := cap_eq
  have := s.table.property
  have fin : ∀ {base} (_ : IsBase C b.P base) {f : Slice T} (first : Usize), first.val = k.first.val + a.val →
      C.Are f.val ((List.range' a.val (z.val - a.val)).map (inTable (s.table.val.map C.el) k)) → (do
        let sum ← sums.weighed I base f d (ring, count) first
        I.checkBigInst.WholeInst.times sum k.scale) ⦃ r => C.Is r (∑ i ∈ range (z.val - a.val),
          C.el k.scale * inTable (s.table.val.map C.el) k (a.val + i) * C.lane ring x (k.first.val + (a.val + i))) ⦄ := fun hb f first e hf => by
    refine spec_bind (weighed_spec h hr hp hd t hc hb hf first h0 (by simp; omega)) fun m hm => ?_
    refine spec_mono (h.laws.whole.times' hm ⟨g, rfl⟩) fun r e' => ⟨e'.1, e'.2.trans ?_⟩
    rw [sum_mul, List.length_map, List.length_range']
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), e, add_assoc]
    simp only [List.getElem_map, List.getElem_range', one_mul]; ring
  unfold sums.Sum.weigh
  simp only [h.laws.rings.1, bind_tc_ok]
  refine spec_bind h.base fun base hb => spec_bind (add_ok h.words _ _ (by omega)) fun first e => ?_
  have other : (do
      let v1 ← sums.Sum.factors I s k a z
      let sum ← sums.weighed I base v1.deref d (ring, count) first
      I.checkBigInst.WholeInst.times sum k.scale) ⦃ r => C.Is r (∑ i ∈ range (z.val - a.val),
        C.el k.scale * inTable (s.table.val.map C.el) k (a.val + i) * C.lane ring x (k.first.val + (a.val + i))) ⦄ := by
    refine spec_bind (Pₘ := fun f => C.Are f.val ((List.range' a.val (z.val - a.val)).map (inTable (s.table.val.map C.el) k))) ?_
      fun f hf => fin hb first e (by simpa using hf)
    unfold sums.Sum.factors sums.Sum.factors_loop
    refine spec_mono (Proof.push_loop (·.val) _ (fun j c => C.Is c (inTable (s.table.val.map C.el) k j)) (fun _ _ => True) a z _ ha trivial ?_ ?_) ?_
    · intro i it it' o _ hi e lo _
      simp only [sums.Sum.factors_loop.body, e, bind_tc_ok]
      refine spec_bind h.laws.one fun n hn => spec_bind (factor_at h.laws hs k hk hn i (by omega)) fun c hc => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := umax h.words; simp at lo; omega)) fun o' e' => (spec_ok _).2 ⟨_, c, rfl, e', ?_, trivial⟩
      rwa [one_mul] at hc
    · intro it it' o e
      simp [sums.Sum.factors_loop.body, e]
    · rintro r ⟨-, l, e, hl⟩
      rw [e]
      refine ⟨fun c hc => ?_, Proof.map_of_rel (hl.imp fun _ _ h => h.2)⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show c ∈ l from hc)
      exact ((List.forall₂_iff_get.1 hl).2 i hi (by rw [← hl.length_eq]; exact hi)).1
  unfold sums.alone
  cases e2 : k.two with
  | some _ => simpa only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, if_false, bind_tc_ok, bind_assoc] using other
  | none =>
    cases e1 : k.one with
    | none => simpa only [core.option.Option.is_none, Option.isNone, if_true, bind_tc_ok, bind_assoc] using other
    | some j =>
      have := hk j (by simp [e1])
      simp only [core.option.Option.is_none, Option.isNone, if_true, bind_tc_ok, bind_assoc]
      refine spec_bind (Usize.add_spec (by scalar_tac)) fun i ei => spec_bind (Usize.add_spec (by scalar_tac)) fun i1 ei1 => ?_
      refine spec_bind (read_range s.table.slice i i1 (by omega) (show _ ≤ s.table.val.length by omega)) fun f ef => fin hb first e ?_
      have : C.Are f.val (range' (s.table.val.map C.el) i.val i1.val) := ef ▸ ((are_self hs).drop _).take _
      refine ⟨this.1, this.2.trans (ext_getD (by rw [range'_length _ (by simp; omega)]; simp; omega) fun n hn => ?_)⟩
      rw [range'_length _ (by simp; omega)] at hn
      rw [getD_range' _ hn, List.getD_eq_getElem (List.map _ _) _ (n := n) (by simp; omega)]
      simp [inTable, e1, e2, ei, add_assoc]
end

theorem mask_at (hc : IsCache cache b) (w : Wire) (hw : w.val < b.P.nodes.val.length) :
    cache.masks.index_usize w ⦃ o => o.map (fun a => (a.1.val, a.2.val)) = maskOf b.P w.val ⦄ := by
  have l : cache.masks.val.length = b.P.nodes.val.length := by simpa using congrArg List.length hc.2.1
  refine spec_mono (vec_get _ w (by omega)) fun o e => ?_
  have := congrArg (·[w.val]?) hc.2.1
  simpa [e, hw, l] using this
theorem vec_there {m planes ring count d x} (h : IsVec m planes ring count d x) : d ≠ .None ↔ x.There := by
  cases d <;> cases x <;> simp_all [IsVec, Vec.There]
/-- The points on the lanes a to z - 1 of a block. -/
theorem sum_add (h : On C I u b) (hs : Stored u.store b) (hc : IsCache cache b) {s : sums.Sum T} (ht : ∀ a ∈ s.table.val, C.good a)
    (k : sums.Block T) (g : C.good k.scale) (hk : ∀ i ∈ k.one.toList ++ k.two.toList, i.val + k.count.val ≤ s.table.val.length) {c y} (hy : C.Is c y)
    (a z : Usize) (ha : a.val < z.val) (hz : z.val ≤ k.count.val) (hn : Named C b (.lane k.wire.val (k.first.val + (z.val - 1)))) :
    sums.Sum.add I s u cache c k (a, z) ⦃ r => C.Is r (y + ∑ i ∈ range (z.val - a.val),
      C.el k.scale * inTable (s.table.val.map C.el) k (a.val + i) * point C b k.wire.val (k.first.val + (a.val + i))) ⦄ := by
  obtain ⟨hw, hi, hr⟩ := hn
  have ring := h.ring hw hr
  have cnt := (h.framed.nodes _ hw).2.2.1
  have W := h.laws.whole
  have weigh {planes d x} (hp : planes = 1 ∨ planes = deg b.P) hd t :=
    sum_weigh (d := d) (x := x) h ring hp hd t cnt ht k g hk a z ha.le hz (by omega) (by omega)
  unfold sums.Sum.add
  simp only [alloc.vec.Vec.index_slice_index, h.sees.1]
  refine spec_bind (node_at _ hw) fun n en => spec_bind (point_is hs.1 _ hw) fun d hd => spec_bind (is_some_spec d) fun t et => ?_
  subst en
  rw [vec_there hd] at et
  refine spec_bind (mask_at hc _ hw) fun o eo => ?_
  have own : (b.x.points k.wire.val).There → (do
      let d1 ← store.Store.point u.store k.wire
      let t ← sums.Sum.weigh I s u k (d1, (node b.P k.wire.val).ring, (node b.P k.wire.val).count) (a, z)
      I.checkBigInst.WholeInst.plus c t) ⦃ r => C.Is r (y + ∑ i ∈ range (z.val - a.val),
        C.el k.scale * inTable (s.table.val.map C.el) k (a.val + i) * point C b k.wire.val (k.first.val + (a.val + i))) ⦄ := fun th => by
    refine spec_bind (point_is hs.1 _ hw) fun d1 h1 => spec_bind (weigh (.inr rfl) h1 th) fun t1 e1 => spec_mono (W.plus' hy e1) fun r e => ?_
    have : ∀ i, point C b k.wire.val i = C.lane (node b.P k.wire.val).ring (b.x.points k.wire.val) i := fun i => by
      unfold point; split <;> simp [th]
    simp only [this]; exact e
  split
  · next c => exact own (et.1 c)
  next c =>
  have c : ¬ (b.x.points k.wire.val).There := fun n => c (et.2 n)
  obtain ⟨m, em, tm⟩ := (hs.2 _ hw).resolve_left c
  have em : maskOf b.P k.wire.val = some m := em
  obtain ⟨⟨w, p⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 (eo.trans em)
  obtain ⟨⟨w0, wp⟩, m1, m2⟩ := Option.map_eq_some_iff.1 em
  obtain ⟨m3, m4⟩ := List.mem_filter.1 (List.mem_of_getLast? m1)
  obtain ⟨r, n, g1, g2, g3⟩ := given_facts h.framed m3
  obtain rfl : w0 = k.wire.val := by simpa using m4
  obtain rfl : wp = (w.val, p.val) := m2
  refine spec_bind (point_is hs.1 w g2.1) fun d1 h1 => ?_
  rw [g2.2.1, g2.2.2, ← g1.2.1, ← g1.2.2] at h1
  refine spec_bind (weigh (.inr rfl) h1 tm) fun t1 e1 => spec_bind (W.plus' hy e1) fun t2 e2 => ?_
  refine spec_bind (public_is hs.1 p g3.1 g3.2.2.2) fun d2 h2 => ?_
  rw [g3.2.1, g3.2.2.1, ← g1.2.1, ← g1.2.2] at h2
  refine spec_bind (weigh (.inl rfl) h2 (h.facts.shown _ g3.1)) fun t3 e3 => spec_mono (W.minus' e2 e3) fun r e => ⟨e.1, e.2.trans ?_⟩
  simp only [point, em, if_neg c, mul_sub, sum_sub_distrib, add_sub_assoc]

theorem mapM_sum {α : Type} (l : List α) (f : α → Option R) :
    (l.mapM f).map List.sum = if ∀ a ∈ l, (f a).isSome then some (l.map fun a => (f a).getD 0).sum else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons]
    cases e : f a with
    | none => simp [e]
    | some x =>
      have : (l.mapM f >>= fun m => pure (x :: m)).map List.sum = ((l.mapM f).map List.sum).map (x + ·) := by cases l.mapM f <;> simp
      simp only [Option.bind_eq_bind, Option.bind_some] at this ⊢
      rw [this, ih]
      by_cases c : ∀ a ∈ l, (f a).isSome <;> simp [c, e]
theorem sum_part {H} {J : Held H} {held} {o : Own R} (h : On C I u v.toSeen) (hs : Stored u.store v.toSeen) (hc : IsCache cache v.toSeen)
    (hh : IsHeld C v.toSeen J held o.carried) {s y} (hy : IsSum C s y) (ok : y.Ok C v.toSeen) (a z : Usize) (ha : a.val ≤ z.val) (hz : z.val ≤ y.terms.length) :
    sums.Sum.part I J s u cache held a z ⦃ r => Option.Rel C.Is r (part C v o y (a.val, z.val)) ⦄ := by
  obtain ⟨zero, hzero, zero'⟩ := h.laws.whole.zero
  have len := hy.length
  have := ok.1
  have fl := flat_len s.blocks.val _ (blockTerms_length (C := C) (s.table.val.map C.el))
  set f : At × R → Option R := fun a => (value C v o a.1).map (a.2 * ·) with ef
  let Inv (k : ℕ) (c : T) : Prop := (∀ t ∈ range' y.terms a.val k, (f t).isSome) ∧ C.Is c ((range' y.terms a.val k).map fun t => (f t).getD 0).sum
  unfold sums.Sum.part
  simp only [hzero, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  refine spec_bind hy.total fun n en => ?_
  refine spec_bind (Pₘ := fun r => a.val ≤ r.2.val ∧ r.2.val ≤ z.val ∧ (r.2.val = z.val ∨ n.val ≤ r.2.val) ∧ Inv r.2.val r.1) ?_ ?_
  · unfold sums.Sum.part_loop0
    refine loop.spec_decr_nat (fun x => z.val - x.2.val) (fun x => a.val ≤ x.2.val ∧ x.2.val ≤ z.val ∧ Inv x.2.val x.1) _ _ _ ?_
      ⟨le_rfl, ha, by simp [range'_nil], by rw [range'_nil _ le_rfl]; exact zero'⟩
    rintro ⟨c, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [sums.Sum.part_loop0.body, alloc.vec.Vec.index_slice_index]
    split
    swap
    · next c => exact (spec_ok _).2 ⟨h1, h2, by scalar_tac, h3, h4⟩
    next c =>
    have c : i.val < z.val ∧ i.val < n.val := by scalar_tac
    refine spec_bind (hy.find i) fun k hk => ?_
    obtain ⟨k1, k2, k3⟩ := hk (en ▸ c.2)
    have k4 := before_succ s.blocks.val (·.count.val) k1 ▸ before_le_sum s.blocks.val (·.count.val) (k.val + 1)
    refine spec_bind (vec_get _ k k1) fun g eg => spec_bind (hy.start_at k k1.le) fun st es => ?_
    rw [← eg] at k3 k4
    refine spec_bind (add_ok h.words _ _ (by omega)) fun i1 e1 => spec_bind (lower_spec _ _) fun e ee => ?_
    refine spec_bind (Usize.sub_spec (by omega)) fun i2 ⟨e2, _⟩ => spec_bind (Usize.sub_spec (by omega)) fun i3 ⟨e3, _⟩ => ?_
    have here : range' y.terms i.val e.val = (List.range' i2.val (i3.val - i2.val)).map fun j =>
        (.lane g.wire.val (g.first.val + j), C.el g.scale * inTable (s.table.val.map C.el) g j) := by
      rw [hy.2.2.2.2, range'_left _ _ (by omega), range'_flat _ _ (blockTerms_length _) k1 k2 (by rw [← eg]; omega), ← eg, blockTerms_eq,
        range'_range _ _ (by omega), ← es, ← e2, ← e3]
    have named := ok.2 _ (mem_range' (here ▸ List.mem_map_of_mem (a := i3.val - 1) (List.mem_range'_1.2 (by omega))))
    obtain ⟨g1, g2⟩ := hy.block (eg ▸ List.getElem_mem k1)
    refine spec_bind (sum_add h hs hc (s := s) hy.table.1 g g1 g2 h4 i2 i3 (by omega) (by omega) named) fun c' hc' => (spec_ok _).2 ?_
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    simp only [Inv]
    rw [range'_append _ h1 (show i.val ≤ e.val by omega), here]
    refine ⟨fun t ht => (List.mem_append.1 ht).elim (h3 t) fun ht => ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht; rfl
    · rw [List.map_append, List.sum_append, List.map_map, sum_range']; exact hc'
  rintro ⟨c, i⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold sums.Sum.part_loop1 part
  rw [← ef, mapM_sum]
  refine span_loop stepsSize _ Inv _ i z c h4 ?_ ?_
  · rintro k it it' c k1 k2 e ⟨h5, h6⟩
    simp only [sums.Sum.part_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, h.laws.rings.1, h.laws.rings.2]
    refine spec_bind (Usize.sub_spec (by omega)) fun j ⟨ej, _⟩ => spec_bind (vec_get _ j (by omega)) ?_
    rintro ⟨m, t⟩ e
    have here : y.terms[k.val] = (.carried m.val, C.el t) := by
      simp only [hy.2.2.2.2]
      rw [List.getElem_append_right (by omega), List.getElem_map]
      simp only [fl, ← en, ← ej, ← e]
    have gt : C.good t := hy.1 _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem _, by rw [← e]⟩))
    refine spec_bind (carried_spec h hh m (here ▸ ok.2 _ (List.getElem_mem (show k.val < _ by omega)) : Named C _ (At.carried m.val, C.el t).1).2) fun r hr => ?_
    generalize ec : o.carried m.val = x at hr
    cases hr with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [if_neg]
      · exact .none
      intro all
      have := all y.terms[k.val] (by
        rw [range'_append _ (show a.val ≤ k.val + 1 by omega) k2, range'_succ _ (by omega) (by omega)]; simp)
      simp [here, ef, value, ec] at this
    | some hx =>
      simp only [branch_some, bind_tc_ok]
      refine spec_bind h.base fun base hb => spec_bind (h.laws.small _ _ _ hb hx) fun t0 e0 => ?_
      refine spec_bind (h.laws.whole.times' ⟨gt, rfl⟩ e0) fun t1 e1 => spec_bind (h.laws.whole.plus' h6 e1) fun t2 e2 => ?_
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      simp only [Inv]
      rw [range'_succ _ (by omega) (by omega), here]
      exact ⟨fun t ht => (List.mem_append.1 ht).elim (h5 t) fun ht => by simp [List.mem_singleton.1 ht, ef, value, ec],
        ⟨e2.1, by simpa [ef, value, ec] using e2.2⟩⟩
  · rintro it it' c e ⟨h5, h6⟩
    rw [max_eq_right h2] at h5 h6
    simp only [sums.Sum.part_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos h5]; exact .some h6⟩

end Refine.SeedEngineFirm.Dispute
