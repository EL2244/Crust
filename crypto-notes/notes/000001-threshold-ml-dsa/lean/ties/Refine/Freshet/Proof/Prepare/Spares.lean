import Refine.Freshet.Proof.Prepare.Label
import Refine.Freshet.Proof.Prepare.Values
import Refine.Freshet.Proof.Prepare.SparesSlots
/-! # spares.rs -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (sidx vidx srange sfrom sto vto vpush add_q sub_q mul_q fq_get nats_get fq_length fq_append fq_drop fq_cut)

variable [X : Ext]
/-- The weights for the spares of dealer i. -/
def spotWeights (O : Oracles) (g : Group) (sh : Shape) (deal : Bytes) (i : ℕ) : Vals :=
  valsG O "freshet/spot" (deal ++ le 1 i) 0 (2 * weightCount (g.s.width * sh.spares) g.s.width)
omit X in
theorem spot_sizes (hf : sh.Fits g) (hs : g.s.Ok) : 256 ≤ g.s.width ∧ g.s.width ≤ 768 ∧ sh.spares < 2 ^ 15 ∧ sh.lots g < 2 ^ 15 ∧
    g.s.width * sh.spares < 2 ^ 25 ∧ weightCount (g.s.width * sh.spares) g.s.width < 2 ^ 26 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, b, -⟩ := hf.sizes hs
  obtain ⟨-, -, -, c, d⟩ := g.sizes hs
  have e := Nat.mul_le_mul d b.le
  have := Nat.div_le_self (g.s.width * sh.spares + g.s.width - 1) g.s.width
  unfold weightCount
  omega
@[step] theorem spot_weights_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (d : A64) (i : U8) :
    spares.weights grp x d i ⦃ r => Red r.val ∧ fq r.val = spotWeights O g (shapeOf x) (bytes d.val) i.val ⦄ := by
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := spot_sizes hx U.group.setting.ok
  have big := usize_big
  have t : shape.SPOT_TESTS.val = 2 := by unfold shape.SPOT_TESTS; rfl
  unfold spares.weights
  step with width_spec U.group as ⟨w, ew⟩
  step with spares_spec U.wide U.group hx as ⟨n, en⟩
  apply spec_bind (Refine.RangeKeys.umul w n (by rw [ew, en]; omega))
  intro m em
  step with width_spec U.group as ⟨w', ew'⟩
  rw [ew, en] at em
  apply spec_bind (weight_count_spec U.wide m w' (by omega) (by omega) (by omega))
  intro c ec
  rw [em, ew'] at ec
  apply spec_bind (Refine.RangeKeys.umul _ c (by rw [t]; omega))
  intro k ek
  refine spec_mono (label_spot_spec U.runs U.wide d i k) ?_
  rintro r ⟨h1, -, h3⟩
  exact ⟨h1, by rw [h3, ek, t, ec, spotWeights]⟩
omit X in
@[step] theorem sums_spec (hw : Wide) (h : GroupIs grp g) (hf : sh.Fits g) (v w : Slice U32) (out : alloc.vec.Vec U32) {deal : Bytes} {i : ℕ}
    (hv : Red v.val) (hr : Red w.val) (ho : Red out.val) (hl : v.val.length = g.s.width * sh.spares)
    (he : fq w.val = spotWeights O g sh deal i) (hout : out.val.length < 2 ^ 40) : spares.sums grp v w out ⦃ r =>
      Red r.val ∧ r.val.length = out.val.length + 2 ∧ fq r.val = fq out.val ++ spotSums O g sh deal i (fq v.val) ⦄ := by
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := spot_sizes hf h.setting.ok
  have big := max_eq hw
  have t : shape.SPOT_TESTS.val = 2 := by unfold shape.SPOT_TESTS; rfl
  have lw : w.val.length = 2 * weightCount v.val.length g.s.width := by
    rw [← fq_length, he, hl]; simp [spotWeights, valsG]
  rw [← hl] at a5 a6
  unfold spares.sums spares.sums_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Red r.val ∧ r.val.length = out.val.length + k ∧ fq r.val = fq out.val ++
    (List.range k).map fun r => score (fq v.val) g.s.width ((fq w.val).drop (weightCount v.val.length g.s.width * r)))
    _ 0#usize shape.SPOT_TESTS out (by simp) ⟨ho, by simp, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2, r3⟩
    rw [t] at hj
    unfold spares.sums_loop.body
    simp only [e, bind_tc_ok]
    step with width_spec h as ⟨a, ea⟩
    step with width_spec h as ⟨b, eb⟩
    apply spec_bind (weight_count_spec hw v.len b (by omega) (by simp; omega) (by omega))
    intro c ec
    rw [eb, Slice.len_val] at ec
    have : c.val * j.val ≤ c.val := by obtain e | e : j.val = 0 ∨ j.val = 1 := by omega
                                       all_goals simp [e]
    apply spec_bind (Refine.RangeKeys.umul c j (by scalar_tac))
    intro m em
    apply spec_bind (sfrom w m (by scalar_tac))
    rintro s ⟨es, ls⟩
    apply spec_bind (score_spec hw v a s hv (es ▸ hr.drop _) (by omega) (by omega) (by rw [ea]; scalar_tac) (by omega))
    rintro y ⟨y1, y2⟩
    apply spec_bind (vpush r y (by omega))
    rintro r' ⟨p1, p2⟩
    refine (spec_ok _).2 ⟨_, rfl, p1 ▸ r1.append fun z hz => List.mem_singleton.1 hz ▸ y1, by omega, ?_⟩
    rw [p1, fq_append, r3, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, ← ec, ← em, ← fq_drop, ← es, ← ea, ← y2]
    rfl
  · rintro it it' r e ⟨r1, r2, r3⟩
    unfold spares.sums_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, by rw [r2, t], ?_⟩
    rw [r3, t, he, spotSums, fq_length]; rfl
omit X in
@[step] theorem gather_spec (hw : Wide) (h : GroupIs grp g) (high : Slice U32) (lots : Slice Usize) (hr : Red high.val)
    (hl : lots.val.length < 2 ^ 15) (ha : ∀ a ∈ nats lots.val, g.s.width * (a + 1) ≤ high.val.length) : spares.gather grp high lots ⦃ r =>
      Red r.val ∧ r.val.length = g.s.width * lots.val.length ∧ fq r.val = gather g (fq high.val) (nats lots.val) ⦄ := by
  obtain ⟨-, -, -, a1, a2⟩ := g.sizes h.setting.ok
  have big := usize_big
  have top : high.val.length ≤ Usize.max := high.property
  have few := Nat.mul_le_mul a2 hl.le
  unfold spares.gather spares.gather_loop
  step with width_spec h as ⟨w, ew⟩
  apply spec_bind (Refine.RangeKeys.umul w lots.len (by rw [ew]; simp; omega))
  intro m _
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Red r.val ∧ r.val.length = g.s.width * k ∧ fq r.val =
    (List.range k).flatMap fun j => cut (fq high.val) (g.s.width * (nats lots.val)[j]!) g.s.width)
    _ 0#usize lots.len _ (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2, r3⟩
    have hj : j.val < lots.val.length := by simpa using hj
    have fit := ha _ (Refine.QuorumLock.get_mem (l := nats lots.val) (by simpa using hj))
    have room := Nat.mul_le_mul_left g.s.width (show j.val + 1 ≤ _ from hj)
    rw [nats_get, Nat.mul_succ] at fit
    rw [Nat.mul_succ] at room
    have := Nat.le_mul_of_pos_left (lots.val[j.val]!).val (show 0 < g.s.width by omega)
    unfold spares.gather_loop.body
    simp only [e, bind_tc_ok]
    step with width_spec h as ⟨a, ea⟩
    step with sidx as ⟨u, eu⟩
    rw [← eu] at fit this
    apply spec_bind (Refine.RangeKeys.umul a u (by rw [ea]; omega))
    intro p ep
    step with width_spec h as ⟨b, eb⟩
    step with sidx as ⟨u', eu'⟩
    rw [← eu] at eu'
    subst eu'
    step as ⟨c, ec⟩
    apply spec_bind (Refine.RangeKeys.umul b c (by rw [eb, ec, Nat.mul_succ]; omega))
    intro p' ep'
    rw [eb, ec, Nat.mul_succ] at ep'
    rw [ea] at ep
    apply spec_bind (srange high p p' g.s.width (by omega) (by omega))
    rintro s ⟨es, ls⟩
    apply spec_bind (extend_spec' core.clone.CloneU32 (fun _ => rfl) r s (by omega))
    intro r' er
    refine (spec_ok _).2 ⟨_, rfl, er ▸ r1.append (es ▸ hr.cut _ _), by rw [er, List.length_append, Nat.mul_succ]; omega, ?_⟩
    rw [er, fq_append, r3, List.range_succ, List.flatMap_append, List.flatMap_singleton, es, fq_cut, ep, nats_get, eu]
  · rintro it it' r e ⟨r1, r2, r3⟩
    unfold spares.gather_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, r2, ?_⟩
    rw [r3, gather, ← Refine.RangeKeys.flatMap_range_get (nats lots.val), nats_length]; rfl
@[step] theorem shown_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (names rt : Slice U8) (spare : Slice Usize)
    (showing : Slice U8) (hn : Short names.val) (hs : spare.val.length = (shapeOf x).spares)
    (ha : ∀ a ∈ nats spare.val, a < (shapeOf x).lots g) (hl : showing.val.length = (shapeOf x).showingLen g) :
    spares.shown grp x names rt spare showing ⦃ r =>
      r.map (fq ·.val) = shown O g (shapeOf x) (bytes names.val) (bytes rt.val) (nats spare.val) (bytes showing.val) ∧
      ∀ v ∈ r, Red v.val ∧ v.val.length = g.s.width * (shapeOf x).spares ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := spot_sizes hx U.group.setting.ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, z1, -⟩ := U.group.setting.ok.sizes
  have big := usize_big
  have top : showing.val.length ≤ Usize.max := showing.property
  have t : shape.LEAF_LEN.val = 48 := by unfold shape.LEAF_LEN; rfl
  have sl : g.s.shareLen ≤ 2208 := by unfold Setting.shareLen; omega
  rw [Shape.showingLen] at hl
  unfold spares.shown spares.shown_loop
  step with lots_spec U.wide U.group hx as ⟨n, en⟩
  apply spec_bind (Refine.RangeKeys.umul _ n (by rw [t]; omega))
  intro head eh
  step with share_len_spec U.group.setting as ⟨m, em⟩
  step as ⟨each, ee⟩
  rw [t, en] at eh
  rw [em] at ee
  apply spec_bind (sto showing head (by omega))
  rintro s ⟨es, -⟩
  step with label_root_spec U.runs U.wide as ⟨a, ea⟩
  apply spec_bind (Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) a rt)
  intro good eg
  rw [shown, nats_length, ← eh, ← ee]
  let part (j : ℕ) := cut (bytes showing.val) (head.val + each.val * j) each.val
  let read (j : ℕ) := (readVals ((part j).drop 32) g.s.width).toOption
  let I (k : ℕ) (s : Bool × alloc.vec.Vec U32) : Prop := Red s.2.val ∧ s.2.val.length ≤ g.s.width * k ∧
    (s.1 = true → s.2.val.length = g.s.width * k) ∧ fq s.2.val = (List.range k).flatMap (fun j => (read j).getD []) ∧
    (s.1 = true ↔ root O ((bytes showing.val).take head.val) = bytes rt.val ∧ ∀ j < k,
      leaf O (bytes names.val) (part j) = cut (bytes showing.val) (48 * (nats spare.val)[j]!) 48 ∧ (read j).isSome)
  apply spec_bind (index_loop _ I (I spare.val.length) 0#usize spare.len _ (by simp) ⟨by simp, by simp, by simp, by simp, ?_⟩ ?_ ?_)
  · rintro ⟨b, v⟩ ⟨i1, -, i3, i4, i5⟩
    dsimp only at i1 i3 i4 i5
    simp only [uncurry_apply_pair]
    split
    · exact (spec_ok _).2 ⟨by rw [if_pos (i5.1 ‹_›), ← i4]; rfl, by simpa [← hs] using ⟨i1, i3 ‹_›⟩⟩
    · exact (spec_ok _).2 ⟨by rw [if_neg fun c => ‹¬ b = true› (i5.2 c)]; rfl, by simp⟩
  · rw [eg, decide_eq_true_iff, ← bytes_inj, ea, es, bytes_take]; simp
  · rintro j it it' ⟨b, v⟩ hj e ⟨i1, i2, i3, i4, i5⟩
    dsimp only at i1 i2 i3 i4 i5
    have hj : j.val < spare.val.length := by simpa using hj
    have fit := ha _ (Refine.QuorumLock.get_mem (l := nats spare.val) (by simpa using hj))
    have room := Nat.mul_le_mul_left each.val (show j.val + 1 ≤ _ from hj.trans_eq hs)
    have room' := Nat.mul_le_mul_left g.s.width (show j.val + 1 ≤ _ from hj.trans_eq hs)
    rw [← ee] at hl
    rw [Nat.mul_succ] at room room'
    unfold spares.shown_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (Refine.RangeKeys.umul each j (by omega))
    intro p ep
    step as ⟨p1, ep1⟩
    step as ⟨j1, ej1⟩
    apply spec_bind (Refine.RangeKeys.umul each j1 (by rw [ej1, Nat.mul_succ]; omega))
    intro p2 ep2
    rw [ej1, Nat.mul_succ] at ep2
    step as ⟨p3, ep3⟩
    apply spec_bind (srange showing p1 p3 each.val (by omega) (by omega))
    rintro u ⟨eu, lu⟩
    have bu : bytes u.val = part j.val := by rw [eu, Refine.RangeKeys.bytes_cut, ep1, ep]
    apply spec_bind (Pₘ := fun c : Bool => c = true ↔ b = true ∧
      leaf O (bytes names.val) (part j.val) = cut (bytes showing.val) (48 * (nats spare.val)[j.val]!) 48)
    · split
      swap
      · exact (spec_ok _).2 ⟨nofun, fun c => absurd c.1 ‹_›⟩
      apply spec_bind (label_leaf_spec U.runs U.wide names u hn (by unfold Short; omega))
      intro y ey
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, slice_eq]
      rw [nats_get] at fit ⊢
      step with sidx as ⟨c, ec⟩
      rw [← ec] at fit ⊢
      apply spec_bind (Refine.RangeKeys.umul _ c (by rw [t]; omega))
      intro k ek
      step with sidx as ⟨c', ec'⟩
      rw [← ec] at ec'
      subst ec'
      step as ⟨c1, ec1⟩
      apply spec_bind (Refine.RangeKeys.umul _ c1 (by rw [t]; omega))
      intro k1 ek1
      rw [t] at ek ek1
      apply spec_bind (srange showing k k1 48 (by omega) (by omega))
      rintro w ⟨ew, -⟩
      refine (spec_ok _).2 ?_
      rw [decide_eq_true_iff, ← bytes_inj, to_slice_val, ey, bu, ew, Refine.RangeKeys.bytes_cut, ek, and_iff_right ‹_›]
    intro c hc
    apply spec_bind (sfrom u 32#usize (by scalar_tac))
    rintro w ⟨ew, -⟩
    step with width_spec U.group as ⟨k, ek⟩
    apply spec_bind (Refine.RangeKeys.get_values_spec w k (by omega))
    have bw : bytes w.val = (part j.val).drop 32 := by rw [ew, bytes_drop, bu]; rfl
    rw [bw, ek]
    rintro (y | y) hy
    · have er : read j.val = some (fq y.val) := by simp only [read, readVals, hy.1]; rfl
      apply spec_bind (extend_spec' core.clone.CloneU32 (fun _ => rfl) v y.deref (by rw [deref_val, hy.2.2]; omega))
      intro v' ev
      rw [deref_val] at ev
      have lv : v'.val.length = v.val.length + g.s.width := by rw [ev, List.length_append, hy.2.2]
      refine (spec_ok _).2 ⟨_, rfl, ev ▸ i1.append hy.2.1, by dsimp only; rw [Nat.mul_succ]; omega, fun z => ?_, ?_, ?_⟩
      · rw [lv, i3 (hc.1 z).1, Nat.mul_succ]
      · rw [ev, fq_append, i4, List.range_succ, List.flatMap_append, List.flatMap_singleton, er]; rfl
      · rw [hc, i5, Nat.forall_lt_succ_right, er, and_assoc]; simp
    · have er : read j.val = none := by simp only [read, readVals, show unpack _ _ = _ from hy]; rfl
      refine (spec_ok _).2 ⟨_, rfl, i1, by dsimp only; rw [Nat.mul_succ]; omega, nofun, ?_, ?_⟩
      · rw [i4, List.range_succ, List.flatMap_append, List.flatMap_singleton, er]; simp
      · rw [Nat.forall_lt_succ_right, er]; simp
  · rintro it it' ⟨b, v⟩ e h
    unfold spares.shown_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Freshet.Prepare
