import Refine.SeedEngineFirm.Proof.Prove.Told.Base
/-! # The rows of one level -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Told
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)

theorem blend_node {D : Checks R} (h : Nodes D.nodes) {b m s i : ℕ} (hb : b ≤ 15) (hm : m < b) (hi : i < s) (X : List R) :
    (blend (basisAt D b (D.nodes m)) s X).getD i 0 = X.getD (m * s + i) 0 := by
  rw [← fold_far (s := 0) [] X b _ hi, SeedEngine.Proof.Check.fold_node h hb hm, lay_block _ _ _ (by omega), if_neg (by omega)]
  simp
/-- The products of a claim at node m, with the weight a, and the rows of a level. -/
def products (C : Field R T) (b m : ℕ) (a : R) (p : Parts R) : List (R × R) :=
  let c := p.laid C.toChecks b; let n := p.size C.toChecks b
  (List.range n).map fun i => (a * fold C.nodes b n (c.X ()) (C.nodes m) i, fold C.nodes b n (c.Y ()) (C.nodes m) i)
def levelOf {γ : Type} (C : Field R T) (cs : List γ) (q : γ → Parts R) (w : ℕ → R) (b : ℕ) (rest mask : List R) : List (List (R × R) × R) :=
  (List.range' 1 (2 * b - 2)).map fun m =>
    ((cs.mapIdx fun s p => products C b m (w s) (q p)).flatten, rest.getD (m - 1) 0 - w 0 * mask.getD (m - 1) 0)
theorem products_eq {b m : ℕ} (hb : 0 < b) (a : R) {p : Parts R} (h : p.xs = []) : products C b m a p =
    (List.range (upto p.xw.length b)).map fun i => (a * (blend (basisAt C.toChecks b (C.nodes m)) (upto p.xw.length b) p.xw).getD i 0,
      (blend (basisAt C.toChecks b (C.nodes m)) (upto p.xw.length b) p.yw).getD i 0) := by
  have e : p.near C.toChecks b = 0 := by simp [Parts.near, h, upto_zero hb]
  simp only [products, Parts.size, Parts.laid, e, Parts.far]
  rw [Nat.zero_add]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [← fold_far (s := 0) p.xs p.xw b _ hi, ← fold_far (s := 0) p.ys p.yw b _ hi]
  simp only [Nat.zero_add]

variable (W : Words64)
include W
theorem copy_block {x : Slice T} {X} (hx : Are C.good C.el x.val X) (m size stop : Usize) (hm : m.val < 16) (hs : size.val < 2 ^ 40)
    (h1 : stop.val ≤ size.val) (u : alloc.vec.Vec T) (h2 : stop.val ≤ u.val.length) (gu : ∀ a ∈ u.val, C.good a)
    (hz : ∀ i < stop.val, (u.val.map C.el).getD i 0 = 0) : check.prove.at_node_loop ⟨0#usize, stop⟩ x m size u ⦃ r =>
      r.val.length = u.val.length ∧ (∀ a ∈ r.val, C.good a) ∧
      ∀ i, (r.val.map C.el).getD i 0 = if i < stop.val then X.getD (m.val * size.val + i) 0 else (u.val.map C.el).getD i 0 ⦄ := by
  unfold check.prove.at_node_loop
  refine index_loop _ (fun k r => r.val.length = u.val.length ∧ (∀ a ∈ r.val, C.good a) ∧
    ∀ i, (r.val.map C.el).getD i 0 = if i < k then X.getD (m.val * size.val + i) 0 else (u.val.map C.el).getD i 0) _ _ _ _ (by simp)
    ⟨rfl, gu, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨l1, g1, v1⟩
    simp only [check.prove.at_node_loop.body, e, bind_tc_ok]
    have : m.val * size.val ≤ 16 * 2 ^ 40 := Nat.mul_le_mul hm.le hs.le
    refine spec_bind (mul_ok W _ _ (by omega)) fun i1 e1 => spec_bind (add_ok W _ _ (by omega)) fun i2 e2 => ?_
    split
    · next c =>
      have c : i2.val < x.val.length := by simpa using c
      refine spec_bind (mul_ok W _ _ (by omega)) fun i4 e4 => spec_bind (add_ok W _ _ (by omega)) fun i5 e5 => ?_
      refine spec_bind (slice_is hx i5 (by omega)) fun a ha => write_ok r i (by omega) fun _ back hback => ?_
      have k := (are_self (el := C.el) g1).set ha i.val
      refine (spec_ok _).2 ⟨_, rfl, by simp [hback, l1], by rw [hback]; exact k.1, fun j => ?_⟩
      rw [hback, k.2, getD_set, v1]
      by_cases d : i.val = j
      · subst d; rw [if_pos ⟨rfl, by simp; omega⟩, if_pos (by omega), e5, e4]
      · rw [if_neg (fun h => d h.1)]; exact if_congr (by omega) rfl rfl
    · next c =>
      have c : ¬ i2.val < x.val.length := by simpa using c
      refine (spec_ok _).2 ⟨_, rfl, l1, g1, fun j => ?_⟩
      rw [v1]
      by_cases d : i.val = j
      · subst d; rw [if_neg (by omega), if_pos (by omega), hz _ hi, getD_past (by rw [← hx.length]; omega)]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [check.prove.at_node_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable (L : Levels C B) {b : Usize} (h2 : 2 ≤ b.val) (h8 : b.val ≤ 8)
include L h2 h8
theorem at_node_spec {x : Slice T} {X} (hx : Are C.good C.el x.val X) (hl : X.length < 2 ^ 34) (m : Usize) (hm : m.val < 15) {w : Slice T}
    (hw : Are C.good C.el w.val (basisAt C.toChecks b.val (C.nodes m.val))) : check.prove.at_node B x b m w ⦃ u =>
      upto X.length b.val ≤ u.val.length ∧ (∀ a ∈ u.val, C.good a) ∧ ∀ i < upto X.length b.val,
        (u.val.map C.el).getD i 0 = (blend (basisAt C.toChecks b.val (C.nodes m.val)) (upto X.length b.val) X).getD i 0 ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  have lx := hx.length
  have lw : w.val.length = b.val := by simpa [basisAt] using hw.length
  unfold check.prove.at_node
  refine spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun size es => ?_
  have es : size.val = upto X.length b.val := by rw [es, upto, ← lx]; simp
  have s1 : size.val ≤ X.length := es ▸ upto_le _ (by omega)
  have s2 : X.length ≤ b.val * size.val := es ▸ le_mul_upto _ (by omega)
  have s3 : b.val * size.val ≤ 8 * size.val := Nat.mul_le_mul_right _ h8
  have s4 : size.val ≤ b.val * size.val := Nat.le_mul_of_pos_left _ (by omega)
  rw [← es]
  simp only [hz, bind_tc_ok]
  refine spec_bind (mul_ok W _ _ (by omega)) fun i1 e1 => spec_bind (fromElem_spec _ z (L.whole.clone z) i1) fun u eu => ?_
  have au : Are C.good C.el u.val (List.replicate i1.val 0) := eu ▸ are_replicate zero _
  refine spec_bind (Pₘ := fun r => r.val.length = i1.val ∧ (∀ a ∈ r.val, C.good a) ∧ ∀ i < size.val, (r.val.map C.el).getD i 0 =
    if m.val < b.val then 0 else (blend (basisAt C.toChecks b.val (C.nodes m.val)) size.val X).getD i 0) ?_ fun u1 ⟨l1, g1, v1⟩ => ?_
  · split
    · next c =>
      have c : b.val ≤ m.val := by simp at c; exact c.1
      unfold alloc.vec.Vec.index_mut
      simp only [bind_assoc]
      refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ u.slice
        (by have : u.slice.val.length = i1.val := au.length.trans (by simp)
            simp; omega)) ?_
      rintro ⟨s, back⟩ ⟨-, ls, eb⟩
      simp only [pure_bind]
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s x (by simpa using ls)) fun s1 e2 => ?_
      subst e2
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      have a2 : Are C.good C.el (back s1).val (X ++ List.replicate (i1.val - X.length) 0) := by
        have : (back s1).val = s1.val ++ u.val.drop X.length := by
          rw [eb]; show u.val.setSlice! 0 s1.val = _
          have := au.length
          simp only [List.length_replicate] at this
          simp [List.setSlice!, lx, this, show min X.length i1.val = X.length by omega, List.take_of_length_le lx.le]
        rw [this, ← List.drop_replicate]
        exact hx.append (au.drop _)
      have l2 : (back s1).val.length = i1.val := by rw [a2.length]; simp; omega
      refine spec_bind (L.whole.mix _ w size size a2.1 hw.1 (by omega) (by omega) le_rfl (by
        rw [l2, lw, e1]; obtain ⟨n, en⟩ : ∃ n, b.val = n + 1 := ⟨b.val - 1, by omega⟩
        rw [en, Nat.succ_mul]; simp)) fun s3 h3 => (spec_ok _).2 ⟨?_, h3.1, fun i hi => ?_⟩
      · simpa [mixed_length, l2] using h3.length
      · rw [if_neg (by omega), vec_mk_val, h3.2, a2.2, hw.2, mixed_getD _ _ _ (by simp; omega), if_pos hi, blend_getD _ _ hi]
        refine sum_congr rfl fun n _ => congrArg _ ?_
        by_cases d : n * size.val + i < X.length
        · exact List.getD_append _ _ _ _ d
        · rw [List.getD_append_right _ _ _ _ (by omega), getD_zeros, getD_past (by omega)]
    · next c =>
      refine (spec_ok _).2 ⟨by simpa using au.length, au.1, fun i hi => ?_⟩
      rw [au.2, getD_zeros, if_pos]
      by_contra d
      exact c (by simp; omega)
  refine spec_bind (Pₘ := fun r => r.val = if m.val < b.val then size.val else 0) (by split <;> simp_all) fun i2 e2 => ?_
  refine spec_mono (copy_block W hx m size i2 (by omega) (by omega) (by rw [e2]; split <;> omega) u1 (by rw [e2]; split <;> omega) g1
    fun i hi => ?_) fun r ⟨l3, g3, v3⟩ => ⟨by omega, g3, fun i hi => ?_⟩
  · have c : m.val < b.val := by by_contra d; rw [if_neg d] at e2; omega
    rw [if_pos c] at e2
    rw [v1 i (by omega), if_pos c]
  · rw [v3, e2]
    by_cases c : m.val < b.val
    · rw [if_pos c, if_pos hi, blend_node L.whole.nodes.1 (by omega) c hi]
    · rw [if_neg c, if_neg (by omega), v1 i hi, if_neg c]

variable {r : check.prove.Rows T} {y : Rows R} {k : ℕ}
theorem node_spec (h : Has C r y k) (hk : k < 2 ^ 54) {c p} (hc : Flat C c p) {w a} (ha : Is C.good C.el w a) (m : Usize) (hm : m.val < 15)
    {v : Slice T} (hv : Are C.good C.el v.val (basisAt C.toChecks b.val (C.nodes m.val))) : check.prove.node B r c w (b, m) v ⦃ r' =>
      Has C r' ((products C b.val m.val a p).foldl (fun r p => r.product p.1 p.2) y) (k + 2 ^ 34) ⦄ := by
  unfold check.prove.node
  have := hc.len
  refine spec_bind (at_node_spec W L h2 h8 (x := c.x.deref) (by simpa using hc.x) hc.len.2 m hm hv) fun u hu => ?_
  refine spec_bind (at_node_spec W L h2 h8 (x := c.y.deref) (by simpa using hc.y) (by omega) m hm hv) fun u' hu' => ?_
  rw [← hc.len.1] at hu'
  refine spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun n en => ?_
  have en : n.val = upto p.xw.length b.val := by rw [en, upto, ← hc.x.length]; simp
  have s1 : n.val ≤ p.xw.length := en ▸ upto_le _ (by omega)
  have lp : (products C b.val m.val a p).length = n.val := by rw [products_eq (by omega) _ hc.xs, en]; simp
  unfold check.prove.node_loop
  refine spec_bind (rows_loop (products C b.val m.val a p) (fun r p => r.product p.1 p.2) id (fun _ _ => True) _ _ n (by simp [lp]) 1 h trivial ?_ ?_)
    fun r1 h1 => spec_bind (L.whole.wipe_vec _) fun _ _ => spec_bind (L.whole.wipe_vec _) fun _ _ =>
      (spec_ok _).2 (h1.1.mono (by omega))
  · intro i it it' s j hj y' k' ei e hk' _ hs _
    have ei : i.val = j := by simpa using ei
    subst ei
    simp only [check.prove.node_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at (are_self (el := C.el) hu.2.1) i (by omega)) fun t ht => spec_bind (L.whole.times' ha ht) fun t1 ht1 => ?_
    refine spec_bind (vec_at (are_self (el := C.el) hu'.2.1) i (by omega)) fun t2 ht2 => ?_
    refine spec_bind (hs.product W L (by omega) ht1 ht2) ?_
    rintro ⟨_, r1⟩ ⟨-, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
    rw [hu.2.2 _ (by omega), hu'.2.2 _ (by omega)] at h1
    simpa only [products_eq (show 0 < b.val by omega) _ hc.xs, List.getElem_map, List.getElem_range, id] using h1
  · intro it it' s e
    simp only [check.prove.node_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

variable {γ : Type} {q : γ → Parts R} {sides : Slice (check.Side T)} {cs : List γ} (hc : List.Forall₂ (fun c p => Flat C c (q p)) sides.val cs)
  (hn : 0 < cs.length ∧ cs.length ≤ 32) {w : Slice T} {a : ℕ → R} (hw : Are C.good C.el w.val ((List.range cs.length).map a))
include hc hn hw
theorem nodes_spec (h : Has C r y k) (hk : k < 2 ^ 53) (m : Usize) (hm : m.val < 15) {v : alloc.vec.Vec T}
    (hv : Are C.good C.el v.val (basisAt C.toChecks b.val (C.nodes m.val))) :
    check.prove.level_loop0_loop0 B ⟨0#usize, sides.len⟩ r sides w b m v ⦃ r' => Has C r'
      ((cs.mapIdx fun s p => products C b.val m.val (a s) (q p)).flatten.foldl (fun r p => r.product p.1 p.2) y) (k + 2 ^ 39) ⦄ := by
  unfold check.prove.level_loop0_loop0
  rw [List.foldl_flatten]
  refine spec_mono (rows_loop (cs.mapIdx fun s p => products C b.val m.val (a s) (q p)) _ id (fun _ _ => True) _ _ _
    (by simp [hc.length_eq]) (2 ^ 34) h trivial ?_ ?_) fun r1 h1 => h1.1.mono (by simp; omega)
  · intro i it it' s j hj y' k' ei e hk' _ hs _
    have ei : i.val = j := by simpa using ei
    rw [List.length_mapIdx] at hj hk'
    simp only [check.prove.level_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (rel_at hc i ei hj) fun c h1 => spec_bind (slice_is hw i (by rw [hw.length]; simp; omega)) fun t ht => ?_
    rw [getD_range_map, if_pos (by omega), ei] at ht
    refine spec_bind (node_spec W L h2 h8 hs (by omega) h1 ht m hm (v := v.deref) (by simpa using hv)) fun r1 h1 =>
      (spec_ok _).2 ⟨_, rfl, by simpa using h1, trivial⟩
  · intro it it' s e
    simp only [check.prove.level_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem level_spec (h : Has C r y k) (hk : k < 2 ^ 52) {rest mask : Slice T} {e f} (he : Are C.good C.el rest.val e)
    (hf : Are C.good C.el mask.val f) (le : e.length = 2 * b.val - 2) (lf : f.length = 2 * b.val - 2) :
    check.prove.level B r sides w b rest mask ⦃ r' => Has C r' ((levelOf C cs q a b.val e f).foldl Rows.append y) (k + 2 ^ 44) ⦄ := by
  unfold check.prove.level check.prove.level_loop0
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i ei => spec_bind (Usize.sub_spec (by simp at ei ⊢; omega)) fun i1 e1 => ?_
  have e1 : i1.val = 2 * b.val - 1 := by simp at ei e1; omega
  have ll : (levelOf C cs q a b.val e f).length = 2 * b.val - 2 := by simp [levelOf]
  refine spec_mono (rows_loop (levelOf C cs q a b.val e f) _ id (fun _ _ => True) _ _ i1
    (by simp [ll]; omega) (2 ^ 40) h trivial ?_ ?_) fun r1 h1 => h1.1.mono (by omega)
  · intro m it it' s j hj y' k' em e' hk' _ hs _
    have em : m.val = 1 + j := by simpa using em
    simp only [check.prove.level_loop0.body, e', bind_tc_ok]
    refine spec_bind (L.whole.node m (by omega)) fun t ht => spec_bind (L.whole.basis b t (by omega) ht.1) fun v hv => ?_
    rw [ht.2] at hv
    refine spec_bind (nodes_spec W L h2 h8 hc hn hw hs (by omega) m (by omega) hv) fun r1 h1 => ?_
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun i2 e2 => ?_
    have e2 : i2.val = m.val - 1 := by simp at e2; omega
    refine spec_bind (slice_is he i2 (by rw [he.length]; omega)) fun t1 ht1 => ?_
    refine spec_bind (slice_is hw 0#usize (by rw [hw.length]; simpa using hn.1)) fun t2 ht2 => ?_
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun i3 e3 => ?_
    have e3 : i3.val = m.val - 1 := by simp at e3; omega
    refine spec_bind (slice_is hf i3 (by rw [hf.length]; omega)) fun t3 ht3 => spec_bind (L.whole.times' ht2 ht3) fun t4 ht4 => ?_
    refine spec_bind (L.whole.minus' ht1 ht4) fun t5 ht5 => spec_bind (h1.row W L (by omega) ht5) ?_
    rintro ⟨_, r2⟩ ⟨-, h2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
    rw [getD_range_map, if_pos (by simpa using hn.1), e2, e3] at h2
    simp only [levelOf, List.getElem_map, List.getElem_range', Nat.one_mul, ← em, Rows.append]
    exact h2.mono (by omega)
  · intro it it' s e
    simp only [check.prove.level_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.SeedEngineFirm.Prove.Told
