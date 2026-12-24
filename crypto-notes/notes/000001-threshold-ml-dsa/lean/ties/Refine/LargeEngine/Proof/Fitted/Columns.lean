import Refine.LargeEngine.Proof.Framed.Nodes
/-! # The columns of the others -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring} {F : Frame}

theorem cells_sum {rest w d k u : ℕ} (len : ℕ → ℕ) (val : ℕ → ℕ → ℕ → ℕ → ℤ) (hk : k < rest * w) (hu : u < d) :
    (∑ i ∈ range (rest * d), ∑ j ∈ range (len (i % d)), ∑ c ∈ range w,
      (Pi.single ((i / d * w + c) * d + i % d) (val (i / d) (i % d) j c) : ℕ → ℤ)) (k * d + u) = ∑ j ∈ range (len u), val (k / w) u j (k % w) := by
  have pos : 0 < w := Nat.pos_of_mul_pos_left (by omega : 0 < rest * w)
  simp only [Finset.sum_apply, single_at hu (Nat.mod_lt _ (Nat.zero_lt_of_lt hu))]
  rw [sum_eq_single (k / w * d + u) (fun i _ ne => sum_eq_zero fun j _ => sum_eq_zero fun c hc => if_neg fun e => ne ?_)
    fun e => absurd (mem_range.2 (index_lt (Nat.div_lt_of_lt_mul (mul_comm rest w ▸ hk)) hu)) e]
  · simp only [block_div _ hu, block_mod _ hu, and_true]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (k % w) (fun c hc ne => if_neg fun e => ne (by rw [← e, block_mod _ (mem_range.1 hc)]))
      fun e => absurd (mem_range.2 (Nat.mod_lt _ pos)) e, if_pos (Nat.div_add_mod' k w)]
  · rw [← e.1, ← e.2, block_div _ (mem_range.1 hc), Nat.div_add_mod']
/-- The columns that a table A of weights gives to a list of unknowns. -/
def columnsOf (ρ : Ring) (A : List (Pt ρ)) (rest nodes : ℕ) (U : List (Unknown ρ)) : Mat := ⟨rest * coords ρ, U.length, fun k u =>
  ∑ j ∈ range (U.getD u []).length, let e := (U.getD u []).getD j (0, 0); coord ρ (A.getD (k / coords ρ * nodes + e.1) 0 * e.2) (k % coords ρ)⟩
theorem columnsOf_val {U : List (Unknown ρ)} (lt : ∀ u ∈ U, ∀ e ∈ u, e.1 < (F.nodes ρ).length) {k u : ℕ} (hk : k < F.others * coords ρ)
    (hu : u < U.length) : ((columnsOf ρ (weightTable (F.nodes ρ) (restOf F ρ)) F.others (F.nodes ρ).length U).val k u : ZMod (pub ρ)) =
      (F.onColumns ρ U).val k u := by
  have hr : k / coords ρ < F.others := Nat.div_lt_of_lt_mul (mul_comm F.others _ ▸ hk)
  simp only [columnsOf, Frame.onColumns]
  rw [map_sum_range _ _ (0, 0), coord_sum, Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [weightTable_at _ _ (rest_length.symm ▸ hr) (lt _ (List.getD_eq_getElem _ _ hu ▸ List.getElem_mem hu) _
    (List.getD_eq_getElem _ _ (mem_range.1 hj) ▸ List.getElem_mem _)), rest_at hr, Frame.weight]
theorem entry_at {U : List (Unknown ρ)} {l : List (alloc.vec.Vec (Usize × Element))} (hu : AreUnknowns ρ l U) {nodes : ℕ}
    (lt : ∀ u ∈ U, ∀ e ∈ u, e.1 < nodes) {u k : ℕ} (h : u < U.length) (hk : k < l[u]!.val.length) :
    l[u]!.val[k]!.1.val = ((U.getD u []).getD k (0, 0)).1 ∧ IsElem ρ l[u]!.val[k]!.2 ((U.getD u []).getD k (0, 0)).2 ∧
      ((U.getD u []).getD k (0, 0)).1 < nodes := by
  have a := forall₂_at hu h []
  have hk' := hk.trans_eq a.length_eq
  exact ⟨(forall₂_at a hk' (0, 0)).1, (forall₂_at a hk' (0, 0)).2, lt _ (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h) _
    (List.getD_eq_getElem _ _ hk' ▸ List.getElem_mem _)⟩

/-- A matrix with these sizes, whose cells hold f. -/
def Filled (ρ : Ring) (rows cols : ℕ) (m : base.Matrix) (f : ℕ → ℤ) : Prop :=
  m.rows.val = rows ∧ m.cols.val = cols ∧ m.high.val = [] ∧ Cells ρ (rows * cols) m.at.val f
theorem columns_spec [L : Laws B ρ] (ne : ρ ≠ .Huge) {all : Slice Element} {A : List (Pt ρ)} (hA : AreElems ρ all.val A) (rest nodes : Usize)
    (lA : A.length = rest.val * nodes.val) (hr : rest.val ≤ 256) (hn : nodes.val ≤ 512) {l : Slice (alloc.vec.Vec (Usize × Element))}
    {U : List (Unknown ρ)} (hu : AreUnknowns ρ l.val U) (cap : U.length ≤ 2048) (lt : ∀ u ∈ U, ∀ e ∈ u, e.1 < nodes.val) :
    supply.columns B all (rest, nodes) l ⦃ r => IsMat ρ r (columnsOf ρ A rest.val nodes.val U) ∧ r.high.val = [] ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have big := @usize_big
  have := coords_le ρ
  have lu : l.len.val = U.length := by simpa using hu.length_eq
  have lu' : l.val.length = U.length := hu.length_eq
  have b1 : rest.val * coords ρ ≤ 256 * 8 := Nat.mul_le_mul hr this
  have b2 : rest.val * U.length ≤ 256 * 2048 := Nat.mul_le_mul hr cap
  have b3 : rest.val * coords ρ * U.length ≤ 256 * 8 * 2048 := Nat.mul_le_mul b1 cap
  have b4 : rest.val * nodes.val ≤ 256 * 512 := Nat.mul_le_mul hr hn
  unfold supply.columns supply.columns_loop0
  simp only [L.ring, ew, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i ei => spec_bind (Matrix.new_spec i l.len (by rw [ei, hw]; omega) (by omega))
    fun out ⟨ho, oh⟩ => spec_bind (Usize.mul_spec (by rw [lu]; omega)) fun n en => ?_
  have ho := ho ρ
  rw [ei, hw, lu] at ho
  rw [lu] at en
  refine spec_mono (add_loop (Filled ρ (rest.val * coords ρ) U.length) (fun i => ∑ j ∈ range (U.getD (i % U.length) []).length,
    ∑ c ∈ range (coords ρ), Pi.single ((i / U.length * coords ρ + c) * U.length + i % U.length)
      (let e := (U.getD (i % U.length) []).getD j (0, 0); coord ρ (A.getD (i / U.length * nodes.val + e.1) 0 * e.2) c)) _ _ _ 0
    ⟨ho.rows, ho.cols, oh, cells_of_zero ho oh⟩ (fun i it it' m g hi nx hm => ?_) fun it it' x nx => ?_) ?_
  · rw [en] at hi
    have pos : 0 < U.length := Nat.pos_of_mul_pos_left (by omega : 0 < rest.val * U.length)
    simp only [supply.columns_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.div_spec _ (by omega)) fun r er => spec_bind (Usize.rem_spec _ (by omega)) fun u eu => ?_
    rw [lu] at er eu
    have l1 : r.val < rest.val := er ▸ Nat.div_lt_of_lt_mul (mul_comm rest.val _ ▸ hi)
    have l2 : u.val < U.length := eu ▸ Nat.mod_lt _ pos
    simp only [sget l u (by omega), bind_tc_ok, ← er, ← eu]
    refine spec_bind ?_ fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold supply.columns_loop0_loop0
    rw [← (forall₂_at hu l2 []).length_eq]
    refine add_loop (Filled ρ _ _) _ _ l.val[u.val]!.len _ _ hm (fun k it it' m g hk nx hm => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.columns_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have hk : k.val < l.val[u.val]!.val.length := by simpa using hk
    obtain ⟨e1, e2, e3⟩ := entry_at hu lt l2 hk
    have l3 := index_lt l1 e3
    simp only [sget l u (by omega), vget _ k hk, bind_tc_ok, unc]
    refine spec_bind (Usize.mul_spec (by omega)) fun i1 h1 => spec_bind (Usize.add_spec (by omega)) fun i2 h2 => ?_
    rw [h1, e1] at h2
    simp only [sget all i2 (by rw [elems_length hA]; omega), bind_tc_ok]
    refine spec_bind (points.mul_spec B ne _ _ _ _ (elems_at hA (by omega)) e2) fun term ht => spec_bind ?_ fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold supply.columns_loop0_loop0_loop0
    rw [h2] at ht
    rw [show range (coords ρ) = range w.val by rw [hw]]
    refine add_loop (Filled ρ _ _) _ _ w _ _ hm (fun c it it' m g hc nx ⟨m1, m2, m3, m4⟩ => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.columns_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have l4 := index_lt l1 (hw ▸ hc)
    have l5 := index_lt l4 l2
    refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun j1 h1 => spec_bind (Usize.add_spec (by rw [h1, hw]; omega)) fun j2 h2 =>
      spec_bind (Usize.mul_spec (by rw [h2, h1, hw, m2]; omega)) fun j3 h3 => ?_
    rw [h2, h1, hw, m2] at h3
    refine spec_bind (Usize.add_spec (by omega)) fun p ep => ?_
    rw [h3] at ep
    simp only [vget m.at p (by rw [m4.1]; omega), vmut m.at p (by rw [m4.1]; omega), aget term c (show _ < 8 by omega), bind_tc_ok,
      Std.uncurry_apply_pair]
    refine spec_bind (L.add ne _ _ _ _ (m4.at (by omega)) (elem_at ht (by omega))) fun _ h => (spec_ok _).2 ⟨_, rfl, m1, m2, m3, ?_⟩
    rw [← ep, alloc.vec.Vec.set_val_eq]
    exact m4.add (by omega) h
  · simp only [supply.columns_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rintro m ⟨m1, m2, m3, m4⟩
    refine ⟨m4.mat (M := columnsOf ρ A rest.val nodes.val U) m1 m2 ho.caps m3 fun r hr c hc => congrArg _ ?_, m3⟩
    rw [zero_add, en]
    exact cells_sum (fun u => (U.getD u []).length) (fun r u j c => let e := (U.getD u []).getD j (0, 0)
      coord ρ (A.getD (r * nodes.val + e.1) 0 * e.2) c) hr hc

/-- One turn that copies the weights of the free points. -/
theorem free_turn {T : Type} {R : T → Pt ρ → Prop} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : Valid F.t)
    {all : alloc.vec.Vec T} (hA : List.Forall₂ R all.val (weightTable (F.nodes ρ) (restOf F ρ))) {n s i : Usize} (hn : n.val = (F.nodes ρ).length)
    (hs : s.val = slotsOf F.t F.κ) (hi : i.val < F.others) {x : alloc.vec.Vec T} {it : Span}
    (hx : List.Forall₂ R x.val ([] ++ (List.range i.val).flatMap fun r => (List.range F.free).map fun i => F.weight ρ r (slotsOf F.t F.κ + i))) :
    (do let i2 ← i * n
        let i3 ← i2 + s
        let i4 ← i + 1#usize
        let i6 ← i4 * n
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) all ⟨i3, i6⟩
        let x' ← alloc.vec.Vec.extend_from_slice inst x y
        ok (cont (it, x')) : Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) ⦃ r => ∃ x', r = cont (it, x') ∧
      List.Forall₂ R x'.val (([] ++ (List.range i.val).flatMap fun r => (List.range F.free).map fun i => F.weight ρ r (slotsOf F.t F.κ + i)) ++
        (List.range F.free).map fun k => F.weight ρ i.val (slotsOf F.t F.κ + k)) ⦄ := by
  have := sizes v
  have big := @usize_big
  have ln := Informs.nodes_length (σ := ρ) (F := F)
  have la := hA.length_eq
  have lx := hx.length_eq
  rw [weightTable_length, rest_length, ← hn] at la
  simp only [List.nil_append, List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul] at lx
  have b1 : F.others * n.val ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
  have b2 := succ_mul_le (n := n.val) hi
  have b3 : i.val * F.free ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by omega)) fun i3 e3 =>
    spec_bind (Usize.add_spec (by simp; omega)) fun i4 e4 => ?_
  have e4 : i4.val * n.val = i.val * n.val + n.val := by rw [e4]; simp [Nat.succ_mul]
  refine spec_bind (Usize.mul_spec (by omega)) fun i6 e6 => spec_bind (alloc.vec.Vec.index_Range_spec all ⟨i3, i6⟩
    ((UScalar.le_equiv ..).2 (by dsimp only; omega)) (by simp; omega)) fun y ⟨ey, ly⟩ =>
    spec_bind (extend_spec' inst hc x y (by simp at ly; omega)) fun x' e => (spec_ok _).2 ⟨_, rfl, e ▸ List.rel_append hx ?_⟩
  rw [ey]
  refine Eq.mp (congrArg _ (Eq.symm ?_)) (List.forall₂_take (i6.val - i3.val) (List.forall₂_drop i3.val hA))
  refine List.ext_getElem (by simp [weightTable_length, rest_length, ← hn]; omega) fun k h1 h2 => ?_
  have hk : k < F.free := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, e3, e2, hn, hs, add_assoc,
    weightTable_at _ _ (rest_length.symm ▸ hi) (by omega), rest_at hi, Frame.weight]

end Refine.LargeEngine.Proof.Frames
