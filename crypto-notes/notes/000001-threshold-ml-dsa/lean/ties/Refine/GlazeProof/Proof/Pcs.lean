import Refine.GlazeProof.Proof.PcsRows
import Refine.GlazeProof.Proof.Merkle
/-! # The opening of the block's commitment -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

theorem part_part {α : Type} (l : List α) (a n b m : ℕ) (h : b + m ≤ n) : part (part l a n) b m = part l (a + b) m := by
  unfold part
  rw [List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
theorem nats_get {l : List Usize} {i : ℕ} (h : i < l.length) : (nats l).getD i 0 = l[i].val := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [nats]

/-- The digest of the n-th opened leaf, at position p. -/
def leafAt (L : Level) (c : Bytes) (M : Message) (γ : List (List F)) (e : List F) (n p : ℕ) : Bytes :=
  digest cshake L "glaze-proof/leaf" (encodeString c ++ le 4 p ++ elements (leafValues L M e γ n (point p)) ++
    part M.salts (n * L.salt) L.salt)

theorem leaves_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (test v vbar cols : Slice field.Fp) (salts : Slice U8) (ht : Holds test.val M.test) (hv : Holds v.val M.v)
    (hb : Holds vbar.val M.vbar) (hc : Holds cols.val M.cols) (hsalt : bytes salts.val = M.salts)
    (gamma : Slice Fps) (γ : List (List F)) (hγ : Rows gamma.val γ) (sγ : Sized γ L.tests L.nr)
    (points : Slice field.Fp) (e : List F) (he : Holds points.val e) (le : e.length = L.points)
    (vinv : Slice Fps) (hi : IsSquare vinv.val (powers L e)⁻¹)
    (positions : Slice Usize) (hp : Positions L (nats positions.val)) (h : pcs.Hashers) (c : Bytes) (hh : HashersIs h L c) :
    pcs.leaves sh test v vbar cols salts gamma points vinv positions h ⦃ r => r.val.map (used L.hash) =
      (List.range L.queries).map fun n => leafAt L c M γ e n ((nats positions.val).getD n 0) ⦄ := by
  have big := @usize_big
  have q2 := hL.queries.2
  have s2 := hL.salt
  have e3 := hs.beta
  have e4 := hs.mu
  have e5 := hh.salt
  have lp : positions.val.length = L.queries := by simpa using hp.1
  have lc : cols.val.length = L.queries * 64 := hc.length.trans sM.cols
  have ls : salts.val.length = L.queries * L.salt := by rw [← sM.salts, ← hsalt, bytes_length]
  unfold pcs.leaves pcs.Shape.column_len
  step as ⟨width, hw⟩
  rw [e3, e4] at hw
  unfold pcs.leaves_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec Digest) => r.val.map (used L.hash) =
      (List.range j).map fun n => leafAt L c M γ e n ((nats positions.val).getD n 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' r hn en h1
    have hn : n.val < L.queries := by rw [← lp]; simpa using hn
    have lr : r.val.length = n.val := by simpa using congrArg List.length h1
    have b1 : (n.val + 1) * L.salt ≤ L.queries * L.salt := Nat.mul_le_mul_right _ hn
    have b2 : L.queries * L.salt ≤ 64 * 64 := Nat.mul_le_mul q2 s2
    have b3 : (n.val + 1) * L.salt = n.val * L.salt + L.salt := Nat.succ_mul _ _
    simp only [pcs.leaves_loop.body, en, bind_tc_ok]
    step as ⟨p, hp1⟩
    have pv : (nats positions.val).getD n.val 0 = p.val := by rw [nats_get (by omega), hp1]
    have pb : p.val < 2 ^ 13 := hp.2.2 _ (by
      rw [← pv, List.getD_eq_getElem _ _ (by simp; omega)]; exact List.getElem_mem _)
    step with point_spec sh L hs p pb as ⟨x, cx, hx⟩
    have m1 : n.val * width.val ≤ Usize.max := by rw [hw]; omega
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    have m2 : a2.val * width.val ≤ Usize.max := by rw [hw]; omega
    step as ⟨a3, ha3⟩
    rw [hw] at ha1 ha3
    step as ⟨s, hs1, hs2⟩
    have hs' : Holds s.val (part M.cols (n.val * 64) 64) := by
      rw [hs1, show n.val * 64 = a1.val by omega]; exact Holds.part hc _ _ _ (by omega)
    have ls' : (part M.cols (n.val * 64) 64).length = 64 := by
      rw [← hs'.length, hs1, List.slice, List.length_take, List.length_drop]; omega
    step with rows_at_spec L hL sh hs M sM v vbar points hv hb e he le vinv hi s _ hs' ls' x cx
      (fun j hj => hx ▸ point_off _ j hj) as ⟨rows, lrows, hrows⟩
    step with add_masks_spec L hL sh hs test _ ht sM.test gamma γ hγ sγ x cx rows _ hrows (hrows.length.symm.trans lrows)
      as ⟨all, hall⟩
    step as ⟨p', hp'⟩
    obtain rfl : p' = p := hp'.trans hp1.symm
    have m3 : n.val * h.salt.val ≤ Usize.max := by rw [e5]; omega
    step as ⟨a5, ha5⟩
    step as ⟨a6, ha6⟩
    have m4 : a6.val * h.salt.val ≤ Usize.max := by rw [e5, ha6]; omega
    step as ⟨a7, ha7⟩
    rw [e5] at ha5 ha7
    rw [ha6] at ha7
    step as ⟨sl, hsl, hsl2⟩
    step with leaf_spec h L hL.hash c hh p' (by omega) (alloc.vec.Vec.deref all) _ (Holds.deref hall) sl as ⟨d, hd⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', List.range_succ, List.map_append, List.map_append, h1, List.map_singleton, List.map_singleton, hd, pv, leafAt, hx]
    have e6 : bytes sl.val = part M.salts (n.val * L.salt) L.salt := by
      rw [hsl, List.slice, bytes_take, bytes_drop, hsalt, part, ha5, show a7.val - n.val * L.salt = L.salt by omega]
    have e7 : ((List.range 4).flatMap fun k => layer L M e (part (part M.cols (n.val * 64) 64) (k * 16) 16) (point p'.val) k) =
        (List.range 4).flatMap fun k => layer L M e (part M.cols ((n.val * 4 + k) * 16) 16) (point p'.val) k := by
      refine List.flatMap_congr fun k hk => ?_
      have := List.mem_range.1 hk
      rw [part_part _ _ _ _ _ (by omega), show n.val * 64 + k * 16 = (n.val * 4 + k) * 16 by ring]
    rw [e6, e7, leafValues]
  · rintro it it' r en h1
    simp only [pcs.leaves_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [h1, ← lp]; simp

theorem columns_facts (L : Level) (hL : Small L) (j : ℕ) :
    1 ≤ L.columns j ∧ L.columns j ≤ 16 ∧ L.degree j + 1 ≤ 16 * L.columns j + L.points := by
  have := hL.points
  unfold Level.columns Level.degree Level.d1 Level.d2 Level.dRow
  split_ifs <;> omega
theorem first_le (L : Level) (j : ℕ) (hj : j < L.polys) : L.first j + L.columns j ≤ L.nu := by
  unfold Level.nu Level.first
  rw [← sum_range_succ]
  exact sum_le_sum_of_subset (range_subset_range.2 hj)

theorem value_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (v : Slice field.Fp) (hv : Holds v.val M.v) (e : List F) (i j : Usize) (hi : i.val < L.points) (hj : j.val < L.polys)
    (em inv : field.Fp) (c1 : Canon em) (c2 : Canon inv) (h1 : fp em = e.getD i.val 0 ^ 16) (h2 : fp inv = (e.getD i.val 0)⁻¹) :
    pcs.value sh v i j em inv ⦃ r => Canon r ∧ fp r = value L M e i.val j.val ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have n2 := hL.nu
  have e1 := hs.nu
  have e2 := hs.lp
  have e3 := hs.mu
  obtain ⟨k1, k2, k3⟩ := columns_facts L hL j.val
  have k4 := first_le L j.val hj
  have lv : v.val.length = L.points * L.nu := hv.length.trans sM.v
  have l1 : sh.first.val.length = L.polys := by simpa using congrArg List.length hs.first
  have l2 : sh.cols.val.length = L.polys := by simpa using congrArg List.length hs.cols
  have l3 : sh.degs.val.length = L.polys := by simpa using congrArg List.length hs.degs
  have v1 : (sh.first.val[j.val]'(by omega)).val = L.first j.val := by
    rw [← nats_get (by omega), hs.first, getD_range_map _ _ _ _ hj]
  have v2 : (sh.cols.val[j.val]'(by omega)).val = L.columns j.val := by
    rw [← nats_get (by omega), hs.cols, getD_range_map _ _ _ _ hj]
  have v3 : (sh.degs.val[j.val]'(by omega)).val = L.degree j.val := by
    rw [← nats_get (by omega), hs.degs, getD_range_map _ _ _ _ hj]
  have b1 : (i.val + 1) * L.nu ≤ L.points * L.nu := Nat.mul_le_mul_right _ hi
  have b2 : L.points * L.nu ≤ 16 * 1024 := Nat.mul_le_mul p2 n2
  have b3 : (i.val + 1) * L.nu = i.val * L.nu + L.nu := Nat.succ_mul _ _
  have m1 : i.val * sh.nu.val ≤ Usize.max := by rw [e1]; omega
  have shift : pcs.Shape.shift sh j ⦃ r => r.val = 16 * L.columns j.val + L.points - (L.degree j.val + 1) ⦄ := by
    unfold pcs.Shape.shift
    step as ⟨a, ha⟩
    have ha' : a.val = L.columns j.val := by rw [ha, v2]
    have m2 : sh.mu.val * a.val ≤ Usize.max := by rw [e3]; omega
    step as ⟨a1, ha1⟩
    rw [e3] at ha1
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    have ha3' : a3.val = L.degree j.val := by rw [ha3, v3]
    step as ⟨a4, ha4⟩
    step as ⟨a5, ha5⟩
    omega
  unfold pcs.value
  step as ⟨a1, ha1⟩
  rw [e1] at ha1
  step as ⟨a2, ha2⟩
  have ha2' : a2.val = L.first j.val := by rw [ha2, v1]
  step as ⟨a, ha⟩
  step as ⟨a3, ha3⟩
  have ha3' : a3.val = L.columns j.val := by rw [ha3, v2]
  step as ⟨last, hl⟩
  step with shift as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  step as ⟨down, cd, hd⟩
  step as ⟨a6, ha6⟩
  step as ⟨s, hs1, hs2⟩
  have hs' : Holds s.val (part M.v a.val last.val) := by rw [hs1]; exact Holds.part hv _ _ _ ha6
  step with eval_spec s em _ hs' c1 as ⟨f, cf, hf⟩
  step as ⟨a7, ha7⟩
  step as ⟨f1, hf1⟩
  have cf1 : Canon f1 := hf1 ▸ hv.canon (by omega)
  step as ⟨a8, ha8⟩
  step as ⟨f2, cf2, hf2⟩
  step as ⟨f3, cf3, hf3⟩
  step as ⟨f4, cf4, hf4⟩
  step as ⟨r, cr, hr⟩
  refine ⟨cr, ?_⟩
  rw [hr, hf, hf4, hf3, hf2, hd, hf1, hv.get, h1, h2, ha8, ha5, usize_cast_u64, usize_cast_u64, ha4, ha7, value,
    show a.val = i.val * L.nu + L.first j.val by omega, show last.val = L.columns j.val - 1 by omega, inv_pow, div_eq_mul_inv]

theorem values_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (v : Slice field.Fp) (hv : Holds v.val M.v) (points : Slice field.Fp) (e : List F) (he : Holds points.val e) (pe : Points L e) :
    pcs.values sh v points ⦃ r =>
      Holds r.val ((List.range L.points).flatMap fun i => (List.range L.polys).map (value L M e i)) ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have r2 := hL.reps
  have e3 := hs.mu
  have np : L.polys = 146 + 2 * L.reps := rfl
  have lp : points.val.length = L.points := he.length.trans pe.1
  have l3 : sh.degs.val.length = L.polys := by simpa using congrArg List.length hs.degs
  have b0 : L.points * L.polys ≤ 16 * 178 := Nat.mul_le_mul p2 (by omega)
  have nz : ∀ a ∈ e, a ≠ 0 := fun a ha h0 => by have := pe.2.2 a ha; simp [h0] at this
  unfold pcs.values
  have m0 : points.len.val * sh.degs.len.val ≤ Usize.max := by simp [lp, l3]; omega
  step as ⟨cap, hcap⟩
  step with alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone points (fun _ _ => rfl) as ⟨inv0, hinv0⟩
  step with deref_mut_spec inv0 as ⟨s, back, hs1, hback⟩
  have hs' : Holds s.val e := by rw [hs1]; subst hinv0; exact he
  step with batch_inverse_spec s hs' as ⟨s1, hs2⟩
  rw [inverses_of nz] at hs2
  have hinv : Holds (back s1).val (e.map (·⁻¹)) := by rw [hback]; exact hs2
  generalize back s1 = inv at hinv
  have li : inv.val.length = L.points := by simpa [pe.1] using hinv.length
  unfold pcs.values_loop0
  refine index_loop _ (fun j (r : Fps) => Holds r.val ((List.range j).flatMap fun i => (List.range L.polys).map (value L M e i)))
    _ _ _ _ (by simp) (by simpa using Holds.nil) ?_ ?_
  · rintro i it it' r hi en h1
    have hi : i.val < L.points := by rw [← lp]; simpa using hi
    have lr : r.val.length = i.val * L.polys := by simpa [List.length_flatMap] using h1.length
    have b1 : (i.val + 1) * L.polys ≤ L.points * L.polys := Nat.mul_le_mul_right _ hi
    have b3 : (i.val + 1) * L.polys = i.val * L.polys + L.polys := Nat.succ_mul _ _
    simp only [pcs.values_loop0.body, en, bind_tc_ok]
    step as ⟨f, hf⟩
    have cf : Canon f := hf ▸ he.canon (by omega)
    step as ⟨a, ha⟩
    step as ⟨em, cem, hem⟩
    rw [ha, usize_cast_u64, e3, hf, he.get] at hem
    have inner : pcs.values_loop0_loop0 ⟨0#usize, sh.degs.len⟩ sh.lp sh.mu sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr
        sh.queries sh.eta sh.log_n sh.lvcs v r inv i em ⦃ r' => Holds r'.val (((List.range i.val).flatMap fun i =>
          (List.range L.polys).map (value L M e i)) ++ (List.range L.polys).map (value L M e i.val)) ⦄ := by
      unfold pcs.values_loop0_loop0
      refine index_loop _ (fun j (r' : Fps) => Holds r'.val (((List.range i.val).flatMap fun i =>
          (List.range L.polys).map (value L M e i)) ++ (List.range j).map (value L M e i.val)))
        _ _ _ _ (by simp) (by simpa using h1) ?_ ?_
      · rintro j jt jt' r' hj en' h2
        have hj : j.val < L.polys := by rw [← l3]; simpa using hj
        have lr' : r'.val.length = i.val * L.polys + j.val := by simpa [List.length_flatMap] using h2.length
        simp only [pcs.values_loop0_loop0.body, en', bind_tc_ok]
        step as ⟨g, hg⟩
        have cg : Canon g := hg ▸ hinv.canon (by omega)
        have vg : fp g = (e.getD i.val 0)⁻¹ := by
          rw [hg, hinv.get, List.getD_eq_getElem _ _ (by simp [pe.1, hi]), List.getElem_map,
            List.getD_eq_getElem _ _ (by simp [pe.1, hi])]
        step with value_spec L hL sh hs M sM v hv e i j hi hj em g cem cg hem vg as ⟨y, cy, hy⟩
        step as ⟨r2, hr2⟩
        refine ⟨_, rfl, ?_⟩
        rw [hr2, List.range_succ, List.map_append, ← List.append_assoc]
        exact h2.push cy hy
      · rintro jt jt' r' en' h2
        simp only [pcs.values_loop0_loop0.body, en', bind_tc_ok]
        refine (spec_ok _).2 ⟨r', rfl, ?_⟩
        simpa [l3] using h2
    step with inner as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append]
    simpa using hr'
  · rintro it it' r en h1
    simp only [pcs.values_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    simpa [lp] using h1

/-- The test of two digests on their first n bytes. -/
theorem differ (a b : Digest) (n : Usize) (hn : n.val ≤ 64) {β : Type} (f : Bool → Result β) (post : β → Prop)
    (h : f (decide (used n.val a ≠ used n.val b)) ⦃ post ⦄) : (do
      let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ a.to_slice
      let t ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ b.to_slice
      let c ← core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t
      f c) ⦃ post ⦄ := by
  step as ⟨s, hs, _⟩
  step as ⟨t, ht, _⟩
  rw [ne_of_eq _ (slice_eq s t), bind_tc_ok]
  convert h using 2
  rw [hs, ht]
  simp [used, ← bytes_take, List.slice]

@[step] theorem pcs_check_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (view : pcs.View) (root : used L.hash view.root = M.root) (test : Holds view.test.val M.test) (v : Holds view.v.val M.v)
    (vbar : Holds view.vbar.val M.vbar) (cols : Holds view.cols.val M.cols) (salts : bytes view.salts.val = M.salts)
    (nodes : view.nodes.val.map (used L.hash) = M.nodes) (gamma : Slice Fps) (γ : List (List F)) (hγ : Rows gamma.val γ)
    (sγ : Sized γ L.tests L.nr) (points : Slice field.Fp) (e : List F) (he : Holds points.val e) (pe : Points L e)
    (positions : Slice Usize) (hp : Positions L (nats positions.val)) (h : pcs.Hashers) (c : Bytes) (hh : HashersIs h L c) :
    pcs.check sh view gamma points positions h ⦃ r => (r.isSome ↔ Opens cshake L c M γ e (nats positions.val)) ∧
      ∀ x ∈ r, Holds x.val ((List.range L.points).flatMap fun i => (List.range L.polys).map (value L M e i)) ⦄ := by
  have q2 := hL.queries.2
  have lp : positions.val.length = L.queries := by simpa using hp.1
  have ln : view.nodes.val.length ≤ L.queries * 13 := by rw [← List.length_map (used L.hash), nodes]; exact sM.nodes.1
  unfold pcs.check
  step with power_rows_spec L hL points e sh.mu sh.lp he pe.1 hs.mu hs.lp as ⟨vm, hvm⟩
  step with invert_spec (alloc.vec.Vec.deref vm) (powers L e) (Rows.deref hvm) (powers_det L e pe) as ⟨vinv, o, ho, hvinv⟩
  subst ho
  refine try_some ?_
  step with leaves_spec L hL sh hs M sM view.test view.v view.vbar view.cols view.salts test v vbar cols salts gamma γ hγ sγ
    points e he pe.1 (alloc.vec.Vec.deref vinv) (Rows.deref hvinv) positions hp h c hh as ⟨lv, hlv⟩
  have ll : lv.val.length = L.queries := by simpa using congrArg List.length hlv
  step with root_from_spec L hL h.node hh.node positions hp (alloc.vec.Vec.deref lv) view.nodes (by simp [ll, lp])
    (by simp only [Slice.length]; omega) sh.log_n hs.log_n as ⟨o, ho⟩
  have opens : (∃ d ∈ o, used L.hash d = M.root) ↔ Opens cshake L c M γ e (nats positions.val) := by
    rw [ho, Opens, nodes, deref_val, hlv]
    congr! 1
    refine List.ext_getElem (by simp [lp]) fun n h1 h2 => ?_
    have hn : n < L.queries := by simpa [lp] using h1
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_zipIdx, zero_add, leafAt]
    rw [List.getD_eq_getElem _ _ (by simpa [lp] using hn)]
  cases o with
  | none =>
    refine try_none rfl ((spec_ok _).2 ⟨?_, by simp⟩)
    rw [← opens]; simp
  | some d =>
    refine try_some ?_
    have ho' := hh.node.2
    refine differ d view.root h.node.out (by rw [ho']; exact hL.hash) _ _ ?_
    rw [ho', root]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left'] at opens
    split
    · rename_i c1
      refine (spec_ok _).2 ⟨?_, by simp⟩
      rw [← opens]; simpa using c1
    · rename_i c1
      step with values_spec L hL sh hs M sM view.v v points e he pe as ⟨y, hy⟩
      exact ⟨by rw [← opens]; simpa using c1, by simpa using hy⟩

end Refine.Glaze.Argument
