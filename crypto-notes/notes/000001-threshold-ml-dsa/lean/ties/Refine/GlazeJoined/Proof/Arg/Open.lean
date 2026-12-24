import Refine.GlazeJoined.Proof.Arg.Rows
import Refine.GlazeJoined.Proof.Arg.Merkle
import Refine.GlazeJoined.Proof.Arg.Draws
/-! # The opening of the block's commitment -/
noncomputable section
namespace Refine.GlazeJoined.Opening
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Glaze hiding Sized
open Glaze.Argument (Fps Rows Sized IsSquare eval lagrange part used getD_range_map dot_spec eval_spec weights_spec rows_loop powers_spec range_ofFn
  invert_spec Holds.part Holds.deref Rows.deref Rows.get Rows.length deref_mut_spec nats_get part_part differ)

/-- No point of the coset is one of the numbers 1 to 128. -/
theorem coset_off : ∀ j < 128, ((j + 1 : ℕ) ^ 16384 % 16476570255361 ≠ (7 ^ 1000003 % 16476570255361) ^ 16384 % 16476570255361) := by
  decide +kernel
theorem point_off (p j : ℕ) (hj : j < 128) : point p ≠ (j + 1 : ℕ) := fun c => by
  have no := coset_off j hj
  have one : ((148483674554 : F) ^ 8) ^ 16384 = 1 := by
    rw [← pow_mul, show 8 * 16384 = 2 ^ 16 * 2 by norm_num, pow_mul, root_half]; norm_num
  have e := congrArg (· ^ 16384) c
  rw [point, Glaze.Argument.shift_eq] at e
  generalize 7 ^ 1000003 % 16476570255361 = g at e no
  simp only [mul_pow] at e
  rw [pow_right_comm ((148483674554 : F) ^ 8), one, one_pow, mul_one, ← Nat.cast_pow, ← Nat.cast_pow] at e
  exact no ((ZMod.natCast_eq_natCast_iff' _ _ Moulin.P).1 e.symm)

variable {su : glaze_joined.argument.Setup} {L : Sizes} {pairs : List (ℕ × ℕ)} (H : SetupIs su L pairs) (V W : List F) (sM : Long L V W)
include H
/-- The digest of the n-th opened leaf, at position p. -/
def leafAt (L : Sizes) (c : Bytes) (γ : List (List F)) (e T V W C : List F) (n p : ℕ) : Bytes :=
  treeLeaf cshake L c p (leafValues L γ e T V W (part C (n * (L.layers * 17)) (L.layers * 17)) (point p))
include sM in
theorem leaves_spec (test v vbar cols : Slice field.Fp) (salts : Slice U8) (T C : List F) (ht : Holds test.val T) (lt : T.length = L.tests * L.span)
    (hv : Holds v.val V) (hb : Holds vbar.val W) (hc : Holds cols.val C) (lC : C.length = L.positions * (L.layers * 17)) (hsalt : salts.val = [])
    (gamma : Slice Fps) (γ : List (List F)) (hγ : Rows gamma.val γ) (sγ : Sized γ L.tests L.lines)
    (points : Slice field.Fp) (e : List F) (he : Holds points.val e) (le : e.length = L.points)
    (vinv : Slice Fps) (hi : IsSquare vinv.val (powers L e)⁻¹) (positions : Slice Usize) (lp : positions.val.length = L.positions)
    (hp : ∀ x ∈ positions.val, x.val < 2 ^ 14) (h : pcs.Hashers) (c : Bytes) (hh : HashersIs h L c) :
    pcs.leaves su.shape test v vbar cols salts gamma points vinv positions h ⦃ r => r.val.map (used L.hash) =
      (List.range L.positions).map fun n => leafAt L c γ e T V W C n ((nats positions.val).getD n 0) ⦄ := by
  have big := @usize_big
  have hL := H.fine.bounds
  have hs := H.shape
  have q2 := hL.positions.2
  have y2 := hL.layers
  have e3 := hs.beta
  have e4 := hs.mu
  have e5 := hh.salt
  have lc : cols.val.length = L.positions * (L.layers * 17) := hc.length.trans lC
  unfold pcs.leaves pcs.Shape.column_len
  have m0 : su.shape.beta.val * su.shape.mu.val ≤ Usize.max := by rw [e4]; omega
  step as ⟨width, hw⟩
  rw [e3, e4] at hw
  unfold pcs.leaves_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec Digest) => r.val.map (used L.hash) =
      (List.range j).map fun n => leafAt L c γ e T V W C n ((nats positions.val).getD n 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' r hn en h1
    have hn : n.val < L.positions := by rw [← lp]; simpa using hn
    have lr : r.val.length = n.val := by simpa using congrArg List.length h1
    have b1 : (n.val + 1) * (L.layers * 17) ≤ L.positions * (L.layers * 17) := Nat.mul_le_mul_right _ hn
    have b2 : L.positions * (L.layers * 17) ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have b3 : (n.val + 1) * (L.layers * 17) = n.val * (L.layers * 17) + L.layers * 17 := Nat.succ_mul _ _
    simp only [pcs.leaves_loop.body, en, bind_tc_ok]
    step as ⟨p, hp1⟩
    have pv : (nats positions.val).getD n.val 0 = p.val := by rw [nats_get (by omega), hp1]
    have pb : p.val < 2 ^ 14 := hp _ (hp1 ▸ List.getElem_mem _)
    step with point_spec H p pb as ⟨x, cx, hx⟩
    have m1 : n.val * width.val ≤ Usize.max := by rw [hw]; omega
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    have m2 : a2.val * width.val ≤ Usize.max := by rw [hw, ha2]; omega
    step as ⟨a3, ha3⟩
    rw [hw] at ha1 ha3
    rw [ha2] at ha3
    step as ⟨s, hs1, hs2⟩
    have hs' : Holds s.val (part C (n.val * (L.layers * 17)) (L.layers * 17)) := by
      rw [hs1, ← ha1]; exact Holds.part hc _ _ _ (by omega)
    have ls' : (part C (n.val * (L.layers * 17)) (L.layers * 17)).length = L.layers * 17 := by
      rw [← hs'.length, hs1, List.slice, List.length_take, List.length_drop]; omega
    step with rows_at_spec L hL su.shape hs V W sM v vbar points hv hb e he le vinv hi s _ hs' ls' x cx
      (fun j hj => hx ▸ point_off _ j hj) as ⟨rows, lrows, hrows⟩
    step with add_masks_spec L hL su.shape hs test _ ht lt gamma γ hγ sγ x cx rows _ hrows (hrows.length.symm.trans lrows) as ⟨all, hall⟩
    step as ⟨p', hp'⟩
    obtain rfl : p' = p := hp'.trans hp1.symm
    have m3 : n.val * h.salt.val ≤ Usize.max := by rw [e5]; omega
    step as ⟨a5, ha5⟩
    step as ⟨a6, ha6⟩
    have m4 : a6.val * h.salt.val ≤ Usize.max := by rw [e5]; omega
    step as ⟨a7, ha7⟩
    rw [e5, mul_zero] at ha5 ha7
    step as ⟨sl, hsl, hsl2⟩
    step with tree_leaf_spec H.fine hh p' (by omega) (alloc.vec.Vec.deref all) _ (Holds.deref hall) sl (by rw [hsl, hsalt]; simp [List.slice]) as ⟨d, hd⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', List.range_succ, List.map_append, List.map_append, h1, List.map_singleton, List.map_singleton,
      Padded.used' ⟨hd, short_length ..⟩, pv, leafAt, hx]
    rfl
  · rintro it it' r en h1
    simp only [pcs.leaves_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [h1, ← lp]; simp

theorem value_runs (v : Slice field.Fp) (hv : Holds v.val V) (lV : V.length = L.points * L.columns) (i j : Usize) (hi : i.val < L.points)
    (hj : j.val < L.rows + 1 + L.mixes) (em inv : field.Fp) (c1 : Canon em) (c2 : Canon inv) : pcs.value su.shape v i j em inv ⦃ _ => True ⦄ := by
  have big := @usize_big
  obtain ⟨-, b1, -, p2, m2, -, -, -, b8, b9, -, b11, -, -, -⟩ := H.fine.bounds
  obtain ⟨d1, d2, d3⟩ := H.shape.at H.fine
  have e1 := H.shape.nu
  have e2 := H.shape.lp
  have e3 := H.shape.mu
  have lv : v.val.length = L.points * L.columns := hv.length.trans lV
  have l1 : su.shape.first.val.length = L.rows + 1 + L.mixes := by simpa using congrArg List.length d3
  have l2 : su.shape.cols.val.length = L.rows + 1 + L.mixes := by simpa using congrArg List.length d2
  have l3 : su.shape.degs.val.length = L.rows + 1 + L.mixes := by simpa using congrArg List.length d1
  have v1 : (su.shape.first.val[j.val]'(by omega)).val = firstAt L j.val := by rw [← nats_get (by omega), d3, getD_range_map _ _ _ _ hj]
  have v2 : (su.shape.cols.val[j.val]'(by omega)).val = colAt L j.val := by rw [← nats_get (by omega), d2, getD_range_map _ _ _ _ hj]
  have v3 : (su.shape.degs.val[j.val]'(by omega)).val = degAt L j.val := by rw [← nats_get (by omega), d1, getD_range_map _ _ _ _ hj]
  have k : 1 ≤ colAt L j.val ∧ colAt L j.val ≤ 4 ∧ degAt L j.val + 1 ≤ 17 * colAt L j.val + L.points ∧ firstAt L j.val + colAt L j.val ≤ L.columns := by
    simp only [colAt, degAt, firstAt]; split_ifs <;> omega
  have a1 : (i.val + 1) * L.columns ≤ L.points * L.columns := Nat.mul_le_mul_right _ hi
  have a2 : L.points * L.columns ≤ 16 * 1024 := Nat.mul_le_mul (by omega) (by omega)
  have a3 : (i.val + 1) * L.columns = i.val * L.columns + L.columns := Nat.succ_mul _ _
  have m1 : i.val * su.shape.nu.val ≤ Usize.max := by rw [e1]; omega
  have shift : pcs.Shape.shift su.shape j ⦃ _ => True ⦄ := by
    unfold pcs.Shape.shift
    step as ⟨a, ha⟩
    have ha' : a.val = colAt L j.val := by rw [ha, v2]
    have m2 : su.shape.mu.val * a.val ≤ Usize.max := by rw [e3]; omega
    step as ⟨a1, ha1⟩
    rw [e3] at ha1
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    have ha3' : a3.val = degAt L j.val := by rw [ha3, v3]
    step as ⟨a4, ha4⟩
    step as ⟨a5, ha5⟩
  unfold pcs.value
  step as ⟨a1, ha1⟩
  rw [e1] at ha1
  step as ⟨a2, ha2⟩
  have ha2' : a2.val = firstAt L j.val := by rw [ha2, v1]
  step as ⟨a, ha⟩
  step as ⟨a3, ha3⟩
  have ha3' : a3.val = colAt L j.val := by rw [ha3, v2]
  step as ⟨last, hl⟩
  step with shift as ⟨a4⟩
  step as ⟨a5, ha5⟩
  step as ⟨down, cd, hd⟩
  step as ⟨a6, ha6⟩
  step as ⟨s, hs1, hs2⟩
  have hs' : Holds s.val (part V a.val last.val) := by rw [hs1]; exact Holds.part hv _ _ _ ha6
  step with eval_spec s em _ hs' c1 as ⟨f, cf, hf⟩
  step as ⟨a7, ha7⟩
  step as ⟨f1, hf1⟩
  have cf1 : Canon f1 := hf1 ▸ hv.canon (by omega)
  step as ⟨a8, ha8⟩
  step as ⟨f2, cf2, hf2⟩
  step as ⟨f3, cf3, hf3⟩
  step as ⟨f4, cf4, hf4⟩
  step as ⟨r, cr, hr⟩
theorem values_runs (v : Slice field.Fp) (hv : Holds v.val V) (lV : V.length = L.points * L.columns) (points : Slice field.Fp) (e : List F)
    (he : Holds points.val e) (le : e.length = L.points) : pcs.values su.shape v points ⦃ _ => True ⦄ := by
  have big := @usize_big
  obtain ⟨-, b1, -, p2, m2, -⟩ := H.fine.bounds
  have lp : points.val.length = L.points := he.length.trans le
  have l3 : su.shape.degs.val.length = L.rows + 1 + L.mixes := by simpa using congrArg List.length (H.shape.at H.fine).1
  have b0 : L.points * (L.rows + 1 + L.mixes) ≤ 16 * 178 := Nat.mul_le_mul (by omega) (by omega)
  unfold pcs.values
  have m0 : points.len.val * su.shape.degs.len.val ≤ Usize.max := by simp [lp, l3]; omega
  step as ⟨cap, hcap⟩
  step with alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone points (fun _ _ => rfl) as ⟨inv0, hinv0⟩
  step with deref_mut_spec inv0 as ⟨s, back, hs1, hback⟩
  have hs' : Holds s.val e := by rw [hs1]; subst hinv0; exact he
  step with batch_inverse_spec s hs' as ⟨s1, hs2⟩
  have hinv : Holds (back s1).val (inverses e) := by rw [hback]; exact hs2
  generalize back s1 = inv at hinv
  have li : inv.val.length = L.points := by simpa [le] using hinv.length
  unfold pcs.values_loop0
  refine index_loop _ (fun j (r : Fps) => r.val.length ≤ j * 100) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi en h1
    have hi : i.val < L.points := by rw [← lp]; simpa using hi
    simp only [pcs.values_loop0.body, en, bind_tc_ok]
    step as ⟨f, hf⟩
    have cf : Canon f := hf ▸ he.canon (by omega)
    step as ⟨a, ha⟩
    step as ⟨em, cem, hem⟩
    unfold pcs.values_loop0_loop0
    refine spec_bind (index_loop _ (fun j (r' : Fps) => r'.val.length ≤ i.val * 100 + j) (fun r' : Fps => r'.val.length ≤ (i.val + 1) * 100)
      _ _ _ (by simp) (by simpa using h1) ?_ ?_) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'⟩
    · rintro j jt jt' r' hj en' h2
      have hj : j.val < L.rows + 1 + L.mixes := by rw [← l3]; simpa using hj
      simp only [pcs.values_loop0_loop0.body, en', bind_tc_ok]
      step as ⟨g, hg⟩
      have cg : Canon g := hg ▸ hinv.canon (by omega)
      step with value_runs H V v hv lV i j hi hj em g cem cg as ⟨y⟩
      step as ⟨r2, hr2⟩
      exact ⟨_, rfl, by simp [hr2]; omega⟩
    · rintro jt jt' r' en' h2
      simp only [pcs.values_loop0_loop0.body, en', bind_tc_ok]
      exact (spec_ok _).2 ⟨r', rfl, by simp [l3] at h2; omega⟩
  · rintro it it' r en h1
    simp only [pcs.values_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, trivial⟩

include sM in
theorem pcs_check_spec (view : pcs.View) (R : Bytes) (T C : List F) (N : List Bytes) (root : used L.hash view.root = R) (test : Holds view.test.val T)
    (lt : T.length = L.tests * L.span) (v : Holds view.v.val V) (vbar : Holds view.vbar.val W) (cols : Holds view.cols.val C)
    (lC : C.length = L.positions * (L.layers * 17)) (salts : view.salts.val = []) (nodes : view.nodes.val.map (used L.hash) = N)
    (gamma : Slice Fps) (γ : List (List F)) (hγ : Rows gamma.val γ) (sγ : Sized γ L.tests L.lines) (points : Slice field.Fp) (e : List F)
    (he : Holds points.val e) (pe : e.length = L.points ∧ e.Nodup ∧ ∀ x ∈ e, 2 ^ 20 ≤ x.val) (positions : Slice Usize) (P : List ℕ)
    (eP : nats positions.val = P) (hp : P.length = L.positions ∧ P.Pairwise (· < ·) ∧ ∀ p ∈ P, p < 2 ^ 14) (h : pcs.Hashers) (c : Bytes)
    (hh : HashersIs h L c) : pcs.check su.shape view gamma points positions h ⦃ r => r.isSome ↔
      (List.range 14).foldlM (fun s _ => Glaze.Argument.climb (treeNode cshake L) s.1 s.2)
        (P.zipIdx.map (fun (p, n) => (p, leafAt L c γ e T V W C n p)), N) = some ([(0, R)], []) ⦄ := by
  subst eP
  have hL := H.fine.bounds
  have hs := H.shape
  have q2 := hL.positions
  have lp : positions.val.length = L.positions := by simpa using hp.1
  have sp : ∀ x ∈ positions.val, x.val < 2 ^ 14 := fun x m => hp.2.2 _ (Glaze.Argument.mem_nats.1 m)
  unfold pcs.check
  step with power_rows_spec L hL points e su.shape.mu su.shape.lp he pe.1 hs.mu hs.lp as ⟨vm, hvm⟩
  step with invert_spec (alloc.vec.Vec.deref vm) (powers L e) (Rows.deref hvm) (powers_det L e pe) as ⟨vinv, o, ho, hvinv⟩
  subst ho
  refine try_some ?_
  step with leaves_spec H V W sM view.test view.v view.vbar view.cols view.salts T C test lt v vbar cols lC salts gamma γ hγ sγ
    points e he pe.1 (alloc.vec.Vec.deref vinv) (Rows.deref hvinv) positions lp sp h c hh as ⟨lv, hlv⟩
  have ll : lv.val.length = L.positions := by simpa using congrArg List.length hlv
  step with Climb.root_from_spec L h.node (fun a b => spec_mono (tree_node_spec H.fine hh a b) fun d hd => Padded.used' ⟨hd, short_length ..⟩)
    positions ⟨by omega, sp⟩ (by omega) hp.2.1 (alloc.vec.Vec.deref lv) view.nodes (by simp [ll, lp]) su.shape.log_n hs.log_n as ⟨o, ho⟩
  have opens := ho R
  rw [nodes, deref_val, hlv, show (nats positions.val).zip _ = (nats positions.val).zipIdx.map fun (p, n) => (p, leafAt L c γ e T V W C n p) from
    List.ext_getElem (by simp [lp]) fun n h1 h2 => by
      have hn : n < L.positions := by simpa [lp] using h1
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_zipIdx, zero_add]
      rw [List.getD_eq_getElem _ _ (by simpa [lp] using hn)]] at opens
  unfold Glaze.Argument.levelsUp at opens
  cases o with
  | none =>
    refine try_none rfl ((spec_ok _).2 ?_)
    rw [← opens]; simp
  | some d =>
    refine try_some ?_
    have ho' := hh.out.2
    refine differ d view.root h.node.out (by rw [ho']; exact hL.hash.2) _ _ ?_
    rw [ho', root]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left'] at opens
    split
    · rename_i c1
      refine (spec_ok _).2 ?_
      rw [← opens]; simpa using c1
    · rename_i c1
      step with values_runs H V view.v v sM.1 points e he pe.1 as ⟨y⟩
      rw [← opens]; simpa using c1

end Refine.GlazeJoined.Opening
