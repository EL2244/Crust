import Refine.GlazeProof.Proof.Pcs
import Refine.GlazeProof.Proof.Lppc
/-! # The checks after the last challenge -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

/-- The values x written at the places l, in turn. -/
def written (f : Place → F) (l : List Place) (x : List F) : Place → F := (l.zip x).foldl (fun d y => Function.update d y.1 y.2) f

theorem place_spec (d : Slice Fps) (f : Place → F) (h : Grid d.val 146 fun r c => f (r, c)) (pl : Slice (Usize × Usize))
    (hp : ∀ p ∈ places pl.val, p.1 < 146 ∧ p.2 < 16) (v : Slice field.Fp) (x : List F) (hv : Holds v.val x)
    (l : pl.val.length = x.length) :
    proof.place d pl v ⦃ r => Grid r.val 146 fun a c => written f (places pl.val) x (a, c) ⦄ := by
  have lv := hv.length
  unfold proof.place proof.place_loop
  refine index_loop _ (fun j (r : Slice Fps) => Grid r.val 146 fun a c => written f ((places pl.val).take j) (x.take j) (a, c))
    _ _ _ _ (by simp) (by simpa [written] using h) ?_ ?_
  · rintro j it it' r hj en h1
    have hj : j.val < pl.val.length := by simpa using hj
    have hj' : j.val < (places pl.val).length := by simpa [places] using hj
    simp only [proof.place_loop.body, en, bind_tc_ok]
    step as ⟨p, e⟩
    obtain ⟨a, c⟩ := p
    have e' : (places pl.val)[j.val] = (a.val, c.val) := by simp [places, ← e]
    obtain ⟨t1, t2⟩ := hp _ (e' ▸ List.getElem_mem hj')
    dsimp only at t1 t2
    have l1 := h1.1
    step as ⟨y, hy⟩
    have cy : Canon y := hy ▸ hv.canon (by omega)
    have vy : fp y = x[j.val]'(by omega) := by rw [hy, hv.get, List.getD_eq_getElem]
    step as ⟨row, back, hrow, hback⟩
    have l2 : row.val.length = 16 := by rw [hrow, (h1.2 _ (by omega)).length]; simp
    step as ⟨z, back1, hz, hback1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.set_val_eq]
    refine (h1.set a.val c.val (by omega) _ y cy (by rw [hback1, ← hrow]; simp)).congr fun r' _ c' _ => ?_
    rw [written, written, List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem (by omega),
      Option.toList_some, Option.toList_some, List.zip_append (by simp; omega), List.foldl_append, e', vy]
    simp [Function.update_apply]
  · rintro it it' r en h1
    simp only [proof.place_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [places]), List.take_of_length_le (by simp [l])] at h1

theorem offsets_spec (su : proof.Setup) (L : Level) (h : SetupIs su L) (opened post : Slice field.Fp) (A B : List F)
    (ha : Holds opened.val A) (hb : Holds post.val B) (la : A.length = 1035) (lb : B.length = 671) :
    proof.offsets su opened post ⦃ r => Grid r.val 146 fun a c => offsets A B (a, c) ⦄ := by
  unfold proof.offsets
  obtain ⟨v, e1, z1⟩ := spec_imp_exists (zero_grid su.p.s su.layout.rows h.p.s)
  simp only [e1, bind_tc_ok]
  step with z1 as ⟨d, g1⟩
  rw [h.layout.rows] at g1
  step with deref_mut_spec d as ⟨s, back, hs, hback⟩
  step with leaf_places_spec su.layout h.layout as ⟨p1, hp1⟩
  have l1 : p1.val.length = 1035 := by rw [← leafPlaces_inside.1, ← hp1]; simp [places]
  step with place_spec s 0 (hs ▸ g1) (alloc.vec.Vec.deref p1) (by rw [deref_val, hp1]; exact leafPlaces_inside.2) opened A ha
    (by simp [l1, la]) as ⟨s2, g2⟩
  step with deref_mut_spec (back s2) as ⟨s3, back1, hs3, hback1⟩
  step with post_places_spec su.layout h.layout as ⟨p2, hp2⟩
  have l2 : p2.val.length = 671 := by rw [← laterPlaces_inside.1, ← hp2]; simp [places]
  step with place_spec s3 _ (by rw [hs3, hback]; exact g2) (alloc.vec.Vec.deref p2)
    (by rw [deref_val, hp2]; exact laterPlaces_inside.2) post B hb (by simp [l2, lb]) as ⟨s5, g5⟩
  rw [hback1]
  simpa only [deref_val, hp1, hp2, written, offsets, List.foldl_append] using g5

theorem at_point_spec (su : proof.Setup) (L : Level) (hL : Small L) (h : SetupIs su L) (offs : Slice Fps) (f : ℕ → ℕ → F)
    (hf : Grid offs.val 146 f) (x : field.Fp) (cx : Canon x) (far : 2 ^ 20 ≤ (fp x).val) (vals : Slice field.Fp) (y : ℕ → F)
    (hv : Holds vals.val ((List.range L.polys).map y)) :
    proof.at_point su offs x vals ⦃ a => AtIs a L (fp x) (fun r => y r + ∑ c ∈ range 16, f r c * lagrange (16 + L.points) c (fp x))
      (fun k => y (146 + k)) (fun k => y (146 + L.reps + k)) ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have r2 := hL.reps
  have np : L.polys = 146 + 2 * L.reps := rfl
  have e1 := h.layout.rows
  have e2 := h.p.rho
  have e3 := h.p.s
  have lv : vals.val.length = L.polys := by simpa using hv.length
  unfold proof.at_point
  step with weights_spec su.frame.rows _ x h.frame.rows (by omega) cx (fun j hj => far_off far j (by omega)) as ⟨w, hw⟩
  have lw : w.val.length = 16 + L.points := by simpa using hw.length
  have first : proof.at_point_loop ⟨0#usize, su.layout.rows⟩ su.p.s offs vals w (alloc.vec.Vec.with_capacity field.Fp su.layout.rows)
      ⦃ r => Holds r.val ((List.range 146).map fun r => y r + ∑ c ∈ range 16, f r c * lagrange (16 + L.points) c (fp x)) ⦄ := by
    unfold proof.at_point_loop
    refine index_loop _ (fun j (r : Fps) => Holds r.val
      ((List.range j).map fun r => y r + ∑ c ∈ range 16, f r c * lagrange (16 + L.points) c (fp x))) _ _ _ _ (by simp)
      (by simpa using Holds.nil) ?_ ?_
    · rintro j it it' r hj en h1
      have lr : r.val.length = j.val := by simpa using h1.length
      have l1 := hf.1
      simp only [proof.at_point_loop.body, en, bind_tc_ok]
      step as ⟨a, ha⟩
      have ca : Canon a := ha ▸ hv.canon (by omega)
      have va : fp a = y j.val := by rw [ha, hv.get, getD_range_map _ _ _ _ (by omega)]
      step as ⟨row, hrow⟩
      have hrow' : Holds row.val ((List.range 16).map (f j.val)) := hrow ▸ hf.2 _ (by omega)
      have l2 : row.val.length = 16 := by simpa using hrow'.length
      step with dot_spec _ _ su.p.s _ _ (Holds.deref hrow') (Holds.deref hw) (by simp [l2, e3]) (by simp [lw, e3]) as ⟨d, cd, vd⟩
      step as ⟨z, cz, vz⟩
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr', List.range_succ, List.map_append, List.map_singleton]
      refine h1.push cz ?_
      rw [vz, va, vd, e3]
      refine congrArg (y j.val + ·) (sum_congr rfl fun c hc => ?_)
      have := mem_range.1 hc
      rw [getD_range_map _ _ _ _ this, getD_range_map _ _ _ _ (by omega)]
    · rintro it it' r en h1
      simp only [proof.at_point_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, e1 ▸ h1⟩
  step with first as ⟨rows, hrows⟩
  step as ⟨i, hi⟩
  step as ⟨s, hs1, hs2⟩
  step with alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone s (fun _ _ => rfl) as ⟨m1, hm1⟩
  step as ⟨i1, hi1⟩
  step as ⟨s1, ht1, ht2⟩
  step with alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone s1 (fun _ _ => rfl) as ⟨m2, hm2⟩
  refine ⟨⟨cx, rfl⟩, hrows, ?_, ?_⟩
  · have : Holds s.val _ := hs1 ▸ Holds.part hv _ _ L.reps (by omega)
    subst hm1
    rw [show (List.range L.reps).map (fun k => y (146 + k)) = part ((List.range L.polys).map y) su.layout.rows.val L.reps from
      List.ext_getElem (by simp [part]; omega) fun k h1 h2 => by simp [part, e1]]
    exact this
  · have : Holds s1.val _ := ht1 ▸ hv.drop _
    subst hm2
    rw [show (List.range L.reps).map (fun k => y (146 + L.reps + k)) = ((List.range L.polys).map y).drop i1.val from
      List.ext_getElem (by simp; omega) fun k h1 h2 => by simp [hi1, e1, e2]]
    exact this

theorem part_flatMap {α : Type} (g : ℕ → List α) (n m i : ℕ) (hg : ∀ j, (g j).length = m) (hi : i < n) :
    part ((List.range n).flatMap g) (i * m) m = g i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - i - 1, by omega⟩
  have l : ((List.range i).flatMap g).length = i * m := by simp [List.length_flatMap, hg]
  rw [List.range_add, List.flatMap_append, part, List.drop_left' l, List.range_succ_eq_map]
  simp [hg]

theorem at_points_spec (su : proof.Setup) (L : Level) (hL : Small L) (h : SetupIs su L) (offs : Slice Fps) (f : ℕ → ℕ → F)
    (hf : Grid offs.val 146 f) (points : Slice field.Fp) (e : List F) (he : Holds points.val e) (pe : Points L e)
    (all : Slice field.Fp) (y : ℕ → ℕ → F) (hv : Holds all.val ((List.range L.points).flatMap fun i => (List.range L.polys).map (y i))) :
    proof.at_points su offs points all ⦃ a => a.val.length = L.points ∧ ∀ i (hi : i < a.val.length), AtIs a.val[i] L (e.getD i 0)
      (fun r => y i r + ∑ c ∈ range 16, f r c * lagrange (16 + L.points) c (e.getD i 0))
      (fun k => y i (146 + k)) (fun k => y i (146 + L.reps + k)) ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have r2 := hL.reps
  have np : L.polys = 146 + 2 * L.reps := rfl
  have lp : points.val.length = L.points := he.length.trans pe.1
  have l3 : su.shape.degs.len.val = L.polys := by simpa using congrArg List.length h.shape.degs
  have la : all.val.length = L.points * L.polys := by simpa [List.length_flatMap] using hv.length
  have b0 : L.points * L.polys ≤ 16 * 178 := Nat.mul_le_mul p2 (by omega)
  unfold proof.at_points proof.at_points_loop
  refine index_loop _ (fun j (a : alloc.vec.Vec lppc.AtPoint) => a.val.length = j ∧ ∀ i (hi : i < a.val.length),
      AtIs a.val[i] L (e.getD i 0) (fun r => y i r + ∑ c ∈ range 16, f r c * lagrange (16 + L.points) c (e.getD i 0))
      (fun k => y i (146 + k)) (fun k => y i (146 + L.reps + k))) _ _ _ _ (by simp) ⟨rfl, fun i hi => by simp at hi⟩ ?_ ?_
  · rintro j it it' a hj en ⟨h1, h2⟩
    have hj : j.val < L.points := by rw [← lp]; simpa using hj
    have b1 : (j.val + 1) * L.polys ≤ L.points * L.polys := Nat.mul_le_mul_right _ hj
    have b3 : (j.val + 1) * L.polys = j.val * L.polys + L.polys := Nat.succ_mul _ _
    simp only [proof.at_points_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have cx : Canon x := hx ▸ he.canon (by omega)
    have vx : fp x = e.getD j.val 0 := by rw [hx, he.get]
    have m1 : j.val * su.shape.degs.len.val ≤ Usize.max := by rw [l3]; omega
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    have m2 : a2.val * su.shape.degs.len.val ≤ Usize.max := by rw [l3, ha2]; omega
    step as ⟨a3, ha3⟩
    rw [l3] at ha1 ha3
    rw [ha2] at ha3
    step as ⟨s, hs1, hs2⟩
    have hs' : Holds s.val ((List.range L.polys).map (y j.val)) := by
      rw [← part_flatMap (fun i => (List.range L.polys).map (y i)) L.points L.polys j.val (by simp) hj, hs1, ← ha1]
      exact Holds.part hv _ _ _ (by omega)
    step with at_point_spec su L hL h offs f hf x cx (vx ▸ pe.far hj) s _ hs' as ⟨ap, hap⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by simp [ha', h1], fun i hi => ?_⟩
    simp only [ha', List.getElem_append]
    split
    · exact h2 i ‹_›
    · obtain rfl : i = j.val := by simp [ha'] at hi; omega
      simpa [vx] using hap
  · rintro it it' a en ⟨h1, h2⟩
    simp only [proof.at_points_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨a, rfl, by simpa [lp] using h1, h2⟩

theorem last_checks_spec (su : proof.Setup) (L : Level) (hL : Small L) (h : SetupIs su L) (st : relation.Statement) (hs : InputOk st)
    (hw : WellFormed (input st)) (sys : lppc.System) (hsys : SystemIs sys (input st)) (m : proof.Message) (M : Message)
    (hm : MessageIs m L M) (sM : Shaped L M) (gt gamma : Slice Fps) (γt γ : List (List F)) (ht : Rows gt.val γt)
    (st' : Sized γt L.tests L.nr) (hγ : Rows gamma.val γ) (sγ : Sized γ L.reps 762) (points : Slice field.Fp) (e : List F)
    (he : Holds points.val e) (pe : Points L e) (positions : Slice Usize) (hp : Positions L (nats positions.val)) :
    proof.last_checks su st sys m gt gamma points positions ⦃ r => r =
      if ¬ Opens cshake L (input st).context M γt e (nats positions.val) then .Err .Opening
      else if ¬ Checks L (input st) M γ e then .Err .Relation else .Ok () ⦄ := by
  unfold proof.last_checks
  step with nodes_needed_spec L hL positions hp su.p.log_n h.p.log_n as ⟨n, hn⟩
  split
  · rename_i c1
    refine (spec_ok _).2 (if_pos fun o => ?_).symm
    have := hn _ _ _ _ (by simp [List.map_map, Function.comp_def]) o
    rw [← hm.nodes, List.length_map] at this
    simp [this] at c1
  step with hashers_spec su L h.p st.block_context hs.2.2.2.2.1 as ⟨hh, hhh⟩
  step with pcs_check_spec L hL su.shape h.shape M sM ⟨m.root, m.test.deref, m.v.deref, m.vbar.deref, m.cols.deref, m.salts.deref, m.nodes.deref⟩
    hm.root (Holds.deref hm.test) (Holds.deref hm.v)
    (Holds.deref hm.vbar) (Holds.deref hm.cols) (by rw [← hm.salts]; exact congrArg bytes (deref_val _)) (by rw [← hm.nodes]; exact congrArg _ (deref_val _)) gt γt ht st' points e he pe
    positions hp hh _ hhh as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    have : ¬ Opens cshake L (input st).context M γt e (nats positions.val) := fun c => by simpa using ho1.2 c
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, this]
  | some all =>
    have opens : Opens cshake L (input st).context M γt e (nats positions.val) := ho1.1 rfl
    have hall := ho2 all rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have ho : Holds st.opened.val (input st).opened := Holds.of fun w hw => hs.1 w (by simp [hw])
    step with offsets_spec su L h st.opened (alloc.vec.Vec.deref m.post) _ _ ho (Holds.deref hm.later) hw.1 sM.later as ⟨offs, hoffs⟩
    step with at_points_spec su L hL h (alloc.vec.Vec.deref offs) _ (by rwa [deref_val]) points e he pe (alloc.vec.Vec.deref all) _
      (Holds.deref hall) as ⟨a, la, ha⟩
    step with lppc_check_spec L (input st) sys hsys su.frame h.frame gamma _ _ γ M.q1 M.q2 hγ sγ (Rows.deref hm.q1) (Rows.deref hm.q2)
      sM.q1.1 sM.q2.1 (alloc.vec.Vec.deref a) e pe _ _ _ (by simp [la]) (by simpa only [deref_val] using ha) as ⟨b, hb⟩
    rw [if_neg (not_not.2 opens)]
    split
    · rename_i c
      exact (spec_ok _).2 (if_neg (not_not.2 (hb.1 c))).symm
    · rename_i c
      exact (spec_ok _).2 (if_pos fun k => c (hb.2 k)).symm

end Refine.Glaze.Argument
