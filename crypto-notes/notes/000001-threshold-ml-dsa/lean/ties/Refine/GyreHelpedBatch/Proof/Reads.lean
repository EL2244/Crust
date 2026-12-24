import Refine.GyreHelpedBatch.Statement.Pack
import Refine.GyreHelpedBatch.Proof.Dot
import GyreHelped.Engine.Proof.Deal.Batch
/-! # Lanes, points and the test of degree -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Polynomial

/-- The weights over the points of a list of places are those over the set of these places. -/
theorem weight_map {ι : Type} [DecidableEq ι] {pt : ι → Fq} (inj : Function.Injective pt) (c : List ι) (a : ι) (t : Fq) :
    ∏ b ∈ (c.map pt).toFinset.erase (pt a), (t - b) * (pt a - b)⁻¹ = ∏ b ∈ c.toFinset.erase a, (t - pt b) * (pt a - pt b)⁻¹ := by
  rw [← prod_image (s := c.toFinset.erase a) (g := pt) (f := fun b => (t - b) * (pt a - b)⁻¹) inj.injOn, image_erase inj]
  congr 2
  ext b
  simp
theorem points_spec [Wide] (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ 1024) (s : alloc.vec.Vec U32) (hs : s.val = []) :
    pack.Geometry.fits_loop0 ⟨a, b⟩ s ⦃ r => Holds r.val ((List.range' a.val (b.val - a.val)).map fun j => ((j + 1 : ℕ) : Fq)) ⦄ := by
  have := Wide.max
  unfold pack.Geometry.fits_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => a.val ≤ k ∧ Holds r.val ((List.range' a.val (k - a.val)).map fun j => ((j + 1 : ℕ) : Fq)))
    _ _ _ _ hab ⟨le_rfl, by simp [hs, Holds, nats]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hl : r.val.length = j.val - a.val := by simpa using h2.length
    simp only [pack.Geometry.fits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with point_spec j (by omega) as ⟨p, hp⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hw, show j.val + 1 - a.val = j.val - a.val + 1 by omega, List.range'_concat, List.map_append]
    exact h2.push (by rw [show a.val + 1 * (j.val - a.val) = j.val by omega]; exact hp)
  · rintro it it' r e ⟨-, h⟩
    simp only [pack.Geometry.fits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, h⟩
theorem fitsOn_iff {M d : ℕ} (hM : M ≤ 1024) (hd : d + 1 ≤ M) (v : Fin M → Fq) : FitsOn univ d v ↔ ∀ j : Fin M, d < j.val →
    ∑ a : Fin (d + 1), helperWeight (univ.image (Fin.castLE hd)) (a.castLE hd) (helperPt j) * v (a.castLE hd) = v j := by
  have hq : M ≤ q := hM.trans (by decide)
  have inj := Fin.castLE_injective hd
  have hc : #(univ.image (Fin.castLE hd)) = d + 1 := by rw [card_image_of_injective _ inj]; simp
  have e (t) : ∑ a : Fin (d + 1), helperWeight (univ.image (Fin.castLE hd)) (a.castLE hd) t * v (a.castLE hd) =
      ∑ a ∈ univ.image (Fin.castLE hd), helperWeight (univ.image (Fin.castLE hd)) a t * v a := by
    rw [sum_image inj.injOn]
  simp only [e]
  constructor
  · rintro ⟨P, hP, hv⟩ j -
    rw [sum_helperWeight_of_fit hq (by rw [hc]; exact Deal.degree_lt_of_natDegree_le hP (by omega)) fun j _ => hv j (mem_univ _),
      hv j (mem_univ _)]
  · intro h
    refine ⟨Lagrange.interpolate (univ.image (Fin.castLE hd)) helperPt v,
      Deal.natDegree_interpolate_le _ _ (Deal.helper_inj hM).injOn _ hc.le, fun j _ => ?_⟩
    by_cases c : d < j.val
    · rw [← sum_helperWeight, h j c]
    · exact Lagrange.eval_interpolate_at_node _ (Deal.helper_inj hM).injOn
        (mem_image.2 ⟨⟨j.val, by omega⟩, mem_univ _, rfl⟩)
theorem IsGeometry.bounds {x g} (h : IsGeometry x g) : x.m.val = g.M ∧ x.h.val = g.h ∧ x.k.val = g.κ ∧ x.d.val = g.D₀ := by
  simpa [nats] using h.shape

theorem fits_spec [Wide] {x g} (hx : IsGeometry x g) (s : Slice U32) (v : Fin g.M → Fq) (hs : Holds s.val (ofFn v)) (d : Usize)
    (hd : d.val < 2 ^ 32) : x.fits s d ⦃ b => b = true ↔ FitsOn univ d.val v ⦄ := by
  have := Wide.max
  have hm := hx.bounds.1
  obtain ⟨-, h2, hM⟩ := hx.valid
  have hsl : s.val.length = g.M := by simpa using hs.length
  unfold pack.Geometry.fits
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok, true_iff]
    exact ⟨Lagrange.interpolate univ helperPt v, Deal.natDegree_interpolate_le _ _ (Deal.helper_inj (by omega)).injOn _
      (by simp; scalar_tac), fun j _ => Lagrange.eval_interpolate_at_node _ (Deal.helper_inj (by omega)).injOn (mem_univ _)⟩
  have hlt : d.val + 1 < g.M := by scalar_tac
  have inj := Deal.helper_inj (M := g.M) (by omega)
  step as ⟨i1, _⟩
  step as ⟨i2, hi2⟩
  step with points_spec 0#usize i2 (by simp) (by omega) (alloc.vec.Vec.with_capacity U32 i1) rfl as ⟨nodes, hn⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨i4, _⟩
  step as ⟨i5, hi5⟩
  rw [show pack.Geometry.fits_loop1 = pack.Geometry.fits_loop0 from rfl]
  step with points_spec i5 x.m (by omega) (by omega) (alloc.vec.Vec.with_capacity U32 i4) rfl as ⟨rest, hr⟩
  let c : List (Fin g.M) := ofFn (Fin.castLE hlt.le)
  have e1 : ((List.range' 0 (i2.val - 0)).map fun j => ((j + 1 : ℕ) : Fq)) = c.map helperPt := by
    apply List.ext_getElem <;> simp [c, hi2, helperPt, -List.ofFn_succ]
  have ct : c.toFinset = univ.image (Fin.castLE hlt.le) := by ext b; simp [c, -List.ofFn_succ]
  rw [e1] at hn
  have nd : (c.map helperPt).Nodup := (List.nodup_ofFn.2 (Fin.castLE_injective _)).map inj
  step with weights_all nodes.deref rest.deref (by simpa using hn) (by simpa using hr) nd (by simp [GyreHelped.Small, c]; omega)
    (by simp [GyreHelped.Small]; omega) as ⟨rows, hrows⟩
  have hrl : rows.val.length = g.M - (d.val + 1) := by simpa [hm, hi5] using hrows.length
  unfold pack.Geometry.fits_loop2
  refine WP.spec_mono (all_loop _ (fun r => ∀ h : d.val + 1 + r < g.M, ∑ a : Fin (d.val + 1),
    helperWeight (univ.image (Fin.castLE hlt.le)) (a.castLE hlt.le) (helperPt ⟨_, h⟩) * v (a.castLE hlt.le) = v ⟨_, h⟩) _ _ _
    (by simp) ?_ ?_) fun b hb => ?_
  · intro r it it' b _ hr' e
    have hr' : r.val < rows.val.length := by simpa using hr'
    have hj : d.val + 1 + r.val < g.M := by omega
    simp only [pack.Geometry.fits_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get as ⟨w, hw⟩
    step as ⟨j, ej⟩
    step as ⟨s1, es1, _⟩
    have hw' : Holds w.deref.val (ofFn fun a : Fin (d.val + 1) =>
        helperWeight (univ.image (Fin.castLE hlt.le)) (a.castLE hlt.le) (helperPt ⟨_, hj⟩)) := by
      have := hrows.get (i := r.val) (by simpa [hm, hi5] using hrl ▸ hr')
      rw [← hw] at this
      rw [deref_val]
      convert this using 1
      apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_map, List.length_map, c, List.getElem_ofFn,
        List.getElem_range', implies_true]
      intro a _ _
      have et : helperPt (⟨_, hj⟩ : Fin g.M) = ((i5.val + 1 * r.val : ℕ) : Fq) + 1 := by simp [helperPt, hi5]
      rw [weight_map inj, ct, helperWeight, et]
    have hs1 : Holds s1.val (ofFn fun a : Fin (d.val + 1) => v (a.castLE hlt.le)) := by
      have := hs.slice 0 (d.val + 1)
      rw [es1, ej]
      convert this using 1
      · simp [List.slice]
      · apply List.ext_getElem <;> simp [-List.ofFn_succ]
        omega
    step with dot_ofFn _ _ hw' hs1 as ⟨y, hy⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with slice_get as ⟨z, hz⟩
    have hz' : Is z (v ⟨_, hj⟩) := by rw [hz, e3, e2]; exact hs.ofFn_get ⟨_, hj⟩
    split
    · rename_i c'
      refine ⟨_, rfl, iff_of_false (by simp) fun h => ?_⟩
      have : y = z := UScalar.eq_of_val_eq (by rw [hy, hz', h.2 hj])
      simp [this] at c'
    · rename_i c'
      have : y = z := UScalar.eq_of_val_eq (by simpa using c')
      refine ⟨_, rfl, ⟨fun h => ⟨h, fun _ => ?_⟩, fun h => h.1⟩⟩
      rw [← hy.cast, this, hz'.cast]
  · intro it it' b e
    simp [pack.Geometry.fits_loop2.body, e]
  · rw [hb, fitsOn_iff (by omega) hlt.le]
    simp only [true_and, vec_len_val, hrl]
    refine ⟨fun h j hj => ?_, fun h r _ _ hj => h ⟨_, hj⟩ (by simp; omega)⟩
    have := h (j.val - (d.val + 1)) (by simp) (by omega) (by omega)
    simpa only [show d.val + 1 + (j.val - (d.val + 1)) = j.val by omega] using this

theorem lanes_spec [Wide] {x g} (hx : IsGeometry x g) (s : Slice U32) (v : Fin g.M → Fq) (hs : Holds s.val (ofFn v)) :
    x.lanes s ⦃ r => Holds r.val (ofFn (throughLanes g.κ univ v)) ⦄ := by
  have := Wide.max
  have hk := hx.bounds.2.2.1
  have hκ := Deal.hκ hx.valid.1
  have hl : x.to_lanes.val.length = g.κ := by simpa using hx.toLanes.length
  unfold pack.Geometry.lanes pack.Geometry.lanes_loop
  refine WP.spec_mono (push_loop _ (fun i r => ∀ h : i < g.κ, Is r (throughLanes g.κ univ v ⟨i, h⟩)) _ _ rfl ?_ ?_) fun r hr => ?_
  · intro i it it' w hi e hw
    simp only [pack.Geometry.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get as ⟨row, hrow⟩
    step with dot_ofFn row.deref s (by rw [deref_val, hrow]; exact hx.toLanes.ofFn_get ⟨i.val, by omega⟩) hs as ⟨y, hy⟩
    step as ⟨w', hw'⟩
    exact ⟨y, w', fun _ => by rwa [throughLanes_apply], hw', rfl⟩
  · intro it it' v e
    simp [pack.Geometry.lanes_loop.body, e]
  · exact holds_ofFn (hr.1.trans hk) fun i => hr.2 i (by omega) i.2
theorem at_eq_sum {κ : ℕ} (t : Fq) (l : Fin κ → Fq) : At κ t l = ∑ s, (laneBasis s).eval t * l s := by
  rw [At_apply, lanePoly_eq]
  simp [Lagrange.interpolate_apply, eval_finsetSum, laneBasis_eq, mul_comm]
theorem at_spec' {x g} (hx : IsGeometry x g) (j : Fin g.M) (j' : Usize) (s : Slice U32) (l) (hj : j'.val = j)
    (hs : Holds s.val (ofFn l)) : x.at j' s ⦃ r => Is r (At g.κ (helperPt j) l) ⦄ := by
  have hl : x.to_points.val.length = g.M := by simpa using hx.toPoints.length
  unfold pack.Geometry.at
  simp only [alloc.vec.Vec.index_slice_index]
  step with vec_get as ⟨row, hrow⟩
  rw [at_eq_sum]
  exact dot_ofFn row.deref s (by rw [deref_val, hrow, hj]; exact hx.toPoints.ofFn_get j) hs
theorem reads [Wide] : Reads := fun _ _ hx =>
  ⟨fun s v hs => ⟨lanes_spec hx s v hs, fun d hd => fits_spec hx s v hs d hd⟩, fun j j' s l hj hs => at_spec' hx j j' s l hj hs⟩
end Refine.GyreHelpedBatch
