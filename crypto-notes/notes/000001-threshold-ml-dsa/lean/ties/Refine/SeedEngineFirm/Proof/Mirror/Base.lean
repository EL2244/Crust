import Refine.SeedEngineFirm.Proof.Mirror.Bent
import Refine.SeedEngine.Proof.Keys
/-! # Reads and writes of a mirror -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

theorem plan_eq (h : IsMirror M g) : M.plan = bent g.plan g.shadow := h.plan.1
theorem stands (h : IsMirror M g) : Stands (bent g.plan g.shadow) M.store g.mem := h.store
theorem points_len (h : IsMirror M g) : M.store.points.val.length = g.plan.nodes.val.length := h.store.points.1.trans bent_len
theorem values_len (h : IsMirror M g) : M.store.values.val.length = g.plan.nodes.val.length := h.store.values.1.trans bent_len
theorem shown_len (h : IsMirror M g) : M.shown.val.length = g.plan.nodes.val.length := by simpa using congrArg List.length h.kept
theorem node_read (h : IsMirror M g) {w : Usize} (hw : w.val < g.plan.nodes.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) M.plan.nodes w = ok (node (bent g.plan g.shadow) w.val) := by
  rw [plan_eq h]; exact Terms.node_read (by rwa [bent_len])
theorem count_read (h : IsMirror M g) {w : Usize} (hw : w.val < g.plan.nodes.val.length) :
    Plan.count M.plan w = ok (node g.plan w.val).count := by
  simp only [Plan.count, node_read h hw, bind_tc_ok, bent_count]
theorem small_read (hP : Mirrored g.plan) (h : IsMirror M g) : ∃ e, keys.Terms.small M.plan.terms = ok e ∧ IsSmall e (deg g.plan) := by
  rw [plan_eq h, bent_terms]; exact spec_imp_exists (small_spec _ hP.framed.terms)
/-- The entry of a wire among the kept ones. -/
theorem shown_read (h : IsMirror M g) {w : Usize} (hw : w.val < g.plan.nodes.val.length) : ∃ o,
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) M.shown w = ok o ∧ o.map (fun a => (a.1.val, a.2.val)) = keptAs g.plan w.val := by
  have l : w.val < M.shown.val.length := shown_len h ▸ hw
  obtain ⟨o, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec M.shown w l)
  refine ⟨_, by simpa using e, ?_⟩
  simpa [hw, l] using congrArg (·[w.val]?) h.kept
theorem point_of (h : IsMirror M g) {w} (hw : w < g.plan.nodes.val.length) :
    IsVec (deg g.plan) (deg g.plan) (node g.plan w).ring (node g.plan w).count.val M.store.points.val[w]! (g.mem.points w) := by
  simpa using (stands h).point (w := w) (by rwa [bent_len])
theorem value_of (h : IsMirror M g) {w} (hw : w < g.plan.nodes.val.length) :
    IsVec (deg g.plan) 1 (node g.plan w).ring (node g.plan w).count.val M.store.values.val[w]! (g.mem.values w) := by
  simpa using (stands h).value (w := w) (by rwa [bent_len])
theorem point_read (h : IsMirror M g) {w : Usize} (hw : w.val < g.plan.nodes.val.length) :
    store.Store.point M.store w = ok M.store.points.val[w.val]! := by
  obtain ⟨d, e, rfl⟩ := spec_imp_exists (point_spec M.store w (points_len h ▸ hw))
  rw [e, getElem!_pos]
theorem set_point (h : IsMirror M g) {w d v} (hd : IsVec (deg g.plan) (deg g.plan) (node g.plan w).ring (node g.plan w).count.val d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = M.store.points.val.set w d) (hh : ∀ k l, v = .two k l → k = heldBits g.plan w) :
    IsMirror { M with store.points := a } (g.setPoint w v) :=
  ⟨h.plan, h.kept, (stands h).set_point (by simpa using hd) e (by simpa using hh)⟩
theorem set_value (h : IsMirror M g) {w d v} (hd : IsVec (deg g.plan) 1 (node g.plan w).ring (node g.plan w).count.val d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = M.store.values.val.set w d) : IsMirror { M with store.values := a } (g.setValue w v) :=
  ⟨h.plan, h.kept, (stands h).set_value (by simpa using hd) e⟩
theorem set_public (h : IsMirror M g) {p d v} (hd : IsPublic (deg g.plan) (shown (bent g.plan g.shadow) p) d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = M.store.publics.val.set p d) : IsMirror { M with store.publics := a } (g.setPublic p v) :=
  ⟨h.plan, h.kept, (stands h).set_public (by simpa using hd) e⟩
/-- A write into a list of vectors. -/
theorem write_at {T β : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) {f : T × (T → alloc.vec.Vec T) → Result β} {post}
    (hf : ∀ back, (∀ d, (back d).val = v.val.set i.val d) → f (v.val[i.val], back) ⦃ post ⦄) :
    (v.index_mut_usize i >>= f) ⦃ post ⦄ := by
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v i h) ?_
  rintro ⟨a, back⟩ ⟨rfl, rfl⟩
  exact hf _ (by simp)
theorem write_in {T β : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) {f : T × (T → alloc.vec.Vec T) → Result β} {post}
    (hf : ∀ back, (∀ d, (back d).val = v.val.set i.val d) → f (v.val[i.val], back) ⦃ post ⦄) :
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i >>= f) ⦃ post ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]; exact write_at v i h hf
/-- Off the rings modulo 2^n, a vector has the width of its wire. -/
theorem width {P : Plan} {m n c w d v} (h : IsVec m n (node P w).ring c d v) (hz : ∀ k, (node P w).ring ≠ .Z k) :
    ∀ k l, v = .two k l → k = heldBits P w := by
  rintro k l rfl
  cases d <;> try exact h.elim
  · obtain ⟨⟨a, e, -⟩, -⟩ := h; exact absurd e (hz a)
  · obtain ⟨⟨a, e, rfl, -⟩, -⟩ := h; simp [heldBits, e]

end Mirror

end Refine.SeedEngineFirm.Proof
