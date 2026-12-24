import Refine.SeedEngineFirm.Proof.Sheet.Run.Carry
import Refine.SeedEngine.Proof.After.Equal
import Refine.SeedEngine.Proof.Dot.Side
import Refine.SeedEngine.Proof.Dots.Own
/-! # Grids and inputs modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open Vectors (triples)
open Fit (slice_at vec_at slice_put Cells cells_loop nats_bang take_next at_mem)
open Prove (Grid IsGrid Shorts)
variable {c : Scene} {p : Page} {st : store.Store} {l : Load} {s : Sheet} {w w' : Making} {y : Book} {d : Dot}

/-! ## The steps on the rows so far -/
def inputsOf (c : Scene) (d : Dot) (w : Making) : ℕ × Making := (w.inner.find? (·.1 = d)).elim
  (let a := w.book.shorts; let n := d.rows.val * d.cols.val * d.outer.val
    (a, { w with book.grids := w.book.grids ++ [c.grid d (.replicate n 0) (some a) none], book.shorts := a + n, inner := w.inner ++ [(d, a)] }))
  fun y => (y.2, w)
def innerOf (c : Scene) (e : Option Dot) (w : Making) : Option ℕ × Making := e.elim (none, w) fun e => (some (inputsOf c e w).1, (inputsOf c e w).2)
def withGrid (w : Making) (g : Grid) : Making := { w with book.grids := w.book.grids ++ [g] }
/-- w' has more grids and inputs than w, and the same rows. -/
def Later (w w' : Making) : Prop := entries w.book ≤ entries w'.book ∧ w'.rest = w.rest ∧ w'.ends = w.ends ∧ w'.book.p = w.book.p ∧
  w'.book.spent = w.book.spent ∧ w.book.shorts ≤ w'.book.shorts
theorem Later.refl (w : Making) : Later w w := ⟨le_rfl, rfl, rfl, rfl, rfl, le_rfl⟩
theorem Later.trans {u} (h : Later w w') (k : Later w' u) : Later w u :=
  ⟨h.1.trans k.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1, h.2.2.2.2.2.trans k.2.2.2.2.2⟩
theorem entries_grid (y : Book) (g : Grid) (n : ℕ) : entries { y with grids := y.grids ++ [g], shorts := n } + y.shorts =
    entries y + n + g.lin.length + g.outer * g.inner + 1 + (g.left.length + g.right.length) := by
  simp only [entries, Book.sizes, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil, List.map_append, List.map_singleton,
    List.length_append, List.length_singleton]; omega
theorem entries_le (y : Book) (g : Grid) {n : ℕ} (h : y.shorts ≤ n) : entries y ≤ entries { y with grids := y.grids ++ [g], shorts := n } := by
  have := entries_grid y g n; omega
theorem later_grid (w : Making) (g : Grid) : Later w (withGrid w g) := ⟨entries_le w.book g le_rfl, rfl, rfl, rfl, rfl, le_rfl⟩
theorem later_inputs (c : Scene) (d : Dot) (w : Making) : Later w (inputsOf c d w).2 := by
  unfold inputsOf
  cases w.inner.find? (·.1 = d)
  exacts [⟨entries_le w.book _ (Nat.le_add_right ..), rfl, rfl, rfl, rfl, Nat.le_add_right ..⟩, .refl w]
theorem later_reads (c : Scene) (e : Option Dot) (w : Making) : Later w (innerOf c e w).2 := by
  cases e
  exacts [.refl w, later_inputs ..]

/-! ## The calls -/
/-- A dot modulo p on wires of the plan. -/
def OnShorts (c : Scene) (d : Dot) : Prop := DotOk d ∧ d.cols.val ≤ 26 ∧ ∀ v ∈ [d.left, d.right], v.wire.val < c.P.nodes.val.length ∧ (node c.P v.wire.val).ring = .Short
theorem sheet_grid (h : IsSheet s { p with book := y }) {G g} (hG : List.Forall₂ IsGrid G.val (y.grids ++ [g])) {N : Usize} {n} (hN : N.val = n) (le : y.shorts ≤ n)
    (ok : g.Ok n) (b : entries { y with grids := y.grids ++ [g], shorts := n } < 2 ^ 30) :
    IsSheet { s with book := { s.book with grids := G, shorts := N } } { p with book := { y with grids := y.grids ++ [g], shorts := n } } := by
  obtain ⟨f, B, O, C, S⟩ := h
  refine ⟨f, ⟨B.rows, ⟨B.parts.1, hG⟩, hN, B.shorts.2⟩, ⟨O.rows, ⟨O.parts.1, fun u hu => ?_, fun a ha => ⟨(O.parts.2.2 a ha).1, (O.parts.2.2 a ha).2.trans_le le⟩⟩,
    b.trans (by rw [cap_eq]; norm_num)⟩, C, S⟩
  rcases List.mem_append.1 hu with m | m
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := O.parts.2.1 u m
    exact ⟨k1, k2, k3, k4, k5, k6, fun a ha => (k7 a ha).trans le, fun a ha => (k8 a ha).trans le⟩
  · exact List.mem_singleton.1 m ▸ ok
variable (W : Words64) (h : Carries c st l) (hd : OnShorts c d)
include W h hd
theorem laid_spec {β : Type} (v : View) (hv : v ∈ [d.left, d.right]) (n : Usize) (hn : n.val ≤ 2 ^ 20) (f : _ → Result β) (post)
    (k : ∀ z, Shorts z.val.val (Batch.laid (c.x.points v.wire.val).ss v n.val d.inner.val d.outer.val) → f z ⦃ post ⦄) :
    (do let a ← store.Store.point st v.wire; let x ← store.Data.residues a; let z ← terms.dot.side x v n d; f z) ⦃ post ⦄ := by
  obtain ⟨k1, k2⟩ := hd.2.2 v hv
  have ok : ViewOk v := by rcases List.mem_pair.1 hv with rfl | rfl; exacts [hd.1.left, hd.1.right]
  have lt := (h.plan.laid.toFramed.nodes _ k1).2.2.1
  have pt := k2 ▸ h.store.point k1
  have := cap_eq
  rw [point_at h.store _ k1, bind_tc_ok]
  step as ⟨x, hx⟩
  have e : Shorts x.val (c.x.points v.wire.val).ss ∧ x.val.length < cap := by
    by_cases t : (c.x.points v.wire.val).There
    · obtain ⟨a, e1, e2, e3, e4⟩ := pt.ten t
      rw [hx, e1, e2]; exact ⟨⟨e4, rfl⟩, e3 ▸ lt⟩
    · obtain ⟨e1, e2⟩ := Terms.none_of pt t
      rw [hx, e1, e2]; exact ⟨⟨nofun, rfl⟩, by simp [residuesIn, cap_eq]⟩
  refine spec_bind (Dots.side_spec W x v n d (by omega) ok hn hd.1.sizes.2.2.2 hd.1.sizes.1) fun z hz => k z ⟨fun a ha =>
    Check.Proof.Dots.laid_all (p := (· < 1021)) (by omega) (Rabin.nats_ltP e.1.1) _ _ _ _ _ (by rw [← hz]; exact List.mem_map_of_mem ha), ?_⟩
  have cast (u : List U32) : u.map resS = (nats u).map Nat.cast := by simp [nats, resS]
  rw [cast, hz, ← e.1.2, cast, Batch.laid, Batch.laid, List.map_map]
  exact List.map_congr_left fun t _ => (Check.Proof.Dots.sideLane_map _ Nat.cast_zero ..).symm
theorem grid_spec (hs : IsSheet s { p with book := y }) (lin : alloc.vec.Vec U32) {L} (hl : Shorts lin.val L) (ends reads : Option Usize) :
    Sheet.grid s st d lin (ends, reads) ⦃ s' => ∃ G, s' = { s with book := { s.book with grids := G } } ∧
      List.Forall₂ IsGrid G.val (y.grids ++ [c.grid d L (ends.map (·.val)) (reads.map (·.val))]) ⦄ := by
  obtain ⟨⟨o1, o2⟩, ⟨r1, r2⟩, ⟨c1, c2⟩, i1, i2⟩ := hd.1.sizes
  have := umax W
  have := cap_eq
  have right : firm.account.rows.right_side st d reads.isSome ⦃ v => Shorts v.val (c.grid d L (ends.map (·.val)) (reads.map (·.val))).right ⦄ := by
    unfold firm.account.rows.right_side
    simp only [Scene.grid, Option.isSome_map]
    split
    · have := Nat.mul_le_mul c2 i2
      step as ⟨a, ha⟩
      have := Nat.mul_le_mul (ha ▸ this) o2
      step as ⟨b, hb⟩
      step with alloc.vec.Vec.resize_spec core.clone.CloneU32 _ b 0#u32 rfl as ⟨v, hv⟩
      rw [hv, hb, ha]
      exact ⟨by simp +contextual [List.resize, RedS], by simp [List.resize, resS]⟩
    · refine laid_spec W h hd d.right (by simp) d.cols c2 _ _ fun z hz => ?_
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      exact spec_mono (extend_spec' core.clone.CloneU32 (fun _ => rfl) (alloc.vec.Vec.new U32) z.val.deref (by simp)) fun v hv => by simpa [hv] using hz
  simp only [Sheet.grid, uncurry_apply_pair, core.option.Option.is_some]
  refine laid_spec W h hd d.left (by simp) d.rows r2 _ _ fun z hz => ?_
  step with right as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) z.val.deref as ⟨u, hu⟩
  have few := hs.book.2.1.size
  step with alloc.vec.Vec.push_spec s.book.grids _ (by rw [hs.book.1.parts.2.length_eq]; simp only at few ⊢; omega) as ⟨G, hG⟩
  exact ⟨G, rfl, hG ▸ List.rel_append hs.book.1.parts.2 (.cons ⟨rfl, by rw [hu, deref_val]; exact hz, hv, hl, rfl, rfl⟩ .nil)⟩
omit W h in
theorem grid_ok {L : List Fs} {ends reads : Option ℕ} {n} (hl : L.length = d.rows.val * d.cols.val * d.outer.val) (he : ∀ a ∈ ends, a + L.length ≤ n)
    (hr : ∀ a ∈ reads, a + d.cols.val * d.inner.val * d.outer.val ≤ n) : (c.grid d L ends reads).Ok n := by
  have len : (c.grid d L ends reads).right.length = d.cols.val * d.inner.val * d.outer.val := by
    simp only [Scene.grid]; split <;> simp [Batch.laid]
  exact ⟨hd.1.sizes.1.1, hd.1.sizes.2.2.1.1, hd.2.1, by simp [Scene.grid, Batch.laid], len, hl, he, len ▸ hr⟩
theorem inputs_spec (hs : IsSheet s { p with book := w.book }) {v} (hv : IsInner v w) (b : entries (inputsOf c d w).2.book < 2 ^ 30) :
    Sheet.inputs s st d v ⦃ n s' v' => n.val = (inputsOf c d w).1 ∧ IsSheet s' { p with book := (inputsOf c d w).2.book } ∧ IsInner v' (inputsOf c d w).2 ∧
      n.val + d.rows.val * d.cols.val * d.outer.val ≤ (inputsOf c d w).2.book.shorts ⦄ := by
  have find : firm.account.rows.find v.deref d ⦃ o => o.map (·.val) = (w.inner.find? (·.1 = d)).map (·.2) ⦄ := by
    unfold firm.account.rows.find firm.account.rows.find_loop
    rw [← hv.1]
    refine span_scan stepsSize _ (fun k => ∀ a ∈ v.val.take k, a.1 ≠ d) _ _ _ (by simp) (fun k it it' _ lt e no => ?_) fun it it' e no => ?_
    · have lt : k.val < v.val.length := by simpa using lt
      simp only [firm.account.rows.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at v.deref k (by simpa using lt), deref_val, getElem!_pos v.val k.val lt]
      have split := List.take_append_drop k.val v.val
      rw [List.drop_eq_getElem_cons lt] at split
      rw [List.take_succ_eq_append_getElem lt]
      generalize v.val[k.val] = x at split ⊢
      obtain ⟨x, n⟩ := x
      simp only [uncurry_apply_pair, show Dot.Insts.CoreCmpPartialEqDot.eq x d = _ from After.dot_is x d, bind_tc_ok, After.is_true]
      split <;> rename_i q
      · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        rw [← split, List.map_append, List.find?_append, List.find?_eq_none.2 (List.forall_mem_map.2 fun a m => by simpa using no a m)]; simp [q]
      · exact (spec_ok _).2 (.inl ⟨rfl, fun a m => (List.mem_append.1 m).elim (no a) fun m => List.mem_singleton.1 m ▸ q⟩)
    · simp only [firm.account.rows.find_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at no
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.find?_eq_none.2 (List.forall_mem_map.2 fun a m => by simpa using no a m)]; rfl⟩
  have := umax W
  have := cap_eq
  have lanes := hd.1.lanes
  unfold Sheet.inputs
  step with find as ⟨o, ho⟩
  unfold inputsOf at b ⊢
  cases o <;> cases e : w.inner.find? (·.1 = d) <;> rw [e] at ho b
  rotate_left
  · cases ho
  · cases ho
  swap
  · have := Nat.le_mul_of_pos_right (d.rows.val * d.cols.val) hd.1.sizes.1.1
    step as ⟨i, hi⟩
    step as ⟨n, hn⟩
    rw [hi] at hn
    step with fromElem_spec core.clone.CloneU32 0#u32 rfl n as ⟨z, hz⟩
    step with grid_spec W h hd hs z (L := .replicate n.val 0) ⟨by simp +contextual [hz, RedS], by simp [hz, resS]⟩ (some s.book.shorts) none as ⟨G, s1, e1, hG⟩
    subst e1
    have es := hs.book.1.shorts.1
    have few := hs.book.2.1.size
    have lv := congrArg List.length hv.1
    have := hv.2.2
    simp only [List.length_map] at lv few es
    step as ⟨N, hN⟩
    step as ⟨v', hv'⟩
    simp only [Option.map_some, Option.map_none, es, hn, Option.elim_none] at hG b hN ⊢
    refine ⟨trivial, sheet_grid hs hG hN (by simp) (grid_ok hd (by simp) (by simp) nofun) b, ⟨by simp [hv', hv.1, es], fun a m => ?_, by simp; omega⟩, le_rfl⟩
    exact (List.mem_append.1 m).elim (fun m => (hv.2.1 a m).trans (Nat.le_add_right ..)) fun m => by rw [List.mem_singleton.1 m]
  · have m := hv.2.1 _ (List.mem_of_find?_eq_some e)
    rw [show _ = d from of_decide_eq_true (List.find?_some (p := fun a : Dot × ℕ => decide (a.1 = d)) e)] at m
    exact (spec_ok _).2 ⟨Option.some.inj ho, hs, hv, (Nat.add_le_add_right (Option.some.inj ho).le _).trans m⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
