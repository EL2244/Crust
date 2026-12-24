import Refine.SeedEngine.Proof.Check.ResiduesBase
/-! # The weighted rows of a line of residues -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

/-- The lanes of group g along the basis. -/
def along (c : ℕ → F) (g : ℕ) : F := ∑ a ∈ range 11, c (11 * g + a) * genF ^ a
theorem along_sub (c d : ℕ → F) (g : ℕ) : along (fun i => c i - d i) g = along c g - along d g := by
  simp only [along, sub_mul, sum_sub_distrib]
theorem along_add (c d : ℕ → F) (g : ℕ) : along (fun i => c i + d i) g = along c g + along d g := by
  simp only [along, add_mul, sum_add_distrib]
theorem along_zero (g : ℕ) : along (fun _ => 0) g = 0 := by simp [along]
theorem entryF {L : Line} (h : L.ring = .Residue) (v : Vec) (i : ℕ) : entry checkF L v i = inF (v.qs.getD i 0) := by
  rw [entry, if_pos (show L.ring = checkF.small from h), lanesF_getD]
theorem Grp.isF {r : fq.F} {v : Vec} {g : ℕ} (h : Grp r v.qs g) {L : Line} (hL : L.ring = .Residue) : IsF r (along (entry checkF L v) g) :=
  ⟨h.1, by rw [h.el, along]; simp only [entryF hL]⟩

theorem add_lanes_spec (row x y : fq.F) (hr : Red row.val) (hx : Red x.val) (hy : Red y.val) :
    fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0 ⟨0#usize, fq.DEGREE⟩ row x y ⦃ r =>
      IsF r (elF row + ∑ a ∈ range 11, inF (res x.val[a]!) * inF (res y.val[a]!) * genF ^ a) ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0
  have d := degree_val
  refine index_loop _ (fun k (t : fq.F × fq.F × fq.F) => t.2 = (x, y) ∧
    (∀ a < k, IsQ t.1.val[a]! (res row.val[a]! + res x.val[a]! * res y.val[a]!)) ∧ ∀ a, k ≤ a → t.1.val[a]! = row.val[a]!)
    _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨r, _⟩ hi e ⟨rfl, h1, h2⟩
    have hi : i.val < (11#usize).val := by rw [d] at hi; exact hi
    simp only [fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec r i hi) fun u eu => spec_bind (at_spec x i hi) fun v ev => spec_bind (at_spec y i hi) fun w ew => ?_
    rw [h2 _ le_rfl] at eu
    refine spec_bind (mulQ_spec v w (ev ▸ isQ_self (red_get hx _)) (ew ▸ isQ_self (red_get hy _))) fun p hp => ?_
    refine spec_bind (addQ_spec u p (eu ▸ isQ_self (red_get hr _)) hp) fun s hs => ?_
    refine spec_bind (Array.update_spec r i s (by simpa using hi)) fun z ez => (spec_ok _).2 ⟨_, rfl, rfl, fun a ha => ?_, fun a ha => ?_⟩
    · by_cases c : i.val = a
      · subst c; rw [ez, set_same _ _ _ hi, ← eu, ← ev, ← ew]; exact hs
      · rw [ez, set_other _ _ _ c]; exact h1 a (by omega)
    · rw [ez, set_other _ _ _ (by omega)]; exact h2 a (by omega)
  · rintro it it' ⟨r, _⟩ e ⟨rfl, h1, -⟩
    simp only [fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, isF_of _ (fun a ha => h1 a (d ▸ ha)) ?_⟩
    simp only [elF_res row, inF_add, inF_mul, add_mul, sum_add_distrib]

/-- A line on residues whose vectors are there, where the store holds the values of its reply. -/
structure OnQ (P : Plan) (s : store.Store) (x : Mem) (L : Line) : Prop where
  ring : L.ring = checkF.small
  count : L.count.val < cap
  form : FormOk P L.form checkF.small L.count.val ∧ ∀ w ∈ formWires L.form, (x.points w).There
  wire : ∀ a ∈ L.wire, IsWire P a.val checkF.small L.count.val ∧ (x.points a.val).There
  shown : ∀ u ∈ L.public, u.val < P.publics.val.length ∧ IsVec (deg P) 1 .Residue L.count.val s.publics.val[u.val]! (x.publics u.val) ∧
    (x.publics u.val).There
theorem onQ {P s x L} (hs : Stands P s x) (h : Small checkF P x L) : OnQ P s x L := ⟨h.ring, h.count, h.form, h.wire, fun u m => by
  obtain ⟨⟨w1, w2, w3, w5⟩, w4⟩ := h.shown u m
  have := hs.publics.at w1 w5
  rw [show (shown P u.val).ring = .Residue from w2, w3] at this
  exact ⟨w1, this, w4⟩⟩

section
variable (W : Words64) {P : Plan} {s : store.Store} {x : Mem} (hP : Check.All.Base P) (hs : Stands P s x) {L : Line} (h : OnQ P s x L)
include W hP hs h
theorem wire_spec (w : Wire) (g : Usize) (hw : IsWire P w.val .Residue L.count.val) (t : (x.points w.val).There) (hg : 11 * g.val < L.count.val) :
    check.residues.lanes s w g ⦃ r => Grp r (x.points w.val).qs g.val ⦄ :=
  lanes_spec W hP hs w g ⟨hw.1, hw.2.1, hw.2.2 ▸ hg⟩ t
theorem products_spec (g n : Usize) (hg : 11 * g.val < L.count.val) (hn : n.val ≤ L.form.products.val.length) (row : fq.F) {y} (hr : IsF row y) :
    fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0 ⟨0#usize, n⟩ s L.form.products g row ⦃ r => IsF r (y + along (fun i =>
      ((L.form.products.val.take n.val).map fun p => entry checkF L (x.points p.1.val) i * entry checkF L (x.points p.2.val) i).sum) g.val) ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0
  refine index_loop _ (fun k r => IsF r (y + along (fun i => ((L.form.products.val.take k).map fun p =>
    entry checkF L (x.points p.1.val) i * entry checkF L (x.points p.2.val) i).sum) g.val)) _ _ _ _ (by simp)
    (by simpa [along_zero] using hr) ?_ ?_
  · intro t it it' r ht e hr
    have ht : t.val < L.form.products.val.length := by omega
    have mem : ∀ w, w = L.form.products.val[t.val].1.val ∨ w = L.form.products.val[t.val].2.val → w ∈ formWires L.form := fun w hw =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.getElem_mem ht, by simpa using hw⟩)
    simp only [fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a, b⟩ ea
    have m1 := mem a.val (.inl (by rw [← ea]))
    have m2 := mem b.val (.inr (by rw [← ea]))
    refine spec_bind (wire_spec W hP hs h a g (h.form.1.2.2 _ m1) (h.form.2 _ m1) hg) fun u hu => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a', b'⟩ ea'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ea'.trans ea.symm)
    refine spec_bind (wire_spec W hP hs h b' g (h.form.1.2.2 _ m2) (h.form.2 _ m2) hg) fun v hv => ?_
    refine spec_bind (add_lanes_spec r u v hr.1 hu.1 hv.1) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, along_add, ← add_assoc, ← ea]
    rw [hr.2] at hz
    convert hz using 2
    exact sum_congr rfl fun c hc => by simp only [hu.2 c (mem_range.1 hc), hv.2 c (mem_range.1 hc), entryF h.ring]
  · intro it it' r e hr
    simp only [fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

/-- The value of row i. -/
def rowAt (x : Mem) (L : Line) (products : Bool) (i : ℕ) : F := plain checkF x L i + if products then productsAt checkF x.points L i else 0
theorem rows_loop_spec (products : Bool) (rows : alloc.vec.Vec fq.F) (hl : rows.val.length = upto L.count.val 11) (hr : RedF rows.val) :
    fq.F.Insts.Seed_engineCheckBig.rows_loop0 ⟨0#usize, rows.len⟩ s L.form L.wire L.public products rows ⦃ r =>
      Are (fun a : fq.F => Red a.val) elF r.val ((List.range rows.val.length).map (along (rowAt x L products))) ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.rows_loop0
  refine index_loop _ (fun k (t : Form × alloc.vec.Vec fq.F) => t.1 = L.form ∧ t.2.val.length = rows.val.length ∧ RedF t.2.val ∧
    ∀ g < k, (t.2.val.map elF).getD g 0 = along (rowAt x L products) g) _ _ _ _ (by simp) ⟨rfl, rfl, hr, by simp⟩ ?_ ?_
  · rintro g it it' ⟨_, r⟩ hg e ⟨rfl, l1, r1, h1⟩
    dsimp only at l1 r1 h1
    have hg : g.val < rows.val.length := by simpa using hg
    have hg' : 11 * g.val < L.count.val := by have := mul_upto_lt L.count.val (b := 11) (by omega); omega
    simp only [fq.F.Insts.Seed_engineCheckBig.rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun o => o.1 = L.form.linear ∧
      IsF o.2 (along (fun i => L.form.linear.elim 0 fun a => entry checkF L (x.points a.val) i) g.val)) ?_ ?_
    · cases c : L.form.linear with
      | none => exact (spec_ok _).2 ⟨rfl, by simpa [along_zero] using isF_zero⟩
      | some a =>
        have m : a.val ∈ formWires L.form := List.mem_append_right _ (by simp [c])
        exact spec_bind (wire_spec W hP hs h a g (h.form.1.2.2 _ m) (h.form.2 _ m) hg') fun u hu => (spec_ok _).2 ⟨rfl, hu.isF h.ring⟩
    rintro ⟨_, a1⟩ ⟨rfl, ha1⟩
    dsimp only at ha1
    refine spec_bind (Pₘ := fun o => IsF o (along (fun i => (L.form.linear.elim 0 fun a => entry checkF L (x.points a.val) i) -
      L.wire.elim 0 fun a => entry checkF L (x.points a.val) i) g.val)) ?_ fun a2 ha2 => ?_
    · have := h.wire
      cases c : L.wire with
      | none => exact (spec_ok _).2 (by simpa using ha1)
      | some a =>
        obtain ⟨w1, w2⟩ := this a c
        refine spec_bind (wire_spec W hP hs h a g w1 w2 hg') fun u hu => spec_mono (minusF_spec a1 u ha1.1 hu.1) fun z hz => ?_
        rw [along_sub]
        rw [ha1.2, (hu.isF h.ring).2] at hz
        exact hz
    refine spec_bind (Pₘ := fun o => IsF o (along (plain checkF x L) g.val)) ?_ fun a3 ha3 => ?_
    · have := h.shown
      unfold plain
      cases c : L.public with
      | none => exact (spec_ok _).2 (by simpa using ha2)
      | some a =>
        obtain ⟨w1, hd, w4⟩ := this a c
        have hc := h.count
        rw [cap_eq] at hc
        refine spec_bind (public_spec s a (hs.publics.1 ▸ w1)) fun d ed => spec_bind (Batch.Proof.residues_spec d) fun v hv => ?_
        rw [getElem!_pos s.publics.val _ (hs.publics.1 ▸ w1), ← ed] at hd
        obtain ⟨e, r, l⟩ := hd.residuesIn
        rw [← hv] at e r l
        refine spec_bind (group_spec W v g r (by rw [l w4]; omega) (by rw [l w4]; omega)) fun u hu => ?_
        rw [e] at hu
        refine spec_mono (minusF_spec a2 u ha2.1 hu.1) fun z hz => ?_
        rw [along_sub]
        rw [ha2.2, (hu.isF h.ring).2] at hz
        exact hz
    refine spec_bind (Pₘ := fun n : Usize => n.val = if products then L.form.products.val.length else 0) (by cases products <;> simp) fun n hn => ?_
    refine spec_bind (products_spec W hP hs h g n hg' (by rw [hn]; split <;> omega) a3 ha3) fun a4 ha4 => ?_
    have e4 : IsF a4 (along (rowAt x L products) g.val) := by
      rw [← along_add, hn] at ha4
      unfold rowAt productsAt
      cases products <;> simpa using ha4
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec r g (by show _ < r.val.length; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    have := (are_self (good := fun a : fq.F => Red a.val) (el := elF) r1).set (c := a4) e4 g.val
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa using l1, by rw [alloc.vec.Vec.set_val_eq]; exact this.1, fun j hj => ?_⟩
    dsimp only
    rw [alloc.vec.Vec.set_val_eq, this.2, getD_set]
    split <;> rename_i c
    · rw [c.1]
    · exact h1 j (by rw [List.length_map] at c; omega)
  · rintro it it' ⟨_, r⟩ e ⟨rfl, l1, r1, h1⟩
    simp only [fq.F.Insts.Seed_engineCheckBig.rows_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, ext_getD (by simpa using l1) fun k hk => ?_⟩
    have hk : k < rows.val.length := by rw [List.length_map] at hk; exact l1 ▸ hk
    rw [h1 k (by simpa using hk), getD_range_map, if_pos hk]

omit W hP in
/-- No row lies past the count of the line. -/
theorem rowAt_past (products : Bool) {i : ℕ} (hi : L.count.val ≤ i) : rowAt x L products i = 0 := by
  have pt : ∀ w, IsWire P w .Residue L.count.val → (x.points w).There → entry checkF L (x.points w) i = 0 := fun w hw t => by
    have := hs.point hw.1
    rw [hw.2.1, hw.2.2] at this
    obtain ⟨e, -, l⟩ := this.residuesIn
    rw [entryF h.ring, List.getD_eq_default _ _ (by rw [← e, List.length_map, l t]; exact hi), inF_zero]
  have e1 : (L.form.linear.elim 0 fun a => entry checkF L (x.points a.val) i) = 0 := by
    cases c : L.form.linear with
    | none => rfl
    | some a =>
      have m : a.val ∈ formWires L.form := List.mem_append_right _ (by simp [c])
      exact pt _ (h.form.1.2.2 _ m) (h.form.2 _ m)
  have e2 : (L.wire.elim 0 fun a => entry checkF L (x.points a.val) i) = 0 := by
    cases c : L.wire with
    | none => rfl
    | some a => exact pt _ (h.wire a c).1 (h.wire a c).2
  have e3 : (L.public.elim 0 fun a => entry checkF L (x.publics a.val) i) = 0 := by
    cases c : L.public with
    | none => rfl
    | some a =>
      obtain ⟨-, this, w4⟩ := h.shown a c
      obtain ⟨e, -, l⟩ := this.residuesIn
      show entry checkF L _ i = 0
      rw [entryF h.ring, List.getD_eq_default _ _ (by rw [← e, List.length_map, l w4]; exact hi), inF_zero]
  have e4 : productsAt checkF x.points L i = 0 := List.sum_eq_zero fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have m : p.1.val ∈ formWires L.form := List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    rw [pt _ (h.form.1.2.2 _ m) (h.form.2 _ m), zero_mul]
  simp [rowAt, plain, e1, e2, e3, e4]

theorem rowsF (w : Slice fq.F) (products : Bool) (hw : RedF w.val) (hl : upto L.count.val 11 ≤ w.val.length) :
    fq.F.Insts.Seed_engineCheckBig.rows P s L w products ⦃ r => IsF r (∑ i ∈ range L.count.val,
      rowWeight checkF (L, w.val.map elF) i * rowAt x L products i) ⦄ := by
  have d := degree_val
  unfold fq.F.Insts.Seed_engineCheckBig.rows
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by omega)) fun n en => ?_
  have en : n.val = upto L.count.val 11 := by rw [en, d]; rfl
  refine spec_bind (fromElem_spec _ _ rfl n) fun z hz => ?_
  have lz : z.val.length = upto L.count.val 11 := by rw [hz, List.length_replicate, en]
  refine spec_bind (rows_loop_spec W hP hs h products z lz fun a ha => ?_) fun r hr => ?_
  · rw [hz] at ha; exact List.eq_of_mem_replicate ha ▸ isF_zero.1
  have lr : r.val.length = upto L.count.val 11 := by simpa [lz] using hr.length
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ w (by simp; omega)) fun u ⟨hu, lu⟩ => ?_
  have hu : u.val = w.val.take r.val.length := by simpa [List.slice] using hu
  refine spec_bind (dotF_spec u _ (fun a ha => hw a (List.mem_of_mem_take (hu ▸ ha))) (by rw [deref_val]; exact hr.1)
    (by rw [deref_val, hu, List.length_take]; omega)) fun o ho => ?_
  obtain ⟨m, hm⟩ := each_ok (zeroize.Zeroize.Blanket fq.F.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, defaultF⟩) r.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok, spec_ok]
  convert ho using 1
  rw [deref_val, elsF, elsF, hr.2, hu, dot_getD _ _ (n := upto L.count.val 11) (by simp; omega), lz, lr]
  have hc := le_mul_upto L.count.val (b := 11) (by omega)
  rw [sum_subset (range_subset_range.2 hc) (f := fun i => rowWeight checkF (L, w.val.map elF) i * rowAt x L products i)
    fun i _ hi => by rw [rowAt_past hs h products (by simpa using hi), mul_zero], Nat.mul_comm, SeedEngine.Proof.Check.sum_blocks]
  refine sum_congr rfl fun g hg => ?_
  have hg := mem_range.1 hg
  rw [List.map_take, getD_take, if_pos hg, getD_range_map, if_pos hg, along, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha
  rw [rowWeight, if_pos h.ring, show checkF.pack = 11 from rfl, show (g * 11 + a) / 11 = g by omega, show (g * 11 + a) % 11 = a by omega,
    Nat.mul_comm g, show checkF.basis = genF from rfl]
  ring
end

end Refine.SeedEngine.Batch.Check.Proof
