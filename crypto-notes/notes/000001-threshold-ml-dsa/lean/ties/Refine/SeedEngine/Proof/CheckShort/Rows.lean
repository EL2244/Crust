import Refine.SeedEngine.Proof.CheckShort.Base
/-! # The weighted rows of a line modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Short
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem along_sub (c d : ℕ → Fs) (g : ℕ) : along (fun i => c i - d i) g = along c g - along d g := by
  simp only [along, inP_sub, sub_mul, sum_sub_distrib]
theorem along_add (c d : ℕ → Fs) (g : ℕ) : along (fun i => c i + d i) g = along c g + along d g := by
  simp only [along, inP_add, add_mul, sum_add_distrib]
theorem along_zero (g : ℕ) : along (fun _ => 0) g = 0 := by simp [along, inP_zero]

section
variable (W : Words64) {s : store.Store} {x : ℕ → List Fs} {u : List Fs} {L : Line} (hc : L.count.val < cap)
  (h : Linear (HasShort s) (ShowsShort s) L x u)
  (hp : ∀ p ∈ L.form.products.val, ∀ a ∈ [p.1, p.2], HasShort s a (x a.val) ∧ (x a.val).length = L.count.val)
include W hp in
theorem products_spec (g n : Usize) (hg : 26 * g.val < L.count.val) (hn : n.val ≤ L.form.products.val.length) (row : fp.P) {y}
    (hr : IsP26 row y) : fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0 ⟨0#usize, n⟩ s L.form.products g row ⦃ r => IsP26 r (y + along
      (fun i => ((L.form.products.val.take n.val).map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum) g.val) ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0
  refine index_loop _ (fun k r => IsP26 r (y + along (fun i => ((L.form.products.val.take k).map fun p =>
    (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum) g.val)) _ _ _ _ (by simp) (by simpa [along_zero] using hr) ?_ ?_
  · intro t it it' r ht e hr
    have ht : t.val < L.form.products.val.length := by omega
    simp only [fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a, b⟩ ea
    have m := hp (a, b) (ea ▸ List.getElem_mem ht)
    have m1 := m a (by simp)
    have m2 := m b (by simp)
    refine spec_bind (lanes_spec W a g m1.1 (by omega)) fun v hv => spec_bind (lanes_spec W b g m2.1 (by omega)) fun w hw => ?_
    refine spec_bind (each_spec v w hv.1 hw.1) fun q hq => spec_bind (fp.P.plus_spec r q hr.1 hq.1) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, along_add, ← add_assoc, ← ea]
    rw [hr.2, hq.2] at hz
    convert hz using 2
    exact sum_congr rfl fun c hc => by simp only [hv.2 c (mem_range.1 hc), hw.2 c (mem_range.1 hc), inP_mul]
  · intro it it' r e hr
    simp only [fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

include W hc h hp
theorem rows_loop_spec (products : Bool) (rows : alloc.vec.Vec fp.P) (hl : rows.val.length = upto L.count.val 26) (hr : RedPs rows.val) :
    fp.P.Insts.Seed_engineCheckBig.rows_loop0 ⟨0#usize, rows.len⟩ s L.form L.wire L.public products rows ⦃ r =>
      Are fine elP r.val ((List.range rows.val.length).map (along (rowP L x u products))) ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckBig.rows_loop0
  refine index_loop _ (fun k (t : Form × alloc.vec.Vec fp.P) => t.1 = L.form ∧ t.2.val.length = rows.val.length ∧ RedPs t.2.val ∧
    ∀ g < k, (elsP t.2.val).getD g 0 = along (rowP L x u products) g) _ _ _ _ (by simp) ⟨rfl, rfl, hr, by simp⟩ ?_ ?_
  · rintro g it it' ⟨_, r⟩ hg e ⟨rfl, l1, r1, h1⟩
    dsimp only at l1 r1 h1
    have hg : g.val < rows.val.length := by simpa using hg
    have hg' : 26 * g.val < L.count.val := by have := mul_upto_lt L.count.val (b := 26) (by omega); omega
    simp only [fp.P.Insts.Seed_engineCheckBig.rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun o => o.1 = L.form.linear ∧
      IsP26 o.2 (along (fun i => L.form.linear.elim 0 fun a => (x a.val).getD i 0) g.val)) ?_ ?_
    · have := h.wires
      cases c : L.form.linear with
      | none => exact (spec_ok _).2 ⟨rfl, by simpa [along_zero] using isP26_zero⟩
      | some a =>
        obtain ⟨w1, w2⟩ := this a (by simp [c])
        exact spec_bind (lanes_spec W a g w1 (by omega)) fun v hv => (spec_ok _).2 ⟨rfl, hv.is⟩
    rintro ⟨_, a1⟩ ⟨rfl, ha1⟩
    dsimp only at ha1
    refine spec_bind (Pₘ := fun o => IsP26 o (along (fun i => (L.form.linear.elim 0 fun a => (x a.val).getD i 0) -
      L.wire.elim 0 fun a => (x a.val).getD i 0) g.val)) ?_ fun a2 ha2 => ?_
    · have := h.wires
      cases c : L.wire with
      | none => exact (spec_ok _).2 (by simpa using ha1)
      | some a =>
        obtain ⟨w1, w2⟩ := this a (by simp [c])
        refine spec_bind (lanes_spec W a g w1 (by omega)) fun v hv => spec_mono (fp.P.minus_spec a1 v ha1.1 hv.1) fun z hz => ?_
        rw [along_sub]
        rw [ha1.2, hv.is.2] at hz
        exact hz
    refine spec_bind (Pₘ := fun o => IsP26 o (along (linearAt L x u) g.val)) ?_ fun a3 ha3 => ?_
    · have := h.shown
      unfold linearAt
      cases c : L.public with
      | none => exact (spec_ok _).2 (by simpa using ha2)
      | some a =>
        obtain ⟨⟨l, e, r, eu⟩, w4⟩ := this a c
        obtain ⟨hw, e⟩ := List.getElem?_eq_some_iff.1 e
        rw [cap_eq] at hc
        refine spec_bind (public_spec s a hw) fun d hd => spec_bind (Batch.Proof.residues_spec d) fun v hv => ?_
        rw [hd, e] at hv
        have hv : v.val = l.val := hv
        rw [← hv] at r eu
        have lv : v.val.length = L.count.val := by rw [← w4, ← eu, List.length_map]
        refine spec_bind (group_spec W v g r (by omega) (by omega)) fun q hq => ?_
        rw [eu] at hq
        refine spec_mono (fp.P.minus_spec a2 q ha2.1 hq.1) fun z hz => ?_
        rw [along_sub]
        rw [ha2.2, hq.is.2] at hz
        exact hz
    refine spec_bind (Pₘ := fun n : Usize => n.val = if products then L.form.products.val.length else 0) (by cases products <;> simp) fun n hn => ?_
    refine spec_bind (products_spec W hp g n hg' (by rw [hn]; split <;> omega) a3 ha3) fun a4 ha4 => ?_
    have e4 : IsP26 a4 (along (rowP L x u products) g.val) := by
      rw [← along_add, hn] at ha4
      unfold rowP
      cases products <;> simpa using ha4
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec r g (by show _ < r.val.length; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    have := (self_are r1).set (c := a4) e4 g.val
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa using l1, by rw [alloc.vec.Vec.set_val_eq]; exact this.1, fun j hj => ?_⟩
    dsimp only
    rw [alloc.vec.Vec.set_val_eq, show elsP _ = _ from this.2, getD_set]
    split <;> rename_i c
    · rw [c.1]
    · exact h1 j (by rw [elsP, List.length_map] at c; omega)
  · rintro it it' ⟨_, r⟩ e ⟨rfl, l1, r1, h1⟩
    simp only [fp.P.Insts.Seed_engineCheckBig.rows_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, ext_getD (by simpa using l1) fun k hk => ?_⟩
    have hk : k < rows.val.length := by rw [List.length_map] at hk; exact l1 ▸ hk
    rw [show (r.val.map elP).getD k 0 = _ from h1 k (by simpa using hk), getD_range_map, if_pos hk]

omit W hc in
/-- No row lies past the count of the line. -/
theorem rowP_past (products : Bool) {i : ℕ} (hi : L.count.val ≤ i) : rowP L x u products i = 0 := by
  have e1 : (L.form.linear.elim 0 fun a => (x a.val).getD i 0) = 0 := by
    have := h.wires
    cases c : L.form.linear with
    | none => rfl
    | some a => exact getD_past ((this a (by simp [c])).2 ▸ hi)
  have e2 : (L.wire.elim 0 fun a => (x a.val).getD i 0) = 0 := by
    have := h.wires
    cases c : L.wire with
    | none => rfl
    | some a => exact getD_past ((this a (by simp [c])).2 ▸ hi)
  have e3 : (L.public.elim 0 fun _ => u.getD i 0) = 0 := by
    cases c : L.public with
    | none => rfl
    | some a => exact getD_past ((h.shown a c).2 ▸ hi)
  have e4 : (L.form.products.val.map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum = 0 := List.sum_eq_zero fun z hz => by
    obtain ⟨p, m, rfl⟩ := List.mem_map.1 hz
    rw [getD_past ((hp p m p.1 (by simp)).2 ▸ hi), zero_mul]
  rw [rowP, linearAt, e1, e2, e3, e4, ite_self, sub_zero, sub_zero, add_zero]

theorem rowsP (P : Plan) (w : Slice fp.P) (products : Bool) (hw : RedPs w.val) (hl : upto L.count.val 26 ≤ w.val.length) :
    fp.P.Insts.Seed_engineCheckBig.rows P s L w products ⦃ r => IsP26 r (∑ i ∈ range L.count.val,
      (elsP w.val).getD (i / 26) 0 * genP ^ (i % 26) * inP (rowP L x u products i)) ⦄ := by
  have d := degP
  unfold fp.P.Insts.Seed_engineCheckBig.rows
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by omega)) fun n en => ?_
  have en : n.val = upto L.count.val 26 := by rw [en, d]; rfl
  refine spec_bind (fromElem_spec _ _ rfl n) fun z hz => ?_
  have lz : z.val.length = upto L.count.val 26 := by rw [hz, List.length_replicate, en]
  refine spec_bind (rows_loop_spec W hc h hp products z lz fun a ha => ?_) fun r hr => ?_
  · rw [hz] at ha; exact List.eq_of_mem_replicate ha ▸ isP26_zero.1
  have lr : r.val.length = upto L.count.val 26 := by simpa [lz] using hr.length
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ w (by simp; omega)) fun v ⟨hv, lv⟩ => ?_
  have hv : v.val = w.val.take r.val.length := by simpa [List.slice] using hv
  refine spec_bind (fp.P.dot_spec v _ (fun a ha => hw a (List.mem_of_mem_take (hv ▸ ha))) (by rw [deref_val]; exact hr.1)
    (by rw [deref_val, hv, List.length_take]; omega)) fun o ho => ?_
  obtain ⟨m, hm⟩ := wipe_vec _ blank_P r
  simp only [hm, bind_tc_ok, spec_ok]
  convert ho using 1
  rw [deref_val, show elsP r.val = _ from hr.2, hv, dot_getD _ _ (n := upto L.count.val 26) (by simp; omega), lz, lr]
  have hc := le_mul_upto L.count.val (b := 26) (by omega)
  rw [sum_subset (range_subset_range.2 hc) (f := fun i => (elsP w.val).getD (i / 26) 0 * genP ^ (i % 26) * inP (rowP L x u products i))
    fun i _ hi => by rw [rowP_past h hp products (by simpa using hi), inP_zero, mul_zero], Nat.mul_comm,
    SeedEngine.Proof.Check.sum_blocks]
  refine sum_congr rfl fun g hg => ?_
  have hg := mem_range.1 hg
  rw [elsP, elsP, List.map_take, getD_take, if_pos hg, getD_range_map, if_pos hg, along, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha
  rw [show (g * 26 + a) / 26 = g by omega, show (g * 26 + a) % 26 = a by omega, Nat.mul_comm g]
  ring
end

end Refine.SeedEngine.Batch.Check.Proof.Short
