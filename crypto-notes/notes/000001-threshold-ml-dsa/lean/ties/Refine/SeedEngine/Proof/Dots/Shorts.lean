import Refine.SeedEngine.Proof.Dots.Own
import Refine.SeedEngine.Proof.Short
import Refine.SeedEngine.Proof.CheckBits.Wipe
import Refine.SeedEngine.Proof.Roots.Base
/-! # The joined products of a dot modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.SeedEngine.Proof.Residue

theorem degree26 : fp.DEGREE.val = 26 := by unfold fp.DEGREE; rfl
theorem room4000 : fp.ROOM.val = 4000 := by unfold fp.ROOM fp.MOST_ROOM; rfl
theorem cast_mod (x : ℕ) : ((x % 1021 : ℕ) : P26) = x := by rw [← Rabin.inP_nat, ZMod.natCast_mod, Rabin.inP_nat]
theorem redS_get {l : List U32} (h : RedS l) (i : ℕ) : (l[i]!).val < 1021 := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; decide
theorem redS_of {l : List U32} (h : ∀ i < l.length, (l[i]!).val < 1021) : RedS l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [getElem!_pos l i hi] at this
theorem zero26 (j : ℕ) : ((Array.repeat 26#usize 0#u32).val[j]!).val = 0 := by rw [Array.repeat_val, replicate_zero rfl]
/-- out with the elements y appended. -/
def Adds (out r : alloc.vec.Vec fp.P) (y : List P26) : Prop := ∃ v, r.val = out.val ++ v ∧ RedPs v ∧ elsP v = y
theorem Adds.push {out r r' : alloc.vec.Vec fp.P} {f : ℕ → P26} {k : ℕ} {a : fp.P} (h : Adds out r ((List.range k).map f))
    (e : r'.val = r.val ++ [a]) (ha : IsP26 a (f k)) : Adds out r' ((List.range (k + 1)).map f) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  refine ⟨v ++ [a], by rw [e, h1, List.append_assoc], fun b hb => (List.mem_append.1 hb).elim (h2 b) fun c => ?_, ?_⟩
  · rw [List.mem_singleton.1 c]; exact ha.1
  · rw [List.range_succ, List.map_append, ← h3, elsP, List.map_append]; simp [elsP, ha.2]
theorem Adds.length {out r : alloc.vec.Vec fp.P} {y} (h : Adds out r y) : r.val.length = out.val.length + y.length := by
  obtain ⟨v, h1, -, h3⟩ := h
  rw [h1, ← h3, List.length_append, elsP, List.length_map]

theorem columnsP_spec (laid : Slice U32) (cols : Usize) (out : alloc.vec.Vec fp.P) {len : ℕ} (h1 : 1 ≤ cols.val) (h26 : cols.val ≤ 26)
    (hl : laid.val.length = cols.val * len) (hr : RedS laid.val) (ho : out.val.length + len < Usize.max) :
    check.dots.columns laid cols out ⦃ r => Adds out r ((List.range len).map fun n =>
      ∑ c ∈ range cols.val, genP ^ c * ((laid.val[c * len + n]!).val : P26)) ⦄ := by
  have := laid.property
  unfold check.dots.columns check.dots.columns_loop0
  step as ⟨w, ew⟩
  obtain rfl : len = w.val := by rw [ew, show laid.len.val = laid.val.length by simp, hl, Nat.mul_div_cancel_left _ h1]
  refine index_loop _ (fun k r => Adds out r ((List.range k).map fun n =>
    ∑ c ∈ range cols.val, genP ^ c * ((laid.val[c * w.val + n]!).val : P26))) _ _ _ _ (by simp) ⟨[], by simp, by simp [RedPs], rfl⟩ ?_ ?_
  · intro n it it' r hn e h
    simp only [check.dots.columns_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x : Array U32 26#usize => (∀ j, (0#usize).val ≤ j → j < cols.val → x.val[j]! = laid.val[j * w.val + n.val]!) ∧
      ∀ j, j < (0#usize).val ∨ cols.val ≤ j → x.val[j]! = (Array.repeat 26#usize 0#u32).val[j]!) ?_ fun x ⟨hx, hz⟩ => ?_
    · unfold check.dots.columns_loop0_loop0
      refine fill_loop _ (fun j v => v = laid.val[j * w.val + n.val]!) _ _ _ (by simp) h26 ?_ ?_
      · intro c it it' x _ hc e _ _
        have := block_lt hc hn
        simp only [check.dots.columns_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨i, ei⟩
        step as ⟨i1, e1⟩
        refine spec_bind (slice_at_spec laid i1 (by omega)) fun v ev => ?_
        exact spec_bind (Array.update_spec x c v (by simp; omega)) fun _ e => (spec_ok _).2 (by rw [e, ev, e1, ei])
      · intro it it' x e
        simp [check.dots.columns_loop0_loop0.body, e]
    have lr := h.length
    rw [List.length_map, List.length_range] at lr
    refine spec_bind (alloc.vec.Vec.push_spec r x (by omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, h.push er ⟨redS_of fun j _ => ?_, ?_⟩⟩
    · by_cases c : j < cols.val
      · rw [hx j (by simp) c]; exact redS_get hr _
      · rw [hz j (.inr (by omega)), zero26]; omega
    · rw [elP_eq, ← sum_subset (range_subset_range.2 h26) fun j _ hj => by
        rw [hz j (.inr (by simpa using hj)), zero26, Nat.cast_zero, zero_mul]]
      exact sum_congr rfl fun j hj => by rw [hx j (by simp) (mem_range.1 hj), mul_comm]
  · intro it it' r e h
    simp only [check.dots.columns_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem add_scaled_spec (sum : Array U32 26#usize) (a : U32) (w : fp.P) {B : ℕ} (hs : ∀ k < 26, (sum.val[k]!).val ≤ B) (ha : a.val < 1021)
    (hw : RedS w.val) (hB : B + 1040400 < 2 ^ 32) :
    check.dots.add_scaled sum a w ⦃ r => ∀ k < 26, (r.val[k]!).val = (sum.val[k]!).val + a.val * (w.val[k]!).val ⦄ := by
  have d := degree26
  unfold check.dots.add_scaled check.dots.add_scaled_loop
  refine index_loop _ (fun k (t : Array U32 26#usize × fp.P) => t.2 = w ∧
    (∀ j < k, (t.1.val[j]!).val = (sum.val[j]!).val + a.val * (w.val[j]!).val) ∧ ∀ j, k ≤ j → t.1.val[j]! = sum.val[j]!)
    _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨r, _⟩ hi e ⟨rfl, h1, h2⟩
    have hi : i.val < (26#usize).val := by rw [d] at hi; exact hi
    simp only [check.dots.add_scaled_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (at_spec r i hi) fun u eu => spec_bind (at_spec _ i hi) fun v ev => ?_
    rw [h2 _ le_rfl] at eu
    refine spec_bind (Array.update_spec r i _ (by simpa using hi)) fun z ez => (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : i.val = j
      · subst c
        have h1 := hs _ hi
        have h2 := redS_get hw i.val
        rw [ez, set_same _ _ _ hi, ← eu, ← ev] at *
        have : a.val * v.val ≤ 1020 * 1020 := Nat.mul_le_mul (by omega) (by omega)
        simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, show UScalar.size .U32 = 4294967296 by simp [U32.size, U32.numBits]]
        omega
      · rw [ez, set_other _ _ _ c]; exact h1 j (by omega)
    · rw [ez, set_other _ _ _ (by omega)]; exact h2 j (by omega)
  · rintro it it' ⟨r, _⟩ e ⟨rfl, h1, -⟩
    simp only [check.dots.add_scaled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => h1 k (d ▸ hk)⟩

theorem reduce_all_spec (sum : Array U32 26#usize) :
    check.dots.reduce_all sum ⦃ r => ∀ k < 26, (r.val[k]!).val = (sum.val[k]!).val % 1021 ⦄ := by
  have d := degree26
  unfold check.dots.reduce_all check.dots.reduce_all_loop
  refine spec_mono (fill_loop _ (fun j (v : U32) => v.val = (sum.val[j]!).val % 1021) _ _ sum (by simp) d.le ?_ ?_)
    fun r h k hk => h.1 k (by simp) (d ▸ hk)
  · intro i it it' x _ hi e _ h
    have hi : i.val < (26#usize).val := by rw [d] at hi; exact hi
    simp only [check.dots.reduce_all_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec x i hi) fun u eu => spec_bind (fp.reduce_spec u) fun v ev => ?_
    exact spec_bind (Array.update_spec x i v (by simpa using hi)) fun _ e =>
      (spec_ok _).2 ⟨v, by rw [ev, eu, h _ (.inr le_rfl)], by rw [e]⟩
  · intro it it' x e
    simp [check.dots.reduce_all_loop.body, e]

theorem scaled_spec (laid : Slice U32) (d : Dot) (w : Slice fp.P) (out : alloc.vec.Vec fp.P) (h1 : 1 ≤ d.outer.val)
    (hl : laid.val.length = d.rows.val * (d.inner.val * d.outer.val)) (hr : RedS laid.val) (hw : RedPs w.val)
    (hc : d.rows.val * d.outer.val ≤ w.val.length) (ho : out.val.length + d.inner.val * d.outer.val < Usize.max) :
    check.dots.scaled laid d w out ⦃ r => Adds out r ((List.range (d.inner.val * d.outer.val)).map fun n => ∑ r ∈ range d.rows.val,
      (elsP w.val).getD (r * d.outer.val + n % d.outer.val) 0 * ((laid.val[r * (d.inner.val * d.outer.val) + n]!).val : P26)) ⦄ := by
  have := laid.property
  have := w.property
  have room := room4000
  unfold check.dots.scaled check.dots.scaled_loop0
  step as ⟨len, el⟩
  rw [← el] at hl ho ⊢
  refine index_loop _ (fun k r => Adds out r ((List.range k).map fun n => ∑ r ∈ range d.rows.val,
    (elsP w.val).getD (r * d.outer.val + n % d.outer.val) 0 * ((laid.val[r * len.val + n]!).val : P26))) _ _ _ _ (by simp)
    ⟨[], by simp, by simp [RedPs], rfl⟩ ?_ ?_
  · intro n it it' r hn e h
    simp only [check.dots.scaled_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x : Array U32 26#usize => IsP26 x (∑ r ∈ range d.rows.val,
      (elsP w.val).getD (r * d.outer.val + n.val % d.outer.val) 0 * ((laid.val[r * len.val + n.val]!).val : P26))) ?_ fun x hx => ?_
    · unfold check.dots.scaled_loop0_loop0
      refine index_loop _ (fun k (x : Array U32 26#usize) => (∀ j < 26, (x.val[j]!).val ≤ 1020 + k % 4000 * 1040400) ∧
        (k = d.rows.val → ∀ j < 26, (x.val[j]!).val < 1021) ∧ elP x = ∑ r ∈ range k,
        (elsP w.val).getD (r * d.outer.val + n.val % d.outer.val) 0 * ((laid.val[r * len.val + n.val]!).val : P26)) _ _ _ _ (by simp)
        ⟨fun j _ => by rw [zero26]; omega, fun _ j _ => by rw [zero26]; omega, by simp only [elP_eq, zero26]; simp⟩ ?_ ?_
      · rintro t it it' x ht e ⟨b1, -, b3⟩
        have l1 := block_lt ht hn
        have l2 := block_lt ht (Nat.mod_lt n.val h1)
        simp only [check.dots.scaled_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        refine spec_bind (slice_at_spec laid i3 (by omega)) fun a ea => ?_
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        have h7 : i7.val < w.val.length := by omega
        refine spec_bind (Slice.index_usize_spec w i7 h7) fun p ep => ?_
        have rp : RedS p.val := hw p (ep ▸ List.getElem_mem h7)
        have ra : a.val < 1021 := ea ▸ redS_get hr _
        refine spec_bind (add_scaled_spec x a p b1 ra rp (by omega)) fun y hy => ?_
        have by1 : ∀ j < 26, (y.val[j]!).val ≤ 1020 + (t.val % 4000 + 1) * 1040400 := fun j hj => by
          have := b1 j hj
          have : a.val * (p.val[j]!).val ≤ 1020 * 1020 := Nat.mul_le_mul (by omega) (by have := redS_get rp j; omega)
          rw [hy j hj]; omega
        have ey : elP y = ∑ r ∈ range (t.val + 1),
            (elsP w.val).getD (r * d.outer.val + n.val % d.outer.val) 0 * ((laid.val[r * len.val + n.val]!).val : P26) := by
          rw [sum_range_succ, ← b3, ← e2, ← e3, ← ea, ← e5, ← e6, ← e7, elsP, List.getD_eq_getElem _ _ (by simpa using h7), List.getElem_map,
            ← ep, elP_eq, elP_eq, elP_eq, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun j hj => by rw [hy j (mem_range.1 hj)]; push_cast; ring
        have closed : check.dots.reduce_all y ⦃ z => (∀ j < 26, (z.val[j]!).val ≤ 1020 + (t.val + 1) % 4000 * 1040400) ∧
            (t.val + 1 = d.rows.val → ∀ j < 26, (z.val[j]!).val < 1021) ∧ elP z = ∑ r ∈ range (t.val + 1),
            (elsP w.val).getD (r * d.outer.val + n.val % d.outer.val) 0 * ((laid.val[r * len.val + n.val]!).val : P26) ⦄ := by
          refine spec_mono (reduce_all_spec y) fun z hz => ⟨fun j hj => by rw [hz j hj]; omega, fun _ j hj => by rw [hz j hj]; omega, ?_⟩
          rw [← ey, elP_eq, elP_eq]
          exact sum_congr rfl fun j hj => by rw [hz j (mem_range.1 hj), cast_mod]
        step as ⟨i8, e8⟩
        step as ⟨i10, e10⟩
        split <;> rename_i c
        · exact spec_bind closed fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
        · have c : ¬ (t.val + 1) % 4000 = 0 := fun k => c (by rw [UScalar.eq_equiv, e10, e8, room, k]; rfl)
          step as ⟨i11, e11⟩
          split <;> rename_i c'
          · exact spec_bind closed fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
          · have c' : t.val + 1 ≠ d.rows.val := fun k => c' (by rw [UScalar.eq_equiv, e11, k])
            refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, fun k => absurd k c', ey⟩
            rw [show (t.val + 1) % 4000 = t.val % 4000 + 1 by omega]; exact by1 j hj
      · rintro it it' x e ⟨-, b2, b3⟩
        simp only [check.dots.scaled_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, redS_of fun j hj => b2 rfl j (by simpa using hj), b3⟩
    have lr := h.length
    rw [List.length_map, List.length_range] at lr
    exact spec_bind (alloc.vec.Vec.push_spec r x (by omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, h.push er hx⟩
  · intro it it' r e h
    simp only [check.dots.scaled_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem take_off_spec (x less : Slice U32) (hl : less.val.length = x.val.length) (hx : RedS x.val) (hy : RedS less.val) :
    check.dots.take_off x less ⦃ r => r.val.length = x.val.length ∧
      ∀ i < x.val.length, IsS r.val[i]! (resS x.val[i]! - resS less.val[i]!) ⦄ := by
  unfold check.dots.take_off check.dots.take_off_loop
  rw [show less.len = x.len by rw [UScalar.eq_equiv]; simpa using hl]
  refine Gaps.slice_loop _ (fun i v => IsS v (resS x.val[i]! - resS less.val[i]!)) x ?_ ?_
  · intro i it it' y hi e ly ey
    simp only [check.dots.take_off_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at_spec y i (by omega)) fun a ea => spec_bind (slice_at_spec less i (by omega)) fun b eb => ?_
    rw [ey] at ea
    refine spec_bind (fp.sub_spec a b ⟨ea ▸ redS_get hx _, rfl⟩ ⟨eb ▸ redS_get hy _, rfl⟩) fun v hv => ?_
    exact spec_bind (Slice.update_spec y i v (by show _ < y.val.length; omega)) fun _ e => (spec_ok _).2 ⟨v, ea ▸ eb ▸ hv, by rw [e]⟩
  · intro it it' x e
    simp [check.dots.take_off_loop.body, e]

theorem resS_getD (l : List U32) (i : ℕ) : (l.map resS).getD i 0 = resS l[i]! := by
  rw [show (0 : Fs) = resS default from by simp [resS], List.getD_map, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
/-- The words of a wire or of a public vector. -/
theorem point_short {β : Type} {s : store.Store} {w : Wire} {x} (h : HasShort s w x) {f : Slice U32 → Result β} {post : β → Prop}
    (hf : ∀ v : Slice U32, RedS v.val → v.val.map resS = x → f v ⦃ post ⦄) :
    (do let d ← store.Store.point s w; let v ← store.Data.residues d; f v) ⦃ post ⦄ := by
  obtain ⟨-, l, e, r, m⟩ := h
  obtain ⟨hw, e⟩ := List.getElem?_eq_some_iff.1 e
  refine spec_bind (point_spec s w hw) fun d ed => spec_bind (Batch.Proof.residues_spec d) fun v ev => ?_
  rw [ed, e] at ev
  exact hf v (ev ▸ r) (ev ▸ m)
theorem public_short {β : Type} {s : store.Store} {p : Public} {x} (h : ShowsShort s p x) {f : Slice U32 → Result β} {post : β → Prop}
    (hf : ∀ v : Slice U32, RedS v.val → v.val.map resS = x → f v ⦃ post ⦄) :
    (do let d ← store.Store.public s p; let v ← store.Data.residues d; f v) ⦃ post ⦄ := by
  obtain ⟨l, e, r, m⟩ := h
  obtain ⟨hw, e⟩ := List.getElem?_eq_some_iff.1 e
  refine spec_bind (public_spec s p hw) fun d ed => spec_bind (Batch.Proof.residues_spec d) fun v ev => ?_
  rw [ed, e] at ev
  exact hf v (ev ▸ r) (ev ▸ m)

theorem plain_shorts_spec {s L x u} (h : Linear (HasShort s) (ShowsShort s) L x u) (less : L.wire = none ∨ L.public = none) :
    check.dots.plain_shorts s L ⦃ r => r.val.length = L.count.val ∧ ∀ i < L.count.val, IsS r.val[i]! (linearAt L x u i) ⦄ := by
  unfold check.dots.plain_shorts linearAt
  refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
  have lz : z.val.length = L.count.val := by simp [hz]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U32 => r.val.length = L.count.val ∧
    ∀ i, IsS r.val[i]! (L.form.linear.elim 0 fun a => (x a.val).getD i 0)) ?_ fun y ⟨ly, hy⟩ => ?_
  · have := h.wires
    cases c : L.form.linear with
    | none => exact (spec_ok _).2 ⟨lz, fun i => ⟨by rw [hz, replicate_zero rfl]; omega, by rw [resS, hz, replicate_zero rfl]; rfl⟩⟩
    | some a =>
      obtain ⟨h1, h2⟩ := this a (by simp [c])
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine point_short h1 fun v rv ev => ?_
      have lv : v.val.length = L.count.val := by rw [← h2, ← ev, List.length_map]
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ v (by show z.val.length = _; simp; omega)) fun t et => (spec_ok _).2 ?_
      subst et
      exact ⟨lv, fun i => ⟨redS_get rv i, by rw [Option.elim_some, ← ev, resS_getD]; rfl⟩⟩
  have ry : RedS y.val := redS_of fun i _ => (hy i).1
  have off : ∀ v : Slice U32, RedS v.val → v.val.length = L.count.val →
      (do let t ← check.dots.take_off y.slice v; ok (⟨t⟩ : alloc.vec.Vec U32)) ⦃ r => r.val.length = L.count.val ∧ ∀ i < L.count.val,
        IsS r.val[i]! ((L.form.linear.elim 0 fun a => (x a.val).getD i 0) - (v.val.map resS).getD i 0) ⦄ := fun v rv lv => by
    refine spec_bind (take_off_spec y.slice v (lv.trans ly.symm) ry rv) fun t ⟨lt, ht⟩ => (spec_ok _).2 ⟨lt.trans ly, fun i hi => ?_⟩
    rw [resS_getD, ← (hy i).2]
    exact ht i (ly ▸ hi)
  have h1 := h.wires
  have h2 := h.shown
  cases c : L.public with
  | none =>
    cases c' : L.wire with
    | none => exact (spec_ok _).2 ⟨ly, fun i _ => by simpa using hy i⟩
    | some a =>
      obtain ⟨h1, h2⟩ := h1 a (by simp [c'])
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine point_short h1 fun v rv ev => spec_mono (off v rv (by rw [← h2, ← ev, List.length_map])) fun r hr => ?_
      simpa only [ev, Option.elim_some, Option.elim_none, sub_zero] using hr
  | some a =>
    obtain ⟨h1, h2⟩ := h2 a c
    have c' : L.wire = none := less.resolve_right (by simp [c])
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine public_short h1 fun v rv ev => spec_mono (off v rv (by rw [← h2, ← ev, List.length_map])) fun r hr => ?_
    simpa only [ev, c', Option.elim_some, Option.elim_none, sub_zero] using hr

/-- The laid side of the words v, read in the check ring. -/
theorem side_cast (W : Words64) (v : Slice U32) (w : View) (count : Usize) (d : Dot) (h : v.val.length < 2 ^ 62) (rv : RedS v.val)
    (hw : ViewOk w) (hc : count.val ≤ 2 ^ 20) (hi : Size d.inner) (ho : Size d.outer) : terms.dot.side v w count d ⦃ r =>
      r.val.val.length = count.val * (d.inner.val * d.outer.val) ∧ RedS r.val.val ∧ ∀ i < count.val, ∀ n < d.inner.val * d.outer.val,
        ((r.val.val[i * (d.inner.val * d.outer.val) + n]!).val : P26) =
          sideLane ((v.val.map resS).map inP) w d.outer.val i (n / d.outer.val) (n % d.outer.val) ⦄ := by
  refine spec_mono (side_is W v w count d h hw hc hi ho) fun r hr => ?_
  have lr : r.val.val.length = count.val * (d.inner.val * d.outer.val) := by rw [← nats_length, hr, laid_length]
  refine ⟨lr, fun a ha => laid_all (p := (· < 1021)) (by omega) (Rabin.nats_ltP rv) _ _ _ _ _ (by rw [← hr]; exact List.mem_map_of_mem ha), fun i hi n hn => ?_⟩
  have e : (v.val.map resS).map inP = (nats v.val).map Nat.cast := by
    simp only [nats, List.map_map]; exact List.map_congr_left fun a _ => Rabin.inP_nat _
  rw [e, sideLane_map _ Nat.cast_zero, ← laid_at _ _ hi hn, ← hr, ← nats_get, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

theorem shorts_spec : JoinsShorts := by
  intro W s L d x u w a b e hd hl hw lw la lb
  have := umax W
  have lw : (asRead d 26).rows.val * d.outer.val ≤ w.val.length := lw
  have ok := hd.sizes.1
  have f := asRead_of hd
  obtain ⟨o1, o2⟩ := ok.sizes.1
  obtain ⟨i1, i2⟩ := ok.sizes.2.2.2
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩, c26⟩ := f.sizes
  obtain ⟨eo, ei, erc⟩ := f.same
  have io : d.inner.val * d.outer.val ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul i2 o2
  have ro : (asRead d 26).rows.val * d.outer.val ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul r2 o2
  have cap := cap_eq
  unfold check.dots.shorts
  rw [hd.dot]
  dsimp only
  refine spec_bind (checked_read W d fp.DEGREE ok.sizes.2.2.1.2) ?_
  rintro ⟨_, own⟩ ⟨rfl, ho⟩
  rw [degree26] at ho
  simp only [degree26]
  have len : ∀ {v : Slice U32} {w y}, HasShort s w y → v.val.map resS = y → v.val.length < 2 ^ 62 := fun h e => by
    have := h.1; rw [← e, List.length_map] at this; omega
  refine point_short f.left.1 fun v rv ev => ?_
  refine spec_bind (side_cast W v _ _ _ (len f.left.1 ev) rv f.views.1 r2 (ei ▸ ok.sizes.2.2.2) (eo ▸ ok.sizes.1)) fun z ⟨lz, rz, hz⟩ => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (scaled_spec _ _ w a (eo ▸ o1) (by rw [deref_val]; exact lz) (by rw [deref_val]; exact rz) hw (by rw [eo]; exact lw)
    (by rw [eo, ei]; omega)) fun a' ha => ?_
  refine point_short f.right.1 fun v' rv' ev' => ?_
  refine spec_bind (side_cast W v' _ _ _ (len f.right.1 ev') rv' f.views.2 c2 (ei ▸ ok.sizes.2.2.2) (eo ▸ ok.sizes.1)) fun z' ⟨lz', rz', hz'⟩ => ?_
  refine spec_bind (columnsP_spec _ _ b c1 c26 (by rw [deref_val]; exact lz') (by rw [deref_val]; exact rz') (by rw [eo, ei]; omega))
    fun b' hb => spec_bind (plain_shorts_spec hl hd.less) fun p ⟨lp, hp⟩ => ?_
  have cl := ok.lanes
  rw [← hd.sizes.2.2] at cl
  step as ⟨i, _⟩
  refine spec_bind (side_cast W p.deref own _ { asRead d 26 with inner := (asRead d 26).rows } (by rw [deref_val]; omega)
    (by rw [deref_val]; exact redS_of fun i hi => (hp i (lp ▸ hi)).1) ho.1 c2 ⟨r1, r2⟩ (eo ▸ ok.sizes.1)) fun y ⟨ly, ry, hy⟩ => ?_
  dsimp only at ly hy
  rw [eo] at ly hy
  refine spec_bind (columnsP_spec _ _ _ c1 c26 (by rw [deref_val]; exact ly) (by rw [deref_val]; exact ry) (by simp; omega)) fun rows hr => ?_
  have lr := hr.length
  obtain ⟨t, t1, t2, t3⟩ := hr
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, List.length_map, List.length_range] at lr t1
  have lr : rows.val.length = (asRead d 26).rows.val * d.outer.val := by simpa using lr
  have t1 : rows.val = t := by simpa using t1
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ w (by simp; omega)) fun k ⟨hk, lk⟩ => ?_
  have hk : k.val = w.val.take rows.val.length := by simpa [List.slice] using hk
  refine spec_bind (fp.P.dot_spec k _ (fun a ha => hw a (List.mem_of_mem_take (hk ▸ ha))) (by rw [deref_val, t1]; exact t2)
    (by rw [deref_val, hk, List.length_take]; omega)) fun o hout => ?_
  refine spec_bind (Bits.wipe_vec _ (fun _ => (spec_ok _).2 trivial) p) fun _ _ => ?_
  refine spec_bind (Bits.wipe_vec _ (fun _ => spec_mono fp.P.default_spec fun _ _ => trivial) rows) fun _ _ => (spec_ok _).2 ⟨?_, ?_, ?_⟩
  · rw [deref_val, hk, lr, t1, t3, elsP, List.map_take, over_dot] at hout
    convert hout using 1
    refine sum_congr rfl fun r hr => sum_congr rfl fun o ho' => congrArg _ (sum_congr rfl fun c hc => congrArg _ ?_)
    have hr := mem_range.1 hr
    have ho' := mem_range.1 ho'
    have hc := mem_range.1 hc
    rw [deref_val, hy c hc _ (block_lt hr ho'), (split_div ho').1, (split_div ho').2,
      ho.lane o1 (by simp [lp, hd.sizes.2.2]) hr hc, deref_val, ← map_zero (AdjoinRoot.of _), show ⇑(AdjoinRoot.of _) = inP from rfl,
      List.getD_map, resS_getD, (hp _ (ho.lt hd.sizes.2.2 hr hc ho')).2]
  · obtain ⟨t, h1, h2, h3⟩ := ha
    refine ⟨t, h1, h2, h3.trans (List.map_congr_left fun n hn => sum_congr rfl fun r hr => ?_)⟩
    rw [deref_val, hz r (mem_range.1 hr) n (List.mem_range.1 hn), ev]
  · obtain ⟨t, h1, h2, h3⟩ := hb
    refine ⟨t, h1, h2, h3.trans (List.map_congr_left fun n hn => sum_congr rfl fun r hr => ?_)⟩
    rw [deref_val, hz' r (mem_range.1 hr) n (List.mem_range.1 hn), ev']

end Refine.SeedEngine.Batch.Check.Proof.Dots
