import Refine.MoulinCore.Proof.Encode.Loop
import Refine.MoulinCore.Proof.Secret
import Refine.MoulinHelped.Core.Proof.Shamir.Mix
import Refine.MoulinHelped.Core.Proof.Shamir.SpecWeigh
/-! # The inner loops of mix -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Finset
open Refine.Moulin.Turns (span_loop)
open Rust (nextOf)
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ}

omit X in
theorem pts_gather_inner_spec (P : F → Prop) (rows : Slice F) (length first last count i : Usize) (cols : Slice F)
    (hP : ∀ x ∈ rows.val, P x) (hPc : ∀ x ∈ cols.val, P x) (hi : i.val < count.val) (hcount : length.val * count.val ≤ rows.val.length)
    (hfl : first.val ≤ last.val) (hll : last.val ≤ length.val) (hb : last.val - first.val ≤ 64)
    (hcl : cols.val.length = 64 * count.val) :
    shamir.gather_loop0_loop0 ⟨first, last⟩ rows length first cols count i ⦃ c => c.val.length = cols.val.length ∧
      (∀ x ∈ c.val, P x) ∧
      (∀ g, first.val ≤ g → g < last.val → c.val[count.val * (g - first.val) + i.val]? = rows.val[length.val * i.val + g]?) ∧
      ∀ p, (∀ g, first.val ≤ g → g < last.val → p ≠ count.val * (g - first.val) + i.val) → c.val[p]? = cols.val[p]? ⦄ := by
  unfold shamir.gather_loop0_loop0
  refine span_loop _ (fun k (c : Slice F) => first.val ≤ k ∧ c.val.length = cols.val.length ∧ (∀ x ∈ c.val, P x) ∧
      (∀ g, first.val ≤ g → g < k → c.val[count.val * (g - first.val) + i.val]? = rows.val[length.val * i.val + g]?) ∧
      ∀ p, (∀ g, first.val ≤ g → g < k → p ≠ count.val * (g - first.val) + i.val) → c.val[p]? = cols.val[p]?)
    _ _ _ _ hfl ⟨le_refl _, rfl, hPc, fun g h1 h2 => by omega, fun p _ => rfl⟩ ?_ ?_
  · intro g it it' c hg e ⟨hf, hl, hPcur, hw, ho⟩
    simp only [shamir.gather_loop0_loop0.body, e, bind_tc_ok]
    have hr := rows.property
    have hcp := cols.property
    have hgl : g.val < length.val := by omega
    have h1 : length.val * i.val + length.val ≤ rows.val.length := by
      have := Nat.mul_le_mul_left length.val (Nat.succ_le_of_lt hi); rw [Nat.mul_succ] at this; omega
    have h2 : count.val * (g.val - first.val) + count.val ≤ cols.val.length := by
      have : g.val - first.val + 1 ≤ 64 := by omega
      have := Nat.mul_le_mul_left count.val this; rw [Nat.mul_succ] at this; omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨t, et⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s, es⟩
    have ep : i5.val = count.val * (g.val - first.val) + i.val := by rw [e5, e4, e3]
    have eq : i2.val = length.val * i.val + g.val := by rw [e2, e1]
    refine ⟨s, rfl, by omega, by rw [es]; simp [hl], fun x hx => ?_, fun g' h1 h2 => ?_, fun p hp => ?_⟩
    · rw [es, Slice.set_val_eq] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact hPcur x hx
      · rw [hx, et]; exact hP _ (List.getElem_mem _)
    · rw [es, Slice.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
      · have hne : i5.val ≠ count.val * (g' - first.val) + i.val := by
          rw [ep]; intro h
          have : count.val * (g.val - first.val) = count.val * (g' - first.val) := by omega
          have := Nat.eq_of_mul_eq_mul_left (by omega) this; omega
        rw [List.getElem?_set_ne hne]; exact hw g' h1 h2
      · subst h2
        rw [← ep, List.getElem?_set_self (by rw [hl]; omega), ← eq, et, List.getElem?_eq_getElem (by omega)]
    · rw [es, Slice.set_val_eq, List.getElem?_set_ne (by rw [ep]; exact Ne.symm (hp g.val hf (by omega)))]
      exact ho p fun g' h1 h2 => hp g' h1 (by omega)
  · intro it it' c e h
    simp only [shamir.gather_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

omit X in
theorem pts_gather_outer_spec (P : F → Prop) (rows : Slice F) (length first last count : Usize) (cols : Slice F)
    (hP : ∀ x ∈ rows.val, P x) (hPc : ∀ x ∈ cols.val, P x)
    (hcount : length.val * count.val ≤ rows.val.length)
    (hfl : first.val ≤ last.val) (hll : last.val ≤ length.val) (hb : last.val - first.val ≤ 64)
    (hcl : cols.val.length = 64 * count.val) :
    shamir.gather_loop0 ⟨0#usize, count⟩ rows length first last cols count ⦃ c => c.val.length = cols.val.length ∧
      (∀ x ∈ c.val, P x) ∧
      ∀ g, first.val ≤ g → g < last.val → ∀ i < count.val,
        c.val[count.val * (g - first.val) + i]? = rows.val[length.val * i + g]? ⦄ := by
  unfold shamir.gather_loop0
  refine span_loop _ (fun k (c : Slice F) => c.val.length = cols.val.length ∧ (∀ x ∈ c.val, P x) ∧
      ∀ g, first.val ≤ g → g < last.val →
      ∀ i < k, c.val[count.val * (g - first.val) + i]? = rows.val[length.val * i + g]?)
    _ _ _ _ (by simp) ⟨rfl, hPc, fun g _ _ i hi => by simp at hi⟩ ?_ ?_
  · intro i it it' c hi e ⟨hl, hPcur, hw⟩
    simp only [shamir.gather_loop0.body, e, bind_tc_ok]
    refine spec_bind (pts_gather_inner_spec P rows length first last count i c hP hPcur hi hcount hfl hll hb (hl.trans hcl)) ?_
    rintro c' ⟨hl', hPn, hn, ho⟩
    refine (spec_ok _).2 ⟨c', rfl, hl'.trans hl, hPn, fun g h1 h2 i' hi' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | hi'
    · rw [ho _ fun g'' _ _ h => ?_]
      · exact hw g h1 h2 i' hi'
      · have a1 : i' < count.val := by omega
        have : i' = i.val := by
          have := congrArg (· % count.val) h
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt hi] at this
          exact this
        omega
    · subst hi'; exact hn g h1 h2
  · intro it it' c e h
    simp only [shamir.gather_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

omit X in
theorem pts_gather_spec (P : F → Prop) (rows : Slice F) (length first last : Usize) (cols : Slice F)
    (hP : ∀ x ∈ rows.val, P x) (hPc : ∀ x ∈ cols.val, P x) (hl : 0 < length.val)
    (hfl : first.val ≤ last.val) (hll : last.val ≤ length.val) (hb : last.val - first.val ≤ 64)
    (hcl : cols.val.length = 64 * (rows.val.length / length.val)) :
    shamir.gather I rows length first last cols ⦃ c => c.val.length = cols.val.length ∧ (∀ x ∈ c.val, P x) ∧
      ∀ g, first.val ≤ g → g < last.val → ∀ i < rows.val.length / length.val,
        c.val[rows.val.length / length.val * (g - first.val) + i]? = rows.val[length.val * i + g]? ⦄ := by
  unfold shamir.gather
  step as ⟨count, ec⟩
  have ec' : count.val = rows.val.length / length.val := by rw [ec]; simp
  refine spec_mono (pts_gather_outer_spec P rows length first last count cols hP hPc (by rw [ec']; exact Nat.mul_div_le _ _) hfl hll hb
    (by rw [hcl, ec'])) ?_
  rintro c ⟨h1, h3, h2⟩
  exact ⟨h1, h3, fun g a b i hi => by rw [← ec']; exact h2 g a b i (by rw [ec']; exact hi)⟩

def pts_mixAt [Fact m.Prime] (wv : List (List (ZMod m))) (col : List (ZMod m)) (across down g : ℕ) (o : List (ZMod m)) (r : ℕ) :
    List (ZMod m) :=
  o.set (across * g + down * r) (weighL (wv.getD r []) col)

omit X in
theorem pts_vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

omit X in
theorem pts_goods_set (L : Laws I m) {l : List F} (hl : Goods L l) {x : F} (hx : L.good x) (i : ℕ) : Goods L (l.set i x) :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (hl y) (fun e => e ▸ hx)

omit X in
theorem pts_mix_inner_spec [Fact m.Prime] (L : Laws I m) (weights : Slice (alloc.vec.Vec F)) (across down g : Usize)
    (column out : Slice F) (hw : ∀ w ∈ weights.val, Goods L w.val) (hc : Goods L column.val) (ho : Goods L out.val)
    (hcl : column.val.length < 2 ^ 32)
    (hat : ∀ r < weights.val.length, across.val * g.val + down.val * r ≤ Usize.max) :
    shamir.mix_loop0_loop0_loop0 I ⟨0#usize, weights.len⟩ weights out across down g column ⦃ o =>
      o.val.length = out.val.length ∧ Goods L o.val ∧ o.val.map L.val = (List.range weights.val.length).foldl
        (pts_mixAt (weights.val.map fun w => w.val.map L.val) (column.val.map L.val) across.val down.val g.val)
        (out.val.map L.val) ⦄ := by
  unfold shamir.mix_loop0_loop0_loop0
  refine span_loop _ (fun k (o : Slice F) => o.val.length = out.val.length ∧ Goods L o.val ∧ o.val.map L.val =
      (List.range k).foldl (pts_mixAt (weights.val.map fun w => w.val.map L.val) (column.val.map L.val) across.val down.val
        g.val) (out.val.map L.val)) _ _ _ _ (by simp) ⟨rfl, ho, by simp⟩ ?_ ?_
  · intro r it it' o hr e ⟨hl, hg, hv⟩
    have hr' : r.val < weights.val.length := by simpa using hr
    have h1 := hat r.val hr'
    simp only [shamir.mix_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hv]
    have ep : a3.val = across.val * g.val + down.val * r.val := by rw [e3, e1, e2]
    split
    · rename_i hlt
      have hlt' : a3.val < o.val.length := by simpa using hlt
      step as ⟨v, ev⟩
      have hwv : Goods L (alloc.vec.Vec.deref v).val := by rw [pts_vec_deref_val, ev]; exact hw _ (List.getElem_mem _)
      step with points_weigh_spec L (alloc.vec.Vec.deref v) column hwv hc (by omega) as ⟨t, ht1, ht2⟩
      step as ⟨s, es⟩
      refine ⟨s, rfl, by rw [es]; simp [hl], by rw [es, Slice.set_val_eq]; exact pts_goods_set L hg ht1 _, ?_⟩
      rw [es, Slice.set_val_eq, List.map_set, pts_mixAt, ← ep, ht2, pts_vec_deref_val, ev]
      congr 2
      simp [hr']
    · rename_i hge
      have hge' : o.val.length ≤ a3.val := by simpa using hge
      refine (spec_ok _).2 ⟨o, rfl, hl, hg, ?_⟩
      rw [pts_mixAt, ← ep, List.set_eq_of_length_le (by simpa using hge')]
  · intro it it' o e h
    simp only [shamir.mix_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

def pts_mixCol [Fact m.Prime] (rv : List (ZMod m)) (length : ℕ) (wv : List (List (ZMod m))) (across down : ℕ)
    (o : List (ZMod m)) (g : ℕ) : List (ZMod m) :=
  (List.range wv.length).foldl (pts_mixAt wv (colL rv length g) across down g) o

omit X in
theorem pts_mix_middle_spec [Fact m.Prime] (L : Laws I m) (rows : Slice F) (length first last count across down : Usize)
    (weights : Slice (alloc.vec.Vec F)) (out : Slice F) (columns : alloc.vec.Vec F)
    (hcount : count.val = rows.val.length / length.val) (hc : count.val < 2 ^ 32)
    (hfl : first.val ≤ last.val) (hll : last.val ≤ length.val) (hb : last.val - first.val ≤ 64)
    (hcl : columns.val.length = 64 * count.val) (hgcol : Goods L columns.val)
    (laid : ∀ g, first.val ≤ g → g < last.val → ∀ i < count.val,
      columns.val[count.val * (g - first.val) + i]? = rows.val[length.val * i + g]?)
    (hw : ∀ w ∈ weights.val, Goods L w.val) (ho : Goods L out.val)
    (hat : ∀ g < length.val, ∀ r < weights.val.length, across.val * g + down.val * r ≤ Usize.max) :
    shamir.mix_loop0_loop0 I ⟨first, last⟩ weights out across down count columns first ⦃ o =>
      o.val.length = out.val.length ∧ Goods L o.val ∧ o.val.map L.val =
        (List.range' first.val (last.val - first.val)).foldl
          (pts_mixCol (rows.val.map L.val) length.val (weights.val.map fun w => w.val.map L.val) across.val down.val)
          (out.val.map L.val) ⦄ := by
  unfold shamir.mix_loop0_loop0
  refine span_loop _ (fun k (o : Slice F) => first.val ≤ k ∧ o.val.length = out.val.length ∧ Goods L o.val ∧
      o.val.map L.val = (List.range' first.val (k - first.val)).foldl
        (pts_mixCol (rows.val.map L.val) length.val (weights.val.map fun w => w.val.map L.val) across.val down.val)
        (out.val.map L.val)) _ _ _ _ hfl ⟨le_refl _, rfl, ho, by simp⟩ ?_ ?_
  · intro g it it' o hg e ⟨hf, hlo, hgo, hv⟩
    simp only [shamir.mix_loop0_loop0.body, e, bind_tc_ok, Moulin.secret_deref]
    have hcp := columns.property
    have hbd : count.val * (g.val - first.val) + count.val ≤ columns.val.length := by
      have : g.val - first.val + 1 ≤ 64 := by omega
      have := Nat.mul_le_mul_left count.val this; rw [Nat.mul_succ] at this; omega
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    have hm : count.val * i3.val ≤ Usize.max := by rw [ei3, ei2, Nat.mul_succ]; omega
    step as ⟨i4, ei4⟩
    have ea : i1.val = count.val * (g.val - first.val) := by rw [ei1, ei]
    have eb : i4.val = count.val * (g.val - first.val) + count.val := by rw [ei4, ei3, ei2, Nat.mul_succ]
    simp only [alloc.vec.Vec.index]
    have hsl : columns.slice.val = columns.val := rfl
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by scalar_tac)
      (by dsimp only; simp only [Slice.length, hsl]; omega)) fun column ⟨j1, j2⟩ => ?_
    dsimp only at j1 j2
    rw [hsl] at j1
    have hcl2 : column.val.length = count.val := by simp only [Slice.length] at j2; omega
    have hcol : column.val.map L.val = colL (rows.val.map L.val) length.val g.val := by
      apply List.ext_getElem
      · rw [List.length_map, colL_length, List.length_map, ← hcount, hcl2]
      · intro n h1 h2
        have hn : n < count.val := by rw [List.length_map, hcl2] at h1; exact h1
        have e1 : column.val[n] = columns.val[count.val * (g.val - first.val) + n] := by
          simp only [j1, List.slice, ea, eb]; simp [List.getElem_take, List.getElem_drop]
        have e2 := laid g.val hf hg n hn
        have hrl : length.val * n + g.val < rows.val.length := by
          have := Nat.mul_le_mul_left length.val (Nat.succ_le_of_lt hn)
          have := Nat.div_mul_le_self rows.val.length length.val
          rw [Nat.mul_succ] at *; rw [hcount] at *; nlinarith
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hrl] at e2
        simp only [List.getElem_map, colL, List.getElem_range, List.length_map]
        rw [e1, Option.some.inj e2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrl]
        rfl
    have hgc : Goods L column.val := fun x hx => hgcol x (by
      rw [j1] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))
    refine spec_bind (pts_mix_inner_spec L weights across down g column o hw hgc hgo (by omega)
      (fun r hr => hat g.val (by omega) r hr)) fun o' ⟨h1, h2, h3⟩ => ?_
    refine (spec_ok _).2 ⟨o', rfl, by omega, h1.trans hlo, h2, ?_⟩
    rw [h3, hcol, hv, show g.val + 1 - first.val = (g.val - first.val) + 1 by omega, List.range'_concat,
      List.foldl_append, List.foldl_cons, List.foldl_nil, show first.val + 1 * (g.val - first.val) = g.val by omega, pts_mixCol, List.length_map]
  · intro it it' o e h
    simp only [shamir.mix_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

end Refine.Helped
