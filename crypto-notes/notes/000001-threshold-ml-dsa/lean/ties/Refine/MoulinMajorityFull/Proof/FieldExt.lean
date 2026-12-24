import Refine.MoulinMajorityFull.Proof.Game.Run.CodeField
import Refine.MoulinMajorityFull.Proof.Laws
import Rust.MoulinMajorityFull.Funs.Field
import Rust.Std.DefaultsSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Ext
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

abbrev next := core.iter.range.IteratorRange.next core.iter.range.StepUsize
theorem range_loop {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (J : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : J it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → next it = ok (some i, it') →
      J i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ J (i.val + 1) s' ⦄)
    (hd : ∀ it s, next it = ok (none, it) → J n s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ J x.1.start.val x.2)
    _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by simp only [e2, h1], by simp only [e1]; omega, by simpa only [e1] using h⟩, by simp only [e1]; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e ((le_antisymm h2 (not_lt.1 hi)) ▸ h3)) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

variable {F : Type} {I : field.Scalar F} {m : ℕ} {D C : Usize} {d : ℕ}

def cel {α : Type} (hD : D.val = d) (x : Array α D) (i : Fin d) : α := x.val.get ⟨i.val, by rw [x.property, hD]; exact i.isLt⟩

theorem cel_set {α : Type} (hD : D.val = d) (x : Array α D) (c : Usize) (f : α) (i : Fin d) :
    cel hD (x.set c f) i = if i.val = c.val then f else cel hD x i := by
  unfold cel
  by_cases h : i.val = c.val <;> simp [h, eq_comm]
theorem cel_repeat {α : Type} (hD : D.val = d) (t : α) (i : Fin d) : cel hD (Array.repeat D t) i = t := by
  simp [cel, Array.repeat_val]
theorem cel_index {α : Type} (hD : D.val = d) (x : Array α D) (c : Usize) (hc : c.val < d) :
    Array.index_usize x c = ok (cel hD x ⟨c.val, hc⟩) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Array.index_usize_spec x c (by simp [x.property, hD, hc]))
  rw [e, h]; rfl
theorem cel_update {α : Type} (hD : D.val = d) (x : Array α D) (c : Usize) (hc : c.val < d) (f : α) :
    Array.update x c f = ok (x.set c f) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Array.update_spec x c f (by simp [x.property, hD, hc]))
  rw [e, h]
theorem cel_ext {α : Type} (hD : D.val = d) {a b : Array α D} (h : ∀ i, cel hD a i = cel hD b i) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_get (by simp [a.property, b.property])
  intro n h1 h2
  exact h ⟨n, by rw [← hD, ← a.property]; exact h1⟩
theorem cel_mem {α : Type} (hD : D.val = d) {P : α → Prop} {x : Array α D} (h : ∀ i, P (cel hD x i)) : ∀ y ∈ x.val, P y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact h ⟨k, by rw [← hD, ← x.property]; exact hk⟩
theorem slice_val {α : Type} (a : Array α D) : (Array.to_slice a).val = a.val := by
  first | exact Array.to_slice_val a | simp [Array.to_slice]

def Cells (L : Laws I m) (hD : D.val = d) (x : Array F D) (v : Fin d → ZMod m) : Prop :=
  ∀ i, L.good (cel hD x i) ∧ L.val (cel hD x i) = v i

theorem cells_step (L : Laws I m) (hD : D.val = d) {x : Array F D} {u w : Fin d → ZMod m} {c : Usize} (hc : c.val < d) {f : F}
    (h : Cells L hD x fun i => if i.val < c.val then w i else u i) (hf : L.good f) (hv : L.val f = w ⟨c.val, hc⟩) :
    Cells L hD (x.set c f) fun i => if i.val < c.val + 1 then w i else u i := by
  intro i
  rw [cel_set]
  by_cases e : i.val = c.val
  · obtain rfl : i = ⟨c.val, hc⟩ := Fin.ext e
    simp [hf, hv]
  · rw [if_neg e]
    refine ⟨(h i).1, (h i).2.trans ?_⟩
    by_cases l : i.val < c.val
    · simp only [l, Nat.lt_succ_of_lt l, if_true]
    · simp only [l, show ¬ i.val < c.val + 1 by omega, if_false]
theorem cells_start (L : Laws I m) (hD : D.val = d) {x : Array F D} {u : Fin d → ZMod m} (w : Fin d → ZMod m) (h : Cells L hD x u) :
    Cells L hD x fun i => if i.val < (0#usize).val then w i else u i := fun i => by simpa using h i
theorem cells_end (L : Laws I m) (hD : D.val = d) {x : Array F D} {u w : Fin d → ZMod m}
    (h : Cells L hD x fun i => if i.val < d then w i else u i) : Cells L hD x w := fun i => by simpa [i.isLt] using h i
theorem cells_at (L : Laws I m) (hD : D.val = d) {x : Array F D} {u w : Fin d → ZMod m} {c : ℕ} (hc : c < d)
    (h : Cells L hD x fun i => if i.val < c then w i else u i) :
    L.good (cel hD x ⟨c, hc⟩) ∧ L.val (cel hD x ⟨c, hc⟩) = u ⟨c, hc⟩ := by simpa using h ⟨c, hc⟩

theorem add_spec (L : Laws I m) (hD : D.val = d) (a b : field.Ext F D C) {u v} (ha : Cells L hD a u) (hb : Cells L hD b v) :
    field.Ext.Insts.CoreOpsArithAddExtExt.add I a b ⦃ r => Cells L hD r (u + v) ⦄ := by
  unfold field.Ext.Insts.CoreOpsArithAddExtExt.add field.Ext.Insts.CoreOpsArithAddExtExt.add_loop
  refine spec_bind (Pₘ := fun r => Cells L hD r (u + v)) ?_ fun r hr => by simpa only [spec_ok] using hr
  refine range_loop _ d (fun j (s : field.Ext F D C × Array F D) => s.1 = b ∧ Cells L hD s.2 fun i => if i.val < j then (u + v) i else u i)
    _ _ _ hD (by simp) ⟨rfl, cells_start L hD _ ha⟩ ?_ ?_
  · rintro c it it' ⟨o, x⟩ hc e ⟨rfl, hI⟩
    simp only [field.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [cel_index hD x c hc, cel_index hD o c hc, bind_tc_ok]
    obtain ⟨g, w⟩ := cells_at L hD hc hI
    refine spec_bind (L.add _ _ g (hb ⟨c.val, hc⟩).1) fun t ⟨t1, t2⟩ => ?_
    simp only [cel_update hD x c hc, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, cells_step L hD hc hI t1 (by rw [t2, w, (hb _).2]; rfl)⟩
  · rintro it ⟨o, x⟩ e ⟨rfl, hI⟩
    simp only [field.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cells_end L hD hI⟩

theorem sub_spec (L : Laws I m) (hD : D.val = d) (a b : field.Ext F D C) {u v} (ha : Cells L hD a u) (hb : Cells L hD b v) :
    field.Ext.Insts.CoreOpsArithSubExtExt.sub I a b ⦃ r => Cells L hD r (u - v) ⦄ := by
  unfold field.Ext.Insts.CoreOpsArithSubExtExt.sub field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop
  refine spec_bind (Pₘ := fun r => Cells L hD r (u - v)) ?_ fun r hr => by simpa only [spec_ok] using hr
  refine range_loop _ d (fun j (s : field.Ext F D C × Array F D) => s.1 = b ∧ Cells L hD s.2 fun i => if i.val < j then (u - v) i else u i)
    _ _ _ hD (by simp) ⟨rfl, cells_start L hD _ ha⟩ ?_ ?_
  · rintro c it it' ⟨o, x⟩ hc e ⟨rfl, hI⟩
    simp only [field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [cel_index hD x c hc, cel_index hD o c hc, bind_tc_ok]
    obtain ⟨g, w⟩ := cells_at L hD hc hI
    refine spec_bind (L.sub _ _ g (hb ⟨c.val, hc⟩).1) fun t ⟨t1, t2⟩ => ?_
    simp only [cel_update hD x c hc, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, cells_step L hD hc hI t1 (by rw [t2, w, (hb _).2]; rfl)⟩
  · rintro it ⟨o, x⟩ e ⟨rfl, hI⟩
    simp only [field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cells_end L hD hI⟩

theorem scale_spec (L : Laws I m) (hD : D.val = d) (a : field.Ext F D C) (x : F) {u} (ha : Cells L hD a u) (hx : L.good x) :
    field.Ext.scale I a x ⦃ r => Cells L hD r (L.val x • u) ⦄ := by
  unfold field.Ext.scale field.Ext.scale_loop
  refine spec_bind (Pₘ := fun r => Cells L hD r (L.val x • u)) ?_ fun r hr => by simpa only [spec_ok] using hr
  refine range_loop _ d (fun j (s : Array F D) => Cells L hD s fun i => if i.val < j then (L.val x • u) i else u i)
    _ _ _ hD (by simp) (cells_start L hD _ ha) ?_ ?_
  · rintro c it it' y hc e hI
    simp only [field.Ext.scale_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [cel_index hD y c hc, bind_tc_ok]
    obtain ⟨g, w⟩ := cells_at L hD hc hI
    refine spec_bind (L.mul _ _ g hx) fun t ⟨t1, t2⟩ => ?_
    simp only [cel_update hD y c hc, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cells_step L hD hc hI t1 (by rw [t2, w, mul_comm]; rfl)⟩
  · rintro it y e hI
    simp only [field.Ext.scale_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cells_end L hD hI⟩

theorem cells_repeat (L : Laws I m) (hD : D.val = d) {t : F} (h : L.good t) (h0 : L.val t = 0) : Cells L hD (Array.repeat D t) 0 :=
  fun i => by rw [cel_repeat]; exact ⟨h, h0⟩
theorem zero_spec (L : Laws I m) (hD : D.val = d) : field.Ext.zero D C I ⦃ r => Cells L hD r 0 ⦄ := by
  unfold field.Ext.zero
  refine spec_bind L.zero fun t ⟨t1, t2⟩ => ?_
  simp only [spec_ok]
  exact cells_repeat L hD t1 t2
theorem of_spec [NeZero d] (L : Laws I m) (hD : D.val = d) (x : F) (hx : L.good x) :
    field.Ext.of D C I x ⦃ r => Cells L hD r fun k => if k = 0 then L.val x else 0 ⦄ := by
  unfold field.Ext.of
  refine spec_bind L.zero fun t ⟨t1, t2⟩ => ?_
  simp only [cel_update hD (Array.repeat D t) 0#usize (by simpa using Nat.pos_of_ne_zero (NeZero.ne d)), bind_tc_ok, spec_ok]
  intro i
  rw [cel_set, cel_repeat]
  by_cases e : i = 0
  · simp [e, hx]
  · have : ¬ i.val = 0 := fun h => e (Fin.ext (by simpa using h))
    simp [e, this, t1, t2]
theorem at_spec (L : Laws I m) (hD : D.val = d) (values : Slice F) (i : Usize) (h : d * i.val + d ≤ values.val.length) :
    field.Ext.at D C I values i ⦃ r => ∀ c : Fin d, cel hD r c = values.val[d * i.val + c.val]'(by have := c.isLt; omega) ⦄ := by
  unfold field.Ext.at
  have hl := values.property
  refine spec_bind L.zero fun t ⟨t1, t2⟩ => ?_
  step*
  · simp only [Slice.length] at *; rw [s_post, (Array.repeat D t).property]; omega
  have l1 : s1.val.length = D.val := by have := s1_post1; simp only [Slice.length] at this; omega
  intro c
  have hc := c.isLt
  subst s2_post to_slice_mut_back_post
  have e : ((Array.repeat D t).from_slice s2).val = s2.val := by simp [Array.from_slice, l1]
  simp only [cel, List.get_eq_getElem, e, s1_post, List.slice, List.getElem_take, List.getElem_drop, i1_post, hD]

def rowOf [NeZero d] (a : ZMod m) (u : Fin d → ZMod m) (c s : Fin d) : ZMod m := (if s ≤ c then 1 else a) * u (c - s)
theorem fin_sub [NeZero d] (c s : Fin d) : (c - s).val = if s.val ≤ c.val then c.val - s.val else d + c.val - s.val := by
  split_ifs with e
  · exact Fin.coe_sub_iff_le.2 e
  · exact Fin.coe_sub_iff_lt.2 (not_le.1 e)
theorem row_spec [NeZero d] (L : Laws I m) (hD : D.val = d) (hd : d ≤ 2 ^ 20) (hC : C.val < 2 ^ 20) (a : field.Ext F D C) {u}
    (ha : Cells L hD a u) (c : Usize) (hc : c.val < d) :
    field.Ext.row I a c ⦃ r => Cells L hD r (rowOf (C.val : ZMod m) u ⟨c.val, hc⟩) ⦄ := by
  unfold field.Ext.row field.Ext.row_loop
  refine spec_bind L.zero fun t ⟨t1, t2⟩ => ?_
  step as ⟨i, hi⟩
  refine spec_bind (L.small i) fun tw ⟨w1, w2⟩ => ?_
  have w3 : L.val tw = (C.val : ZMod m) := by
    have : (i.val : ℤ) = C.val := by rw [hi]; simp; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [w2, this]; simp
  refine range_loop _ d (fun j (s : field.Ext F D C × Array F D) => s.1 = a ∧
    Cells L hD s.2 fun i => if i.val < j then rowOf (C.val : ZMod m) u ⟨c.val, hc⟩ i else (0 : Fin d → ZMod m) i)
    _ _ _ hD (by simp) ⟨rfl, cells_start L hD _ (cells_repeat L hD t1 t2)⟩ ?_ ?_
  · rintro s it it' ⟨o, x⟩ hs e ⟨rfl, hI⟩
    simp only [field.Ext.row_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun f => L.good f ∧ L.val f = rowOf (C.val : ZMod m) u ⟨c.val, hc⟩ ⟨s.val, hs⟩) ?_ fun f ⟨f1, f2⟩ => ?_
    · split
      · rename_i hle
        have hle' : s.val ≤ c.val := hle
        step as ⟨k, hk⟩
        have hk' : k.val < d := by omega
        rw [cel_index hD o k hk', spec_ok]
        refine ⟨(ha _).1, (ha _).2.trans ?_⟩
        unfold rowOf
        rw [if_pos (by simpa only [Fin.le_def] using hle'), one_mul]
        exact congrArg u (Fin.ext (by rw [fin_sub]; simp only [hle', if_true]; omega))
      · rename_i hle
        have hle' : ¬ s.val ≤ c.val := hle
        step as ⟨k, hk⟩
        step as ⟨k1, hk1⟩
        have hk' : k1.val < d := by omega
        simp only [cel_index hD o k1 hk', bind_tc_ok]
        refine spec_mono (L.mul _ _ w1 (ha ⟨k1.val, hk'⟩).1) fun r ⟨r1, r2⟩ => ⟨r1, ?_⟩
        unfold rowOf
        rw [r2, w3, (ha _).2, if_neg (by simpa only [Fin.le_def] using hle')]
        exact congrArg (_ * u ·) (Fin.ext (by rw [fin_sub]; simp only [hle', if_false]; omega))
    · simp only [cel_update hD x s hs, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, cells_step L hD hs hI f1 f2⟩
  · rintro it ⟨o, x⟩ e ⟨rfl, hI⟩
    simp only [field.Ext.row_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cells_end L hD hI⟩
theorem matrix_spec [NeZero d] (L : Laws I m) (hD : D.val = d) (hd : d ≤ 2 ^ 20) (hC : C.val < 2 ^ 20) (a : field.Ext F D C) {u}
    (ha : Cells L hD a u) :
    field.Ext.matrix I a ⦃ r => ∀ c, Cells L hD (cel hD r c) (rowOf (C.val : ZMod m) u c) ⦄ := by
  unfold field.Ext.matrix field.Ext.matrix_loop
  refine spec_bind L.zero fun t ⟨t1, t2⟩ => ?_
  refine range_loop _ d (fun j (s : Array (Array F D) D) => ∀ c : Fin d, c.val < j → Cells L hD (cel hD s c) (rowOf (C.val : ZMod m) u c))
    _ _ _ hD (by simp) (fun c h => absurd h (by simp)) ?_ ?_
  · rintro c it it' x hc e hI
    simp only [field.Ext.matrix_loop.body, e, bind_tc_ok]
    refine spec_bind (row_spec L hD hd hC a ha c hc) fun r hr => ?_
    simp only [cel_update hD x c hc, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [cel_set]
    split_ifs with e
    · obtain rfl : k = ⟨c.val, hc⟩ := Fin.ext e
      exact hr
    · exact hI k (by omega)
  · rintro it x e hI
    simp only [field.Ext.matrix_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun c => hI c c.isLt⟩
theorem dot_cells (L : Laws I m) (hD : D.val = d) {x y : Array F D} {u v} (hx : Cells L hD x u) (hy : Cells L hD y v) :
    dotOf L.val x.val y.val = ∑ s, u s * v s := by
  have lx : x.val.length = d := x.property.trans hD
  have ly : y.val.length = d := y.property.trans hD
  unfold dotOf
  rw [lx, ly, min_self, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs := s.isLt
  rw [← (hx s).2, ← (hy s).2]
  simp [cel, List.getElem?_eq_getElem (show s.val < x.val.length by omega), List.getElem?_eq_getElem (show s.val < y.val.length by omega)]
theorem under_spec (L : Laws I m) (hD : D.val = d) (hd : d ≤ 2 ^ 20) (b : field.Ext F D C) (M : Array (Array F D) D) {v} {w : Fin d → Fin d → ZMod m}
    (hb : Cells L hD b v) (hM : ∀ c, Cells L hD (cel hD M c) (w c)) :
    field.Ext.under I b M ⦃ r => Cells L hD r fun c => ∑ s, w c s * v s ⦄ := by
  unfold field.Ext.under field.Ext.under_loop
  refine spec_bind L.zero fun t ⟨t1, t2⟩ => ?_
  refine spec_bind (Pₘ := fun r => Cells L hD r fun c => ∑ s, w c s * v s) ?_ fun r hr => by simpa only [spec_ok] using hr
  refine range_loop _ d (fun j (s : field.Ext F D C × Array F D) => s.1 = b ∧
    Cells L hD s.2 fun i => if i.val < j then (fun c => ∑ s, w c s * v s) i else (0 : Fin d → ZMod m) i)
    _ _ _ hD (by simp) ⟨rfl, cells_start L hD _ (cells_repeat L hD t1 t2)⟩ ?_ ?_
  · rintro c it it' ⟨o, x⟩ hc e ⟨rfl, hI⟩
    simp only [field.Ext.under_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [cel_index hD M c hc, lift, bind_tc_ok]
    refine spec_bind (L.dot _ _ (by rw [slice_val]; exact cel_mem hD fun i => (hM _ i).1) (by rw [slice_val]; exact cel_mem hD fun i => (hb i).1)
      (by rw [slice_val, slice_val, o.property, hD]; omega)) fun f ⟨f1, f2⟩ => ?_
    simp only [cel_update hD x c hc, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, cells_step L hD hc hI f1 (by rw [f2, slice_val, slice_val, dot_cells L hD (hM _) hb])⟩
  · rintro it ⟨o, x⟩ e ⟨rfl, hI⟩
    simp only [field.Ext.under_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, cells_end L hD hI⟩
theorem row_sum [NeZero d] (a : ZMod m) (x y : Fin d → ZMod m) (c : Fin d) : ∑ s, rowOf a x c s * y s = Run.folded' a x y c := by
  unfold Run.folded' rowOf
  rw [← (Equiv.subLeft c).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel]
  have e : c - s ≤ c ↔ s ≤ c := by
    have := s.isLt; have := c.isLt
    simp only [Fin.le_def, fin_sub]; split_ifs <;> omega
  simp only [e]
  split_ifs <;> ring
theorem mul_spec [NeZero d] (L : Laws I m) (hD : D.val = d) (hd : d ≤ 2 ^ 20) (hC : C.val < 2 ^ 20) (a b : field.Ext F D C) {u v}
    (ha : Cells L hD a u) (hb : Cells L hD b v) :
    field.Ext.Insts.CoreOpsArithMulExtExt.mul I a b ⦃ r => Cells L hD r (Run.folded' (C.val : ZMod m) u v) ⦄ := by
  unfold field.Ext.Insts.CoreOpsArithMulExtExt.mul
  refine spec_bind (matrix_spec L hD hd hC a ha) fun M hM => spec_mono (under_spec L hD hd b M hb hM) fun r hr i => ?_
  rw [← row_sum]; exact hr i
theorem array_eq (L : Laws I m) (a b : Array F D) : core.array.equality.PartialEqArray.eq I.corecmpPartialEqInst a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec I.corecmpPartialEqInst
    a.to_slice b.to_slice fun x y => L.ne x y)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
end Refine.MoulinMajorityFull.Ext
