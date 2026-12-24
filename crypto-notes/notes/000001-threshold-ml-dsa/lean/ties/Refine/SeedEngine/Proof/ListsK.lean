import Refine.SeedEngine.Proof.Clmul
/-! # Sums of products and lists over K -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset ControlFlow Gaps

theorem Gaps.elsK_length (l : List k.K) : (elsK l).length = l.length := by simp [elsK]
theorem Gaps.elsK_getD (l : List k.K) {j : ℕ} (h : j < l.length) : (elsK l).getD j 0 = elK l[j]! := by
  simp [elsK, List.getD_eq_getElem?_getD, h]
theorem Gaps.elsK_ext {l : List k.K} {m : List K} (hl : l.length = m.length) (h : ∀ j < l.length, elK l[j]! = m.getD j 0) : elsK l = m := by
  refine List.ext_getElem (by rw [elsK_length, hl]) fun j h1 h2 => ?_
  have := h j (hl ▸ h2)
  rw [← elsK_getD l (hl ▸ h2), List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact this
theorem Gaps.zip_getD (f : K → K → K) (a b : List k.K) {j : ℕ} (ha : j < a.length) (hb : j < b.length) :
    (List.zipWith f (elsK a) (elsK b)).getD j 0 = f (elK a[j]!) (elK b[j]!) := by
  simp [elsK, List.getD_eq_getElem?_getD, ha, hb]
theorem Gaps.dot_sum {a b : List k.K} (h : a.length = b.length) : dot (elsK a) (elsK b) = ∑ j ∈ range a.length, elK a[j]! * elK b[j]! := by
  induction a generalizing b with
  | nil => simp [dot, elsK]
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · simp at h
    · have := ih (b := b) (by simpa using h)
      rw [List.length_cons, sum_range_succ']
      simp only [dot, elsK, List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at *
      rw [this, add_comm]

/-- A loop that writes each place of a slice once. -/
theorem Gaps.slice_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T)))
    (P : ℕ → T → Prop) (s : Slice T)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < s.val.length → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ j < s.val.length, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!)
    _ _ _ s (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have hi : i.val < s.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [h0], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [Slice.set_val_eq, get_set _ (by omega)]
    · split
      · subst j; exact hv
      · exact h1 j (by omega)
    · rw [if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, by simpa using h1⟩

theorem Gaps.add_wide_spec (s p : Array U64 8#usize) :
    clmul.soft.dot_loop0_loop0 ⟨0#usize, 8#usize⟩ s p ⦃ r => sumK r = sumK s + sumK p ⦄ := by
  unfold clmul.soft.dot_loop0_loop0
  refine index_loop _ (fun k x => sumK x = sumK s + ∑ j ∈ range k, (gen ^ 64) ^ j * digits gen p.val[j]!.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h
    have hi : i.val < 8 := hi
    simp only [clmul.soft.dot_loop0_loop0.body, e, bind_tc_ok, lift]
    step with read_array as ⟨u, hu⟩
    step with read_array as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hv, sumK, set_xor gen _ _ (by scalar_tac), sum_range_succ, ← add_assoc, ← h, hu, sumK]
  · rintro it it' x e h
    simp only [clmul.soft.dot_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, sumK, sumK, array_sum gen p]⟩

theorem Gaps.soft_dot_spec (inst : core.convert.AsRef k.K (Array U64 4#usize)) (hi : ∀ x, inst.as_ref x = ok x) (a b : Slice k.K)
    (h : a.val.length = b.val.length) : clmul.soft.dot inst a b ⦃ r => sumK r = dot (elsK a.val) (elsK b.val) ⦄ := by
  unfold clmul.soft.dot clmul.soft.dot_loop0
  have e : ¬ a.len < b.len := by scalar_tac
  simp only [e, if_false, bind_tc_ok]
  refine index_loop _ (fun k x => sumK x = ∑ j ∈ range k, elK a.val[j]! * elK b.val[j]!) _ _ _ _ (by simp)
    (by simp only [sumK, wide_zeros]; simp) ?_ ?_
  · rintro i it it' x hi' e hx
    have hi' : i.val < b.val.length := by simpa using hi'
    simp only [clmul.soft.dot_loop0.body, e, bind_tc_ok, hi]
    step with read_slice as ⟨u, hu⟩
    step with read_slice as ⟨v, hv⟩
    step with productK_spec as ⟨p, hp⟩
    step with add_wide_spec as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, hx, hp, sum_range_succ, hu, hv]⟩
  · rintro it it' x e hx
    simp only [clmul.soft.dot_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hx, dot_sum h, h]; simp⟩
theorem Gaps.soft_inner_spec (inst : core.convert.AsRef k.K (Array U64 4#usize)) (hi : ∀ x, inst.as_ref x = ok x) (a b : Slice k.K)
    (h : a.val.length = b.val.length) : clmul.soft.inner inst a b ⦃ r => elK r = dot (elsK a.val) (elsK b.val) ⦄ := by
  unfold clmul.soft.inner
  step with soft_dot_spec inst hi a b h as ⟨p, hp⟩
  exact spec_mono (Proof.reduce_spec p) fun r hr => hr.trans hp

@[step] theorem add_productK_spec (s : k.Wide) (a b : k.K) : k.Wide.add_product s a b ⦃ r => sumK r = sumK s + elK a * elK b ⦄ := by
  unfold k.Wide.add_product
  refine spec_bind (productK_spec a b) fun p hp => ?_
  exact spec_mono (add_wide_spec s p) fun r hr => by rw [hr, hp]
@[step] theorem reduceK_spec (s : k.Wide) : k.Wide.reduce s ⦃ r => elK r = sumK s ⦄ := by
  unfold k.Wide.reduce
  step as ⟨r, hr⟩
  exact hr
@[step] theorem dotK_spec (a b : Slice k.K) (h : a.val.length = b.val.length) :
    k.K.dot a b ⦃ r => elK r = dot (elsK a.val) (elsK b.val) ⦄ := by
  unfold k.K.dot clmul.inner
  have e : a.len = b.len := by scalar_tac
  simp only [e, massert, if_true, bind_tc_ok]
  step with soft_inner_spec k.K.Insts.CoreConvertAsRefArrayU644 (fun _ => rfl) a b h as ⟨r, hr⟩
  exact hr
@[step] theorem add_dotK_spec (w : k.Wide) (a b : Slice k.K) (h : a.val.length = b.val.length) :
    k.Wide.add_dot w a b ⦃ r => sumK r = sumK w + dot (elsK a.val) (elsK b.val) ⦄ := by
  unfold k.Wide.add_dot clmul.dot
  have e : a.len = b.len := by scalar_tac
  simp only [e, massert, if_true, bind_tc_ok]
  step with soft_dot_spec k.K.Insts.CoreConvertAsRefArrayU644 (fun _ => rfl) a b h as ⟨p, hp⟩
  exact spec_mono (add_wide_spec w p) fun r hr => by rw [hr, hp]
@[step] theorem times_into_spec (out a b : Slice k.K) (h : a.val.length = b.val.length) (h' : out.val.length = a.val.length) :
    k.times_into out a b ⦃ r => elsK r.val = List.zipWith (· * ·) (elsK a.val) (elsK b.val) ⦄ := by
  unfold k.times_into clmul.times_into clmul.soft.times_into clmul.soft.times_into_loop
  have e : out.len = a.len := by scalar_tac
  have e' : out.len = b.len := by scalar_tac
  simp only [massert, if_pos e, if_pos e', bind_tc_ok]
  refine spec_mono (slice_loop _ (fun j v => elK v = elK a.val[j]! * elK b.val[j]!) out ?_ ?_) fun r hr => ?_
  · intro i it it' x hi e hx _
    simp only [clmul.soft.times_into_loop.body, e, bind_tc_ok, k.K.Insts.CoreConvertAsRefArrayU644.as_ref, k.K.Insts.CoreConvertAsMutArrayU644.as_mut]
    step with read_slice as ⟨u, hu⟩
    step with read_slice as ⟨v, hv⟩
    step with soft_times_spec as ⟨p, hp⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨p, by rw [hp, hu, hv], by rw [hb]⟩
  · intro it it' x e
    simp [clmul.soft.times_into_loop.body, e]
  · exact elsK_ext (by simp [elsK_length]; omega) fun j hj => by rw [hr.2 j (by omega), zip_getD _ _ _ (by omega) (by omega)]
@[step] theorem times_each_spec (a b : Slice k.K) (h : a.val.length = b.val.length) :
    k.times_each a b ⦃ r => elsK r.val = List.zipWith (· * ·) (elsK a.val) (elsK b.val) ⦄ := by
  unfold k.times_each clmul.times_each clmul.soft.times_each clmul.soft.times_each_loop
  have e : a.len = b.len := by scalar_tac
  simp only [massert, if_pos e, bind_tc_ok]
  refine spec_mono (slice_loop _ (fun j v => elK v = elK a.val[j]! * elK b.val[j]!) a ?_ ?_) fun r hr => ?_
  · intro i it it' x hi e hx hx'
    simp only [clmul.soft.times_each_loop.body, e, bind_tc_ok, k.K.Insts.CoreConvertAsRefArrayU644.as_ref, k.K.Insts.CoreConvertAsMutArrayU644.as_mut]
    step with read_slice as ⟨u, hu⟩
    step with read_slice as ⟨v, hv⟩
    step with soft_times_spec as ⟨p, hp⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨p, by rw [hp, hu, hv, hx'], by rw [hb]⟩
  · intro it it' x e
    simp [clmul.soft.times_each_loop.body, e]
  · exact elsK_ext (by simp [elsK_length]; omega) fun j hj => by rw [hr.2 j (by omega), zip_getD _ _ _ (by omega) (by omega)]
@[step] theorem square_into_spec (a b : Slice k.K) (h : a.val.length = b.val.length) :
    k.square_into a b ⦃ r => elsK r.val = (elsK b.val).map (· ^ 2) ⦄ := by
  unfold k.square_into clmul.square_into clmul.soft.square_into clmul.soft.square_into_loop
  have e : a.len = b.len := by scalar_tac
  simp only [massert, if_pos e, bind_tc_ok]
  refine spec_mono (slice_loop _ (fun j v => elK v = elK b.val[j]! ^ 2) a ?_ ?_) fun r hr => ?_
  · intro i it it' x hi e hx _
    simp only [clmul.soft.square_into_loop.body, e, bind_tc_ok, k.K.Insts.CoreConvertAsRefArrayU644.as_ref, k.K.Insts.CoreConvertAsMutArrayU644.as_mut]
    step with read_slice as ⟨u, hu⟩
    step with soft_square_spec as ⟨p, hp⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨p, by rw [hp, hu], by rw [hb]⟩
  · intro it it' x e
    simp [clmul.soft.square_into_loop.body, e]
  · refine elsK_ext (by simp [elsK_length]; omega) fun j hj => ?_
    have : j < b.val.length := by omega
    rw [hr.2 j (by omega)]
    simp [elsK, List.getD_eq_getElem?_getD, this]
@[step] theorem scale_add_spec (a b : Slice k.K) (s : k.K) (h : a.val.length = b.val.length) :
    k.scale_add a b s ⦃ r => elsK r.val = List.zipWith (fun x d => x + elK s * d) (elsK a.val) (elsK b.val) ⦄ := by
  unfold k.scale_add clmul.scale_add clmul.soft.scale_add clmul.soft.scale_add_loop
  have e : a.len = b.len := by scalar_tac
  simp only [massert, if_pos e, bind_tc_ok]
  refine spec_mono (slice_loop _ (fun j v => elK v = elK a.val[j]! + elK s * elK b.val[j]!) a ?_ ?_) fun r hr => ?_
  · intro i it it' x hi e hx hx'
    simp only [clmul.soft.scale_add_loop.body, e, bind_tc_ok, lift, k.K.Insts.CoreConvertAsRefArrayU644.as_ref, k.K.Insts.CoreConvertAsMutArrayU644.as_mut]
    step with read_slice as ⟨u, hu⟩
    step with soft_times_spec as ⟨p, hp⟩
    step as ⟨v, back, hv, hb⟩
    iterate 8 step with read_array
    refine ⟨_, ?_, by rw [hb]⟩
    rw [← hx', getElem!_pos x.val _ (by omega), ← hv, ← hu, mul_comm, ← hp]
    subst_vars
    simp only [elK, Array.make_val, four_list, UScalar.val_xor, digits_xor]
    rw [four gen p, four gen]
    ring
  · intro it it' x e
    simp [clmul.soft.scale_add_loop.body, e]
  · exact elsK_ext (by simp [elsK_length]; omega) fun j hj => by rw [hr.2 j (by omega), zip_getD _ _ _ (by omega) (by omega)]
theorem Gaps.weights_spec (w : Slice k.K) (h8 : w.val.length ≤ 8) (c : Array clmul.Plain 8#usize) :
    clmul.soft.mix_loop0 (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644 k.K.Insts.CoreConvertAsMutArrayU644)
      ⟨0#usize, w.len⟩ w c ⦃ r => ∀ m < w.val.length, r.val[m]! = w.val[m]! ⦄ := by
  unfold clmul.soft.mix_loop0
  refine spec_mono (fill_loop _ (fun m x => x = w.val[m]!) _ _ c (by simp) (by simpa using h8) ?_ ?_)
    fun r h m hm => h.1 m (by simp) (by simpa using hm)
  · intro i it it' x _ hi e _ _
    have hi : i.val < w.val.length := by simpa using hi
    simp only [clmul.soft.mix_loop0.body, e, bind_tc_ok, k.K.Insts.CoreConvertAsRefArrayU644.as_ref]
    step with read_slice as ⟨u, hu⟩
    step as ⟨y, hy⟩
    rw [hy, hu]
  · intro it it' x e
    simp [clmul.soft.mix_loop0.body, e]
theorem Gaps.gather_spec (v : Slice k.K) (n size i : Usize) (h8 : n.val ≤ 8) (hv : (n.val - 1) * size.val + i.val < v.val.length)
    (c : Array clmul.Plain 8#usize) :
    clmul.soft.mix_loop1_loop0 (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644 k.K.Insts.CoreConvertAsMutArrayU644)
      ⟨0#usize, n⟩ v size c i ⦃ r => ∀ m < n.val, r.val[m]! = v.val[m * size.val + i.val]! ⦄ := by
  unfold clmul.soft.mix_loop1_loop0
  refine spec_mono (fill_loop _ (fun m x => x = v.val[m * size.val + i.val]!) _ _ c (by simp) (by simpa using h8) ?_ ?_)
    fun r h m hm => h.1 m (by simp) hm
  · intro m it it' x _ hm e _ _
    have : m.val * size.val ≤ (n.val - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
    have := v.property
    simp only [clmul.soft.mix_loop1_loop0.body, e, bind_tc_ok, k.K.Insts.CoreConvertAsRefArrayU644.as_ref]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with read_slice as ⟨u, hu⟩
    step as ⟨y, hy⟩
    rw [hy, hu, hb, ha]
  · intro it it' x e
    simp [clmul.soft.mix_loop1_loop0.body, e]
@[step] theorem mixK_spec (v w : Slice k.K) (size count : Usize) (h1 : 1 ≤ w.val.length) (h8 : w.val.length ≤ 8)
    (hc : count.val ≤ size.val) (hv : (w.val.length - 1) * size.val + count.val ≤ v.val.length) :
    clmul.mix (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644 k.K.Insts.CoreConvertAsMutArrayU644) v w size count
      ⦃ r => elsK r.val = mixed (elsK v.val) (elsK w.val) size.val count.val ⦄ := by
  unfold clmul.mix clmul.soft.mix clmul.soft.mix_loop1
  have := v.property
  step as ⟨b, hb⟩
  step
  step
  step
  step as ⟨n, hn⟩
  have hn : n.val = w.val.length - 1 := by simpa using hn
  step as ⟨a, ha⟩
  step as ⟨c, hc'⟩
  step
  step with weights_spec as ⟨weights, hw⟩
  refine index_loop _ (fun k s => s.1.val.length = v.val.length ∧
    (∀ j < k, elK s.1.val[j]! = ∑ m ∈ range w.val.length, elK w.val[m]! * elK v.val[m * size.val + j]!) ∧
    ∀ j, k ≤ j → s.1.val[j]! = v.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, col⟩ hi e ⟨h0, h1', h2⟩
    dsimp only at h0 h1' h2
    simp only [clmul.soft.mix_loop1.body, e, bind_tc_ok, k.K.Insts.CoreConvertAsMutArrayU644.as_mut]
    step with gather_spec as ⟨col', hcol⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨s1, hs1, hs1'⟩
    step with soft_inner_spec clmul.Plain.Insts.CoreConvertAsRefArrayU644 (fun _ => rfl) as ⟨p, hp⟩
    step as ⟨_, back, _, hb⟩
    have ls : s.val.length = w.val.length := by simpa using hs'
    have ls1 : s1.val.length = w.val.length := by simpa using hs1'
    refine ⟨_, rfl, by simp [hb, h0], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hb, Slice.set_val_eq, get_set _ (by omega)]
    · split
      · subst j
        rw [hp, dot_sum (ls.trans ls1.symm), ls]
        refine sum_congr rfl fun m hm => ?_
        have hm : m < w.val.length := by simpa using hm
        rw [← hw m hm, ← h2 _ (Nat.le_add_left ..), ← hcol m (by simpa using hm), hs, hs1]
        simp [List.slice, hm]
      · exact h1' j (by omega)
    · rw [if_neg (by omega), h2 j (by omega)]
  · rintro it it' ⟨x, col⟩ e ⟨h0, h1', h2⟩
    dsimp only at h0 h1' h2
    simp only [clmul.soft.mix_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, elsK_ext (by simp [mixed, elsK_length, h0]) fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [mixed, elsK_length]; omega)]
    simp only [mixed, List.getElem_mapIdx]
    split
    · rename_i c
      rw [h1' j c, elsK_length]
      refine sum_congr rfl fun m hm => ?_
      have hm : m < w.val.length := by simpa using hm
      have : m * size.val ≤ (w.val.length - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
      rw [elsK_getD _ hm, elsK_getD _ (by omega)]
    · rw [h2 j (by omega), ← elsK_getD _ (by omega), List.getD_eq_getElem]
theorem listsK : ListsK := fun out a b s w h =>
  ⟨dotK_spec a b h, add_dotK_spec w a b h, times_into_spec out a b h, times_each_spec a b h, square_into_spec a b h,
    scale_add_spec a b s h, mixK_spec out a⟩

end Refine.SeedEngine.Proof
