import Refine.Aggregate.Proof.Layers.Eq
import Refine.Aggregate.Proof.Layers.Theta
open Aggregate.Reader aggregate_verify aggregate_verify.outer.keccak_layers

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
variable {F E : Type} [Field E] {I : subfield.Fe F} {φ : F → E}
variable {ly : Layout}

theorem check_true (s : base.Check) : base.check true s = ok (.Ok ()) := by simp [base.check]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem extend_spec {α : Type} (C : core.clone.Clone α) (v : alloc.vec.Vec α) (s : Slice α)
    (hC : ∀ x ∈ s.val, C.clone x = ok x) (hl : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice C v s ⦃ o => o.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e1, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := C.clone) hC)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos hl]
  split
  · rename_i s' e2
    rw [e1, Result.match.ok] at e2
    cases e2
    simp
  all_goals simp_all

theorem one_shl_spec (k : Usize) (hk : k.val < 32) : (1#usize <<< k : Result Usize) ⦃ z => z.val = 2 ^ k.val ⦄ := by
  have hb := lt_numBits hk
  step as ⟨z, hz, _⟩
  rw [hz, Nat.shiftLeft_eq]
  have h1 : (2 : ℕ) ^ k.val < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right (by norm_num) hb
  simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
  simpa using Nat.mod_eq_of_lt h1

@[step] theorem clog2_spec (n : Usize) (hn : n.val ≤ 2 ^ 19) : clog2 n ⦃ k => k.val = Nat.clog 2 n.val ⦄ := by
  unfold clog2 clog2_loop
  have hc : Nat.clog 2 n.val ≤ 19 := Nat.clog_le_of_le_pow hn
  apply loop.spec_decr_nat (fun k : Usize => 19 - k.val) (fun k : Usize => k.val ≤ 19 ∧ ∀ j < k.val, 2 ^ j < n.val)
  · rintro k ⟨hk, hj⟩
    unfold clog2_loop.body
    step with one_shl_spec as ⟨i, hi⟩
    split
    · rename_i hlt
      have h1 : 2 ^ k.val < n.val := by rw [← hi]; exact hlt
      have h2 := lt_clog_of_loop h1
      step as ⟨k1, hk1⟩
      refine ⟨by omega, fun j hj' => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hk1 ▸ hj') with h | rfl
      · exact hj j h
      · exact h1
    · rename_i hge
      have h1 : n.val ≤ 2 ^ k.val := by rw [← hi]; exact Nat.le_of_not_lt hge
      simpa using clog_of_loop hj h1
  · simp

@[step] theorem sizes_of_spec (lay : base.Layout) (hl : LayoutOk lay ly) :
    Sizes.of lay ⦃ r => ∃ sz, r = .Ok sz ∧ SizesOk sz ly ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hl.fits
  have c1 := hl.fits.2.1
  have c2 := fits_lf hl.fits
  obtain ⟨hmu, hlu, hnn, hnb, hna, hfit⟩ := hl
  unfold Sizes.of
  have e1 : lay.nn ≤ lay.nb := by scalar_tac
  have e2 : lay.lu ≥ 4#usize := by scalar_tac
  simp only [e1, e2, if_true, bind_assoc_eq]
  step as ⟨i, hi⟩
  have e3 : i ≥ 1#usize := by scalar_tac
  simp only [e3, if_true, bind_assoc_eq]
  step as ⟨i1, hi1⟩
  have e4 : lay.mu ≥ i1 := by scalar_tac
  simp only [e4, decide_true, bind_tc_ok, check_true, core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨j, hj⟩
  step as ⟨lf, hlf⟩
  step as ⟨m6, hm6⟩
  step as ⟨lb, hlb⟩
  have hlf' : lf.val = ly.lf := by rw [hlf, hj, hnb, hna]; rfl
  have e5 : lf ≤ lb := by scalar_tac
  have e6 : lb < 32#usize := by scalar_tac
  have e7 : lay.lu < 32#usize := by scalar_tac
  simp only [e5, e6, e7, decide_true, if_true, bind_tc_ok, check_true]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  exact ⟨_, rfl, hlu, hlf', by dsimp only; omega, by dsimp only; omega, hnn, hnb, hna, hfit⟩

@[step] theorem class_banks_spec (sz : Sizes) (hs : SizesOk sz ly) (cls : Usize) (hc : cls.val < 4) :
    Sizes.class_banks sz cls ⦃ r => r.end.val ≤ 2 ^ ly.lf ∧
      Ico r.start.val r.end.val = if cls.val < 4 then banks ly cls.val else ∅ ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hs.fits
  have c1 := fits_banks ly
  have h1 := hs.nn; have h2 := hs.nb; have h3 := hs.na; have h5 := hs.lf
  unfold Sizes.class_banks
  split
  · rename_i e
    simp [e, banks, h1]; omega
  · rename_i e
    simp [e, banks, h1, h2]; omega
  · rename_i e
    step as ⟨i, hi⟩
    simp [e, banks, hi, h2, h3]; omega
  · rename_i e0 e1 e2
    have e : cls.val = 3 := by
      have : cls.val = 0 ∨ cls.val = 1 ∨ cls.val = 2 ∨ cls.val = 3 := by omega
      rcases this with h | h | h | h <;> first | contradiction | exact h
    step as ⟨i, hi⟩
    step with one_shl_spec as ⟨i1, hi1⟩
    simp [e, banks, hi, hi1, h2, h3, h5]

@[step] theorem top_deg_spec (sz : Sizes) (hs : SizesOk sz ly) (k : Usize) :
    Sizes.top_deg sz k ⦃ d => d.val = topDeg ly.lu ly.lf (k.val + 9) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hs.fits
  have h1 := hs.lu; have h5 := hs.lf
  unfold Sizes.top_deg topDeg
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  step* <;> split <;> scalar_tac

@[step] theorem j_pos_spec (sz : Sizes) (h : 4 ≤ sz.lu.val) :
    Sizes.j_pos sz ⦃ p => p.val = sz.lu.val - 3 ⦄ := by
  unfold Sizes.j_pos
  step*

@[step] theorem b_pos_spec (sz : Sizes) (k : Usize) (h : 4 ≤ sz.lu.val) (h' : sz.lu.val + k.val ≤ 100) :
    Sizes.b_pos sz k ⦃ p => p.val = sz.lu.val - 2 + k.val ⦄ := by
  unfold Sizes.b_pos
  step*

@[step] theorem u_pos_spec (sz : Sizes) (k : Usize) (h : 4 ≤ sz.lu.val) (h' : sz.lu.val + sz.lf.val ≤ 100) :
    Sizes.u_pos sz k ⦃ p => p.val = uPos sz.lu.val sz.lf.val k.val ⦄ := by
  unfold Sizes.u_pos uPos
  step*

theorem push_map (φ : F → E) {out o : alloc.vec.Vec F} {rt : Slice F} {p : ℕ} (hp : p < rt.val.length)
    (ho : o.val = out.val ++ [rt.val[p]]) : o.val.map φ = out.val.map φ ++ [tab φ rt.val p] := by
  rw [ho, List.map_append, List.map_singleton, tab_getElem φ]

theorem bank_point_spec (φ : F → E) (sz : Sizes) (hs : SizesOk sz ly) (rt : Slice F) (hr : rt.length = ly.fv) :
    Sizes.bank_point I sz rt ⦃ out =>
      out.val.map φ = (List.range ly.lf).map fun k => tab φ rt.val (ly.lu - 2 + k) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hs.fits
  have h1 := hs.lu; have h5 := hs.lf
  unfold Sizes.bank_point Sizes.bank_point_loop
  apply range_loop _ _ (fun k (out : alloc.vec.Vec F) =>
    out.val.map φ = (List.range k).map fun k => tab φ rt.val (ly.lu - 2 + k))
  · intro it it' out ho hn
    simp only [Sizes.bank_point_loop.body, hn, bind_tc_ok]
    simpa [h5] using ho
  · intro k it it' out hk ho hn
    have hl : out.val.length = k.val := by simpa using congrArg List.length ho
    simp only [Sizes.bank_point_loop.body, hn, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    step as ⟨o, ho'⟩
    refine .inl ⟨o, rfl, ?_⟩
    rw [push_map φ _ (hx ▸ ho'), ho, List.range_succ, List.map_append, hp, h1]
    rfl
  · simp
  · simp [alloc.vec.Vec.with_capacity]

@[step] theorem bit_order_spec (φ : F → E) (sz : Sizes) (hs : SizesOk sz ly) (rt : Slice F) (hr : rt.length = ly.fv) :
    Sizes.bit_order I sz rt ⦃ out => out.val.map φ = bitOrder ly.lu ly.lf (tab φ rt.val) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hs.fits
  have h1 := hs.lu; have h5 := hs.lf
  unfold Sizes.bit_order
  have first : Sizes.bit_order_loop0 ⟨0#usize, sz.lu⟩ sz.lu sz.lf sz.v sz.lb sz.nn sz.nb sz.na rt
      (alloc.vec.Vec.with_capacity F sz.v) ⦃ out =>
        out.val.map φ = (List.range ly.lu).map fun k => tab φ rt.val (uPos ly.lu ly.lf k) ⦄ := by
    unfold Sizes.bit_order_loop0
    apply range_loop _ _ (fun k (out : alloc.vec.Vec F) =>
      out.val.map φ = (List.range k).map fun k => tab φ rt.val (uPos ly.lu ly.lf k))
    · intro it it' out ho hn
      simp only [Sizes.bit_order_loop0.body, hn, bind_tc_ok]
      simpa [h1] using ho
    · intro k it it' out hk ho hn
      have hl : out.val.length = k.val := by simpa using congrArg List.length ho
      simp only [Sizes.bit_order_loop0.body, hn, bind_tc_ok]
      step as ⟨p, hp⟩
      have hb : p.val < rt.length := by rw [hp, uPos]; split <;> omega
      step as ⟨x, hx⟩
      step as ⟨o, ho'⟩
      refine .inl ⟨o, rfl, ?_⟩
      rw [push_map φ _ (hx ▸ ho'), ho, List.range_succ, List.map_append, hp, h1, h5]
      rfl
    · simp
    · simp [alloc.vec.Vec.with_capacity]
  step with first as ⟨o1, ho1⟩
  have hl1 : o1.val.length = ly.lu := by simpa using congrArg List.length ho1
  step as ⟨p, hp⟩
  step as ⟨x, hx⟩
  step as ⟨o2, ho2⟩
  have e2 := push_map φ _ (hx ▸ ho2)
  rw [ho1, hp, h1] at e2
  unfold Sizes.bit_order_loop1
  apply range_loop _ _ (fun k (out : alloc.vec.Vec F) =>
    out.val.map φ = o2.val.map φ ++ (List.range k).map fun k => tab φ rt.val (ly.lu - 2 + k))
  · intro it it' out ho hn
    simp only [Sizes.bit_order_loop1.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨out, rfl, by rw [ho, e2, h5, bitOrder]⟩
  · intro k it it' out hk ho hn
    have hl : out.val.length = ly.lu + 1 + k.val := by
      have := congrArg List.length ho
      rw [e2] at this
      simp at this
      omega
    simp only [Sizes.bit_order_loop1.body, hn, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    step as ⟨o, ho'⟩
    refine .inl ⟨o, rfl, ?_⟩
    rw [push_map φ _ (hx ▸ ho'), ho, List.range_succ, List.map_append, hp, h1, List.append_assoc]
    rfl
  · simp
  · simp

theorem class_sum_spec [CharP E 2] (h : FeOk I φ) (hf : Fits ly) (cls : ℕ) (r : core.ops.range.Range Usize)
    (w : alloc.vec.Vec (Array F 2#usize)) (w0 w1 : ℕ → E) (h1 : r.end.val ≤ 2 ^ ly.lf)
    (h2 : Ico r.start.val r.end.val = if cls < 4 then banks ly cls else ∅) (hw : w.length = ly.lf)
    (hc : ∀ i < ly.lf, fac φ 0 w.val i = w0 i ∧ fac φ 1 w.val i = w1 i) :
    bank_sum I r w.deref ⦃ s => φ s = if cls < 4 then ∑ b ∈ banks ly cls, prodW w0 w1 ly.lf b else 0 ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hf
  have hw' : w.deref.length = ly.lf := by rw [← hw]; exact congrArg List.length (deref_val w)
  refine spec_mono (bank_sum_spec h r w.deref (by omega) (by rw [hw']; exact h1)) fun s hs => ?_
  rw [hs, h2, hw', deref_val]
  split
  · refine sum_congr rfl fun b _ => prod_congr rfl fun i hi => ?_
    rw [(hc i (mem_range.1 hi)).1, (hc i (mem_range.1 hi)).2]
  · simp

theorem prodW_eqv (r : ℕ → E) (n b : ℕ) : prodW (fun i => 1 + r i) r n b = eqv n r b := rfl

theorem index_tab (φ : F → E) {n : Usize} (a : Array F n) (i : Usize) (hi : i.val < n.val) :
    a.index_usize i ⦃ x => φ x = tab φ a.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, tab_getElem φ]

theorem top_mask_spec [CharP E 2] (h : FeOk I φ) (sz : Sizes) (hs : SizesOk sz ly) (rj : F) (rb : Slice F)
    (e : Array F 8#usize) (hb : rb.length = ly.lf) :
    top_mask I sz rj rb e ⦃ m => ∀ i < 3, tab φ m.val i =
      topMask (φ rj) (∑ b ∈ banks ly 1, eqv ly.lf (tab φ rb.val) b) 0 0 (tab φ e.val) i ⦄ := by
  unfold top_mask
  step as ⟨w, hw, hw'⟩
  rw [hb] at hw hw'
  step as ⟨r, hr, hr'⟩
  step with class_sum_spec h hs.fits 1 r w _ _ hr hr' hw hw' as ⟨A, hA⟩
  simp only [Nat.one_lt_ofNat, if_true, prodW_eqv] at hA
  rw [← hA]
  clear hw hw' hr hr' hA
  repeat' first | step with index_tab φ e | step
  have three (a b c : F) (f : ℕ → E) (ha : φ a = f 0) (hb : φ b = f 1) (hc : φ c = f 2) :
      ∀ i < 3, tab φ [a, b, c] i = f i := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simpa [tab, pt]
  rw [Array.make_val]
  refine three _ _ _ _ ?_ ?_ ?_ <;> simp [topMask, *]

theorem top_weight_spec [CharP E 2] (h : FeOk I φ) (sz : Sizes) (hs : SizesOk sz ly) (a : F) (rt : Slice F)
    (e : Array F 8#usize) (r : ℕ → E) (hn : rt.length = ly.fv) (hr : ∀ k < ly.fv, tab φ rt.val k = r (9 + k))
    (he : ∀ y < 8, tab φ e.val y = pl r y) :
    top_weight I sz a rt e ⦃ w => ∀ x : Fin 5, tab φ w.val x = topWeight ly (φ a) r x ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hs.fits
  have h1 := hs.lu
  unfold top_weight
  step as ⟨p, hp⟩
  step as ⟨rj, hj⟩
  have ej : φ rj = onJ ly r := by rw [hj, tab_getElem φ, hr _ (by omega), hp, h1, onJ]
  step with bank_point_spec φ sz hs rt hn as ⟨rb, hb⟩
  have hl : rb.deref.length = ly.lf := by simpa [deref_val] using congrArg List.length hb
  step with top_mask_spec h sz hs rj rb.deref e hl as ⟨m, hm⟩
  have eb : ∀ b, eqv ly.lf (tab φ rb.deref.val) b = eqv ly.lf (onB ly r) b := fun b => eqv_congr (fun k hk => by
    rw [deref_val, tab, hb, onB, ← hr _ (by omega)]
    simp [pt, hk]) b
  simp only [eb, ej] at hm
  step as ⟨z, hz⟩
  unfold top_weight_loop
  apply range_loop _ _ (fun k (w : Array F 5#usize) => ∀ x < k, tab φ w.val x = powLoop (φ a) x * tab φ m.val (min x 2))
  · intro it it' w hw hn
    simp only [top_weight_loop.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨w, rfl, fun x => ?_⟩
    rw [hw x x.2, hm _ (by omega), topMask_eq ly (φ a) r _ fun y hy => he y (by omega)]
  · intro k it it' w hk hw hn
    simp only [top_weight_loop.body, hn, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨i, hi⟩
    have hi' : i.val = min k.val 2 := by rw [hi]; simp
    step with index_tab φ m as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨w', hw'⟩
    refine .inl ⟨w', rfl, fun x hx => ?_⟩
    rw [hw', Array.set_val_eq, tab_set φ _ _ _ (by simpa using hk)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h' | rfl
    · rw [Function.update_of_ne h'.ne, hw x h']
    · rw [Function.update_self, ht2, ht, ht1, hi']
  · simp
  · simp

end Refine.Aggregate.Layers
