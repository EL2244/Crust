import Refine.SeedEngine.Proof.Parts.CellMath
import Refine.SeedEngine.Statement.PartCalls
/-! # Cuts, fill bits and tested wires side by side -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Rust.Scalar Classical
namespace Parts

theorem top_spec (d : Slice U32) (a b : Usize) (hd : Red d.val) (hab : a.val ≤ b.val) (hb : b.val ≤ d.val.length) :
    run.cells_loop0_loop0 ⟨a, b⟩ d 0#u32 ⦃ r => (r.val >>> 31 = 0 ↔ ∀ j, a.val ≤ j → j < b.val → (d.val[j]!).val ≠ q - 1) ⦄ := by
  unfold run.cells_loop0_loop0
  refine index_loop _ (fun k (r : U32) => a.val ≤ k ∧ (r.val >>> 31 = 0 ↔ ∀ j, a.val ≤ j → j < k → (d.val[j]!).val ≠ q - 1)) _ _ _ _ hab
    ⟨le_rfl, by simp; omega⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2⟩
    simp only [run.cells_loop0_loop0.body, e, bind_tc_ok]
    have hq : mldsa.ring.Q.val = 8380417 := Refine.Mldsa.Q_val
    have hq' : q = 8380417 := rfl
    step as ⟨u, hu⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have ex : d.val[i.val]! = x := by rw [hx, getElem!_pos]
    have lx : x.val < q := ex ▸ Residue.red_get hd _
    have ey : y.val >>> 31 = if u.val < x.val then 1 else 0 := by
      rw [hy]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hz, UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, h2, ey]
    refine ⟨fun ⟨u, v⟩ j h h' => ?_, fun h => ⟨fun j h' h'' => h j h' (by omega), ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h' with c | rfl
      · exact u j h c
      · rw [ex]; split at v <;> omega
    · have := h _ h1 (by omega)
      rw [ex] at this
      split <;> omega
  · rintro it it' t e ⟨-, h⟩
    simp only [run.cells_loop0_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem group_spec (d : Slice U32) (a b bits : Usize) (out : alloc.vec.Vec U32) (keep : U32) {V : Prop} (hm : Mask keep (¬ V)) (hd : Red d.val)
    (hab : a.val ≤ b.val) (hb : b.val ≤ d.val.length) (ho : out.val.length = d.val.length) (hk : bits.val ≤ 13) :
    run.cells_loop0_loop1 ⟨a, b⟩ d bits out keep ⦃ r => r.val.length = d.val.length ∧ ∀ j, (r.val[j]!).val =
      if a.val ≤ j ∧ j < b.val then (if ¬ V then (d.val[j]!).val / ((q - 1) / 2 ^ bits.val) else 0) else (out.val[j]!).val ⦄ := by
  unfold run.cells_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => a.val ≤ k ∧ r.val.length = d.val.length ∧ ∀ j, (r.val[j]!).val =
      if a.val ≤ j ∧ j < k then (if ¬ V then (d.val[j]!).val / ((q - 1) / 2 ^ bits.val) else 0) else (out.val[j]!).val) _ _ _ _ hab
    ⟨le_rfl, ho, fun j => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2, h3⟩
    simp only [run.cells_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    step as ⟨y', hy'⟩
    step as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    step as ⟨v, hv⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨m, em⟩
    have ex : d.val[i.val]! = x := by rw [hx, getElem!_pos]
    have lx : x.val < q := ex ▸ Residue.red_get hd _
    have hq' : q = 8380417 := rfl
    have ly : y.val ≤ x.val := by rw [hy]; exact Nat.shiftRight_le ..
    have ez : z.val = y.val * 1074791426 := by
      rw [hz, core.num.U64.wrapping_mul_val_eq, hy', U32.cast_U64_val_eq, Refine.Mldsa.size64]
      exact Nat.mod_eq_of_lt (by show y.val * 1074791426 < _; omega)
    have ez' : z'.val = x.val / ((q - 1) / 2 ^ bits.val) := by rw [hz', ez, hy, hu, cell_eq lx hk]
    have ev : v.val = x.val / ((q - 1) / 2 ^ bits.val) := by
      have : x.val / ((q - 1) / 2 ^ bits.val) ≤ x.val := Nat.div_le_self ..
      rw [hv, UScalar.cast_val_eq, ez']
      exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    have em' : m.val = if ¬ V then v.val else 0 := by rw [em]; exact hm.and_right v
    refine ⟨_, rfl, by omega, by simp [hback, h2], fun j => ?_⟩
    by_cases c : j = i.val
    · subst c
      rw [if_pos (by omega), ex, ← ev, ← em', hback]; simp_lists
    · have := h3 j
      rw [if_congr (show a.val ≤ j ∧ j < i.val + 1 ↔ a.val ≤ j ∧ j < i.val by omega) rfl rfl, ← this, hback]; simp_lists
  · rintro it it' t e ⟨-, h⟩
    simp only [run.cells_loop0_loop1.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem void_iff {k : Cut} {d : List U32} {g : ℕ} :
    (∀ j, k.group.val * g ≤ j → j < k.group.val * (g + 1) → (d[j]!).val ≠ q - 1) ↔ ¬ Void k (nats d) g := by
  simp only [Void, Residue.nats_get, not_exists, not_and, Nat.mul_succ]
  refine ⟨fun h i hi => h _ (by omega) (by omega), fun h j h1 h2 => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact h i (by omega)

theorem groups_spec (d : Slice U32) (k : Cut) (n : Usize) (v : alloc.vec.Vec U64) (out : alloc.vec.Vec U32) (hd : Red d.val)
    (hn : d.val.length = k.group.val * n.val) (hk : k.bits.val ≤ 13) (hv : v.val = List.replicate ((n.val + 63) / 64) 0#u64)
    (ho : out.val = List.replicate d.val.length 0#u32) :
    run.cells_loop0 ⟨0#usize, n⟩ d k.group k.bits v out ⦃ v c => v.val.length = (n.val + 63) / 64 ∧
      (∀ i, bit v.val i = decide (i < n.val ∧ Void k (nats d.val) i)) ∧ c.val.length = d.val.length ∧ ∀ j < d.val.length, (c.val[j]!).val =
        if Void k (nats d.val) (j / k.group.val) then 0 else (d.val[j]!).val / ((q - 1) / 2 ^ k.bits.val) ⦄ := by
  unfold run.cells_loop0
  have big := d.property
  refine index_loop _ (fun g (s : alloc.vec.Vec U64 × alloc.vec.Vec U32) => s.1.val.length = (n.val + 63) / 64 ∧
      (∀ i, bit s.1.val i = decide (i < g ∧ Void k (nats d.val) i)) ∧ s.2.val.length = d.val.length ∧ ∀ j, (s.2.val[j]!).val =
        if k.group.val * g ≤ j ∨ Void k (nats d.val) (j / k.group.val) then 0 else (d.val[j]!).val / ((q - 1) / 2 ^ k.bits.val))
    _ _ _ (v, out) (by simp) ⟨by simp [hv], fun i => by simp [hv, bit_zeros], by simp [ho], fun j => by
      rw [ho, if_pos (by simp)]; exact Residue.replicate_zero rfl _ _⟩ ?_ ?_
  · rintro g it it' ⟨w, o⟩ hg e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hle : k.group.val * (g.val + 1) ≤ k.group.val * n.val := Nat.mul_le_mul_left _ hg
    have hs : k.group.val * (g.val + 1) = k.group.val * g.val + k.group.val := Nat.mul_succ ..
    have inside : ∀ j, k.group.val * g.val ≤ j → j < k.group.val * (g.val + 1) → j / k.group.val = g.val := fun j a b =>
      Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
    simp only [run.cells_loop0.body, e, bind_tc_ok]
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have : k.group.val * i4.val = k.group.val * (g.val + 1) := by rw [e4]
    step as ⟨i5, e5⟩
    refine spec_bind (top_spec d i3 i5 hd (by omega) (by omega)) fun top ht => ?_
    rw [e3, e5, e4, void_iff] at ht
    have one : top.val >>> 31 = if Void k (nats d.val) g.val then 1 else 0 := by
      have : top.val < 2 ^ 32 := top.hBounds
      have lt : top.val >>> 31 < 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
      split
      · rename_i c
        have := mt ht.1 (not_not.2 c)
        omega
      · exact ht.2 ‹_›
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, back, e11, hback⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step as ⟨i14, e14⟩
    have hm : Mask i14 (¬ Void k (nats d.val) g.val) := by
      rw [e14]; exact mask_of_pred (ty := .U32) (by rw [e13, one]) rfl
    simp only [seed_engine.core.hint.black_box, bind_tc_ok, Std.uncurry_apply_pair, id]
    step as ⟨i15, e15⟩
    step as ⟨i16, e16⟩
    have : k.group.val * i16.val = k.group.val * (g.val + 1) := by rw [e16]
    step as ⟨i17, e17⟩
    refine spec_bind (group_spec d i15 i17 k.bits o i14 hm hd (by omega) (by omega) h3 hk) fun o' ⟨g1, g2⟩ => ?_
    refine spec_ok _ |>.2 ⟨(_, _), rfl, by simp [hback, h1], fun i => ?_, g1, fun j => ?_⟩
    · have hb : (back i12).val = w.val.set i10.val i12 := by simp [hback]
      have e7' : i7.val = if Void k (nats d.val) g.val then 1 else 0 := by rw [e7, U32.cast_U64_val_eq, e6, one]
      have e9' : i9.val = if Void k (nats d.val) g.val then 2 ^ (g.val % 64) else 0 := by
        rw [e9, e8, e7', Nat.shiftLeft_eq, U64.size_eq]
        split
        · rw [one_mul]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show _ < 64 by omega)) (by norm_num))
        · simp
      rw [hb, Copy.bit_set _ _ _ (by omega)]
      split
      · rename_i c
        rw [e12, UScalar.val_or, Nat.testBit_or, e11, Copy.bit_at _ _ _ _ (by omega), h2, e9', show 64 * i10.val + i % 64 = i by omega]
        split
        · rename_i void
          rw [Nat.testBit_two_pow, ← Bool.decide_or]
          refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
          · rcases h with h | h
            · exact ⟨by omega, h.2⟩
            · exact ⟨by omega, by rwa [show i = g.val by omega]⟩
          · by_cases c : i = g.val
            · exact .inr (by omega)
            · exact .inl ⟨by omega, h.2⟩
        · rename_i void
          rw [Nat.zero_testBit, Bool.or_false]
          refine decide_eq_decide.2 (and_congr_left fun h => ⟨by omega, fun c => ?_⟩)
          by_contra c'
          exact void (by rwa [show g.val = i by omega])
      · rw [h2]
        exact decide_eq_decide.2 (and_congr_left fun _ => by omega)
    · rw [g2, h4]
      by_cases c : i15.val ≤ j ∧ j < i17.val
      · rw [if_pos c, inside j (by omega) (by omega)]
        by_cases void : Void k (nats d.val) g.val
        · rw [if_neg (not_not.2 void), if_pos (.inr void)]
        · rw [if_pos void, if_neg (by rintro (h | h); omega; exact void h)]
      · rw [if_neg c]
        exact if_congr (or_congr_left (by omega)) rfl rfl
  · rintro it it' ⟨w, o⟩ e ⟨h1, h2, h3, h4⟩
    simp only [run.cells_loop0.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, h1, h2, h3, fun j hj => ?_⟩
    rw [h4]
    exact if_congr (or_iff_right (by omega)) rfl rfl

theorem clear_fill_spec (m n : ℕ) (l : Slice U64) (c : Usize) (hl : l.val.length = n * ((c.val + 63) / 64)) :
    run.clear_fill l c ⦃ r => Planes m n c.val r.val (lanesOf m n c.val l.val) ⦄ := by
  unfold run.clear_fill
  step as ⟨w, hw⟩
  step as ⟨b, hb⟩
  have ew : w.val = (c.val + 63) / 64 := hw
  have big := l.property
  have hcount : (if b = true then ok 0#usize else l.len / w) ⦃ i => i.val = if c.val % 64 = 0 then 0 else n ⦄ := by
    split
    · simp_all
    · have : c.val % 64 ≠ 0 := by simp_all
      step as ⟨i, hi⟩
      rw [if_neg this, hi, Slice.len_val, ew]
      show l.val.length / _ = _
      rw [hl, Nat.mul_div_cancel _ (by omega)]
  refine spec_bind hcount fun t ht => ?_
  unfold run.clear_fill_loop
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = n * ((c.val + 63) / 64) ∧ ∀ e, ∀ i < 64 * ((c.val + 63) / 64),
    bit r.val (64 * (e * ((c.val + 63) / 64)) + i) = (bit l.val (64 * (e * ((c.val + 63) / 64)) + i) && (decide (k ≤ e) || decide (i < c.val))))
    _ _ _ l (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro k it it' s hk e ⟨h1, h2⟩
    have hc : c.val % 64 ≠ 0 := fun h => by rw [if_pos h] at ht; omega
    rw [if_neg hc] at ht
    have := Terms.plane_le (w := (c.val + 63) / 64) (show k.val < n by omega)
    simp only [run.clear_fill_loop.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    have e1' : i1.val = 2 ^ (c.val % 64) := by
      rw [e1, e0, Nat.shiftLeft_eq, U64.size_eq, one_mul]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show _ < 64 by omega)) (by norm_num))
    have : 0 < i1.val := by rw [e1']; positivity
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have : i3.val * w.val = k.val * ((c.val + 63) / 64) + (c.val + 63) / 64 := by rw [e3, ew, Nat.add_mul, one_mul]
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun e i hi => ?_⟩
    rw [hs, Slice.set_val_eq, clear_plane (k := k.val) h1 (by omega) hc (by rw [Nat.add_mul, one_mul]; omega)
      (by rw [e7, and_low (k := c.val % 64) (by omega), e6, getElem!_pos]) hi, h2 e i hi, Bool.and_assoc]
    congr 1
    rcases Nat.lt_trichotomy e k.val with h | rfl | h
    · simp [h.ne, Nat.not_le_of_lt h, show ¬ k.val + 1 ≤ e by omega]
    · simp
    · simp [h.ne', h.le, show k.val + 1 ≤ e by omega]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [run.clear_fill_loop.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, planes_cleared h1 fun e he i hi => ?_⟩
    rw [h2 e i hi, ht]
    split
    · simp [show i < c.val by omega]
    · simp [Nat.not_le_of_lt he]

theorem beside_spec (W : Words64) (T : Type) (copy : core.marker.Copy T) (zero : core.default.Default T) (z0 : T)
    (hcl : ∀ a, copy.cloneInst.clone a = ok a) (h0 : zero.default = ok z0) (rows gaps : Slice T) (c slots : Usize) (hc : c.val < cap) (hs : slots.val ≤ 32)
    (hl : c.val * slots.val ≤ rows.val.length) : run.beside copy zero rows gaps c slots ⦃ r =>
      r.val = (List.range slots.val).flatMap fun s => (rows.val.drop (c.val * s)).take c.val ++ [gaps.val.getD s z0] ⦄ := by
  unfold run.beside run.beside_loop
  have big := umax W
  have := rows.property
  rw [cap_eq] at hc
  step as ⟨i, hi⟩
  have : i.val * slots.val ≤ 4294967296 * 32 := Nat.mul_le_mul (by omega) hs
  step as ⟨i1, h1⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec T) => r.val.length ≤ 4294967296 * k ∧
    r.val = (List.range k).flatMap fun s => (rows.val.drop (c.val * s)).take c.val ++ [gaps.val.getD s z0]) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro s it it' o hs' e ⟨g1, g2⟩
    have hle : c.val * (s.val + 1) ≤ c.val * slots.val := Nat.mul_le_mul_left _ hs'
    have : c.val * (s.val + 1) = c.val * s.val + c.val := Nat.mul_succ ..
    simp only [run.beside_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have : c.val * b.val = c.val * (s.val + 1) := by rw [hb]
    step as ⟨z, hz⟩
    step as ⟨part, p1, p2⟩
    have lp : part.val.length = c.val := by have : part.val.length = _ := p2; omega
    refine spec_bind (extend_spec' _ hcl o part (by omega)) fun o1 h => ?_
    have lo : o1.val.length = o.val.length + c.val := by simp [h, lp]
    have ep : part.val = (rows.val.drop (c.val * s.val)).take c.val := by
      rw [p1, List.slice, ha, show z.val - c.val * s.val = c.val by omega]
    have last : ∀ t, t = gaps.val.getD s.val z0 → (do let o2 ← alloc.vec.Vec.push o1 t; ok (ControlFlow.cont (it', o2)) :
        Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) ⦃ r => ∃ s', r = .cont (it', s') ∧
        s'.val.length ≤ 4294967296 * (s.val + 1) ∧ s'.val = (List.range (s.val + 1)).flatMap fun s =>
          (rows.val.drop (c.val * s)).take c.val ++ [gaps.val.getD s z0] ⦄ := fun t ht => by
      step as ⟨o2, h2⟩
      refine ⟨_, rfl, by simp [h2, lo]; omega, ?_⟩
      rw [h2, h, g2, ep, ht, List.range_succ, List.flatMap_append]
      simp
    split
    · have : s.val < gaps.val.length := by scalar_tac
      step as ⟨t, ht⟩
      exact last t (by simp [ht, List.getD_eq_getElem?_getD, this])
    · have : gaps.val.length ≤ s.val := by scalar_tac
      simp only [h0, bind_tc_ok]
      exact last _ (by simp [List.getD_eq_getElem?_getD, *])
  · rintro it it' o e ⟨-, h⟩
    simp only [run.beside_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

end Parts

theorem cuts_holds : Cuts := by
  intro W d k hd h0 ⟨n, hn⟩ hk
  unfold run.cells
  step as ⟨g, hg⟩
  have eg : g.val = n := by
    rw [hg, Slice.len_val]; show d.val.length / _ = _
    rw [hn, Nat.mul_div_cancel_left _ h0]
  step as ⟨w, hw⟩
  refine spec_bind (fromElem_spec _ _ rfl w) fun v hv => ?_
  refine spec_bind (fromElem_spec _ _ rfl d.len) fun o ho => ?_
  refine spec_mono (Parts.groups_spec d k g v o hd (by rw [eg, hn]) hk (by rw [hv, hw]; rfl) (by simpa using ho)) ?_
  rintro ⟨v, c⟩ ⟨h1, h2, h3, h4⟩
  have en : d.val.length / k.group.val = g.val := by rw [hn, Nat.mul_div_cancel_left _ h0, eg]
  refine ⟨⟨by rw [en, h1], by rw [voids, nats_length, en]; exact Parts.wide_of_bits h2⟩, ?_, fun x hx => ?_⟩
  · refine List.ext_getElem (by simp [cells, h3]) fun j a b => ?_
    have lj : j < d.val.length := by simpa [h3] using a
    have := h4 j lj
    rw [getElem!_pos c.val j (by omega), getElem!_pos d.val j lj] at this
    simp only [cells, List.getElem_mapIdx]
    split <;> simp_all only [if_true, if_false, nats, List.getElem_map]
  · obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem hx
    have := h4 j (by omega)
    rw [getElem!_pos c.val j lj] at this
    rw [this]
    split
    · positivity
    · rename_i hv
      have a := Parts.void_iff.2 hv j (Nat.mul_div_le ..) (Nat.lt_mul_div_succ _ h0)
      have b := Residue.red_get hd j
      exact Parts.cell_lt (by omega) hk

end Refine.SeedEngine.Batch.Proof
