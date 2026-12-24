import Refine.LargeEngine.Proof.Laws.Words
/-! # Sums and products modulo 2^32 -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnSmall
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine OnWords
open base.Small.Insts.Large_engineBaseBaseU32

theorem plus (a b : U32) : ((core.num.U32.wrapping_add a b).val : ZMod (size .Small)) = a.val + b.val := mod_add small.size a b
theorem times (a b : U32) : ((core.num.U32.wrapping_mul a b).val : ZMod (size .Small)) = a.val * b.val := mod_mul small.size a b
theorem word_of {a : U64} {s : ℤ} (h : IsScalar .Small a s) : ((UScalar.cast .U32 a).val : ZMod (size .Small)) = s := by
  rw [mod_narrow small.size, ← scalar_see h]; simp [scalar]

theorem add_scaled_spec (out x : Slice U32) (a s) (h : out.val.length ≤ x.val.length) (ha : IsScalar .Small a s) :
    add_scaled out x a ⦃ r => Became .Small out.val r.val fun i => see .Small out.val i + s * see .Small x.val i ⦄ := by
  unfold add_scaled add_scaled_loop
  step as ⟨x1, h1, h2⟩
  refine small.all_loop _ out _ (fun i => s * see .Small x.val i) (by simp) ?_ ?_
  · intro i it it' y hi e hy
    simp only [add_scaled_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, times, small.got hu, small.got hv, word_of ha, h1, small.start _ hi, mul_comm]
  · intro it it' y e
    simp [add_scaled_loop.body, e]
theorem add_product_spec (out x y : Slice U32) (h : out.val.length ≤ x.val.length) (h' : out.val.length ≤ y.val.length) :
    add_product out x y ⦃ r => Became .Small out.val r.val fun i => see .Small out.val i + see .Small x.val i * see .Small y.val i ⦄ := by
  unfold add_product add_product_loop
  step as ⟨x1, h1, h2⟩
  step as ⟨y1, h3, h4⟩
  refine small.all_loop _ out _ (fun i => see .Small x.val i * see .Small y.val i) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    simp only [add_product_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, times, small.got hu, small.got hv, small.got hw, h1, h3, small.start _ hi, small.start _ hi]
  · intro it it' y e
    simp [add_product_loop.body, e]
theorem add_lanes_spec (out x : Slice U32) (a b len : Usize) (ha : a.val + len.val ≤ out.val.length) (hb : b.val + len.val ≤ x.val.length) :
    add_lanes out a x b len ⦃ r => Became .Small out.val r.val fun i =>
      see .Small out.val i + if a.val ≤ i ∧ i < a.val + len.val then see .Small x.val (b.val + (i - a.val)) else 0 ⦄ := by
  unfold add_lanes add_lanes_loop
  have := out.property
  have := x.property
  step as ⟨a1, ha1⟩
  step as ⟨o1, back, h1, h2, h3⟩
  step as ⟨b1, hb1⟩
  step as ⟨x1, h4, h5⟩
  have h2 : o1.val.length = len.val := by scalar_tac
  have h5 : x1.val.length = len.val := by scalar_tac
  apply spec_bind (small.all_loop _ o1 _ (fun i => see .Small x.val (b.val + i)) h2.symm ?_ ?_)
  · intro r hr
    refine (spec_ok _).2 (small.became (by simp [h3]) fun j hj => ?_)
    rw [h3, Slice.setSlice!_val, small.see_eq, num_back _ _ _ _ (by rw [hr.1]; omega), hr.1, h2]
    split
    · rw [← small.see_eq, hr.2.2 _ (by rw [small.per]; omega)]
      dsimp only
      rw [h1, small.slice _ (by omega), show a.val + (j - a.val) = j by omega]
    · rw [← small.see_eq, add_zero]
  · intro i it it' o hi e ho
    simp only [add_lanes_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, small.got hu, small.got hv, h4, small.slice _ (by omega)]
  · intro it it' y e
    simp [add_lanes_loop.body, e]
theorem fill_spec (out : Slice U32) (count : Usize) (v s) (h : out.val.length = count.val) (hv : IsScalar .Small v s) :
    fill out count v ⦃ r => Plane .Small count.val r.val fun _ => s ⦄ := by
  unfold fill
  step as ⟨o1, back, h1, h2, h3⟩
  simp only [lift, bind_tc_ok]
  step with core.slice.Slice.fill.spec core.clone.CloneU32 o1 _ ((spec_ok _).2 rfl) as ⟨o2, h4, h5⟩
  refine small.plane (by rw [h3, List.length_setSlice!, h]) fun i hi => ?_
  have : o2.val.length = count.val := h4.trans h2
  rw [h3, small.see_eq, num_back _ _ _ _ (by omega), if_pos (by omega), h5, num_replicate _ _ (by omega), word_of hv]
theorem get_spec (x : Slice U32) (i : Usize) (h : i.val < x.val.length) : base.Small.Insts.Large_engineBaseBaseU32.get x i ⦃ r => r.val = lane .Small x.val i.val % 2 ^ 64 ⦄ := by
  unfold base.Small.Insts.Large_engineBaseBaseU32.get
  step as ⟨u, hu⟩
  rw [small.lane, ← num_get hu, UScalar.cast_val_eq]; rfl
theorem put_spec (x : Slice U32) (i : Usize) (v : U64) (h : i.val < x.val.length) : put x i v ⦃ r =>
    Became .Small x.val r.val fun j => see .Small x.val j + if j = i.val then (v.val : ZMod (size .Small)) else 0 ⦄ := by
  unfold put
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨z, hz⟩
  rw [hz]
  exact small.put h (by rw [plus, small.got hu, mod_narrow small.size])

/-! ## Two rows of a matrix on a block -/
abbrev Sums := Array U32 32#usize × Array U32 32#usize
def both (p : Sums) := (see .Small p.1.val, see .Small p.2.val)
theorem block_spec (a b : Array U32 32#usize) (s t : U32) (x : Array U32 32#usize) :
    base.small_rows_loop0_loop0 ⟨0#usize, 32#usize⟩ a b s t x ⦃ r => both r = both (a, b) + ∑ i ∈ range 32,
      ((Pi.single i (see .Small x.val i * s.val) : ℕ → _), (Pi.single i (see .Small x.val i * t.val) : ℕ → _)) ⦄ := by
  unfold base.small_rows_loop0_loop0
  refine spec_mono (sum_loop _ both (fun _ => True) _ 32#usize (a, b) trivial ?_ ?_) fun _ h => h.2
  · rintro i it it' ⟨u, w⟩ hi e -
    simp only [base.small_rows_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨u1, h1⟩
    step as ⟨x1, h2⟩
    step as ⟨u', h3⟩
    step as ⟨w1, h4⟩
    step as ⟨x2, h5⟩
    step as ⟨w', h6⟩
    refine ⟨_, rfl, ?_⟩
    simp only [both, h3, h6, Array.set_val_eq, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨small.set (by simpa using hi) (by rw [plus, times, small.got h1, small.got h2]),
      small.set (by simpa using hi) (by rw [plus, times, small.got h4, small.got h5])⟩
  · rintro it it' ⟨u, w⟩ e
    simp [base.small_rows_loop0_loop0.body, e]
theorem sums_spec (x : Slice (Array U32 32#usize)) (a b : Slice U64) (f g) (n : Usize) (hx : x.val.length = n.val) (ha : a.val.length = n.val)
    (hb : b.val.length = n.val) (hf : IsRow .Small a.val f) (hg : IsRow .Small b.val g) (y : ℕ → ZMod (size .Small))
    (hy : ∀ c (hc : c < x.val.length), ∀ i < 32, see .Small x.val[c].val i = y (c * 32 + i)) :
    base.small_rows_loop0 ⟨0#usize, n⟩ x (.repeat 32#usize 0#u32) (.repeat 32#usize 0#u32) a b ⦃ u w => ∀ i < 32,
      see .Small u.val i = ∑ c ∈ range n.val, f c * y (c * 32 + i) ∧ see .Small w.val i = ∑ c ∈ range n.val, g c * y (c * 32 + i) ⦄ := by
  unfold base.small_rows_loop0
  refine spec_mono (sum_loop _ both (fun _ => True) (fun c => ∑ i ∈ range 32,
    ((Pi.single i (f c * y (c * 32 + i)) : ℕ → _), (Pi.single i (g c * y (c * 32 + i)) : ℕ → _))) n _ trivial ?_ ?_) ?_
  · rintro c it it' ⟨u, w⟩ hc e -
    simp only [base.small_rows_loop0.body, e, bind_tc_ok, lift]
    step as ⟨s, h1⟩
    step as ⟨t, h2⟩
    step as ⟨z, h3⟩
    step with block_spec as ⟨u', w', h4⟩
    refine ⟨_, rfl, h4.trans (congrArg _ (sum_congr rfl fun i hi => ?_))⟩
    rw [h3, hy _ _ i (mem_range.1 hi), h1, h2, word_of (hf _ _), word_of (hg _ _), mul_comm (y _), mul_comm (y _)]
  · rintro it it' ⟨u, w⟩ e
    simp [base.small_rows_loop0.body, e]
  · rintro ⟨u, w⟩ ⟨-, h⟩ i hi
    have z : see .Small (Array.repeat 32#usize 0#u32).val = 0 := by rw [Array.repeat_val]; exact small.zeros _ rfl
    simp only [both, z, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, zero_add] at h
    rw [h.1, h.2, Finset.sum_apply, Finset.sum_apply]
    exact ⟨sum_congr rfl fun c _ => first_sum _ hi, sum_congr rfl fun c _ => first_sum _ hi⟩
theorem last_spec (out : Slice U32) (a b : Array U32 32#usize) (h : out.val.length = 2 * 32) :
    base.small_rows_loop1 ⟨0#usize, 32#usize⟩ out a b ⦃ r => Became .Small out.val r.val fun i =>
      see .Small out.val i + if i < 32 then see .Small a.val (i % 32) else see .Small b.val (i % 32) ⦄ := by
  unfold base.small_rows_loop1
  refine spec_mono (sum_loop _ (fun x => see .Small x.val) (fun x => x.val.length = 2 * 32)
    (fun i => Pi.single i (see .Small a.val i) + Pi.single (32 + i) (see .Small b.val i)) 32#usize out h ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [base.small_rows_loop1.body, e, bind_tc_ok, lift]
    step as ⟨u, h1⟩
    step as ⟨v, h2⟩
    step as ⟨o1, h3⟩
    have ho1 : o1.val.length = 2 * 32 := by simp [h3, ho]
    step as ⟨j, h4⟩
    step as ⟨u', h5⟩
    step as ⟨v', h6⟩
    step as ⟨j', h7⟩
    step as ⟨o2, h8⟩
    refine ⟨_, rfl, by simp [h8, ho1], ?_⟩
    rw [h8, Slice.set_val_eq, h7, small.set (by scalar_tac) (by rw [plus, small.got h5, small.got h6, h4]), h3, Slice.set_val_eq,
      small.set (by scalar_tac) (by rw [plus, small.got h1, small.got h2]), add_assoc]
  · intro it it' o e
    simp [base.small_rows_loop1.body, e]
  · rintro r ⟨h1, h2⟩
    exact small.became (h1.trans h.symm) fun j hj => by rw [h2, Pi.add_apply]; exact congrArg _ (two_sum _ _ (h ▸ hj))
theorem add_rows_spec (out x : Slice U32) (a b : Slice U64) (f g cols) (ho : out.val.length = 2 * 32)
    (hx : x.val.length = cols * 32) (ha : a.val.length = cols) (hb : b.val.length = cols) (hf : IsRow .Small a.val f) (hg : IsRow .Small b.val g) :
    add_rows out (a, b) x ⦃ r => Became .Small out.val r.val fun i => see .Small out.val i +
      ∑ c ∈ range cols, ((if i < 32 then f c else g c : ℤ) : ZMod (size .Small)) * see .Small x.val (c * 32 + i % 32) ⦄ := by
  unfold add_rows base.small_rows
  dsimp only
  step with chunks 32#usize (by simp) x cols hx as ⟨s, t, h1, h2⟩
  step as ⟨a1, h3, h4⟩
  step as ⟨b1, h5, h6⟩
  have e1 : a1.val = a.val := by rw [h3]; simp [List.slice, h1, ha]
  have e2 : b1.val = b.val := by rw [h5]; simp [List.slice, h1, hb]
  step with sums_spec s a1 b1 f g s.len (by simp) h4 h6 (e1 ▸ hf) (e2 ▸ hg) (see .Small x.val)
    (fun c hc i hi => by rw [small.see_eq, small.see_eq, h2 c hc i hi]) as ⟨u, w, h7⟩
  refine spec_mono (last_spec out u w ho) fun r hr => small.became hr.1 fun i hi => (hr.2.2 i (by simpa [per] using hi)).trans ?_
  have := h7 (i % 32) (Nat.mod_lt _ (by norm_num))
  rw [Slice.len_val, Slice.length, h1] at this
  dsimp only
  split <;> simp only [this]

end Refine.LargeEngine.Proof.OnSmall
