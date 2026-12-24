import Refine.LargeEngine.Proof.Laws.Words
/-! # Sums and products modulo 2^64 -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnWide
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine OnWords
open base.Wide.Insts.Large_engineBaseBaseU64

theorem plus (a b : U64) : ((core.num.U64.wrapping_add a b).val : ZMod (size .Wide)) = a.val + b.val := mod_add wide.size a b
theorem times (a b : U64) : ((core.num.U64.wrapping_mul a b).val : ZMod (size .Wide)) = a.val * b.val := mod_mul wide.size a b
theorem word_of {a : U64} {s : ℤ} (h : IsScalar .Wide a s) : (a.val : ZMod (size .Wide)) = s := by
  rw [← scalar_see h]; simp [scalar]

theorem add_scaled_spec (out x : Slice U64) (a s) (h : out.val.length ≤ x.val.length) (ha : IsScalar .Wide a s) :
    add_scaled out x a ⦃ r => Became .Wide out.val r.val fun i => see .Wide out.val i + s * see .Wide x.val i ⦄ := by
  unfold add_scaled add_scaled_loop
  step as ⟨x1, h1, h2⟩
  refine wide.all_loop _ out _ (fun i => s * see .Wide x.val i) (by simp) ?_ ?_
  · intro i it it' y hi e hy
    simp only [add_scaled_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, times, wide.got hu, wide.got hv, word_of ha, h1, wide.start _ hi, mul_comm]
  · intro it it' y e
    simp [add_scaled_loop.body, e]
theorem add_product_spec (out x y : Slice U64) (h : out.val.length ≤ x.val.length) (h' : out.val.length ≤ y.val.length) :
    add_product out x y ⦃ r => Became .Wide out.val r.val fun i => see .Wide out.val i + see .Wide x.val i * see .Wide y.val i ⦄ := by
  unfold add_product add_product_loop
  step as ⟨x1, h1, h2⟩
  step as ⟨y1, h3, h4⟩
  refine wide.all_loop _ out _ (fun i => see .Wide x.val i * see .Wide y.val i) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    simp only [add_product_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, times, wide.got hu, wide.got hv, wide.got hw, h1, h3, wide.start _ hi, wide.start _ hi]
  · intro it it' y e
    simp [add_product_loop.body, e]
theorem add_lanes_spec (out x : Slice U64) (a b len : Usize) (ha : a.val + len.val ≤ out.val.length) (hb : b.val + len.val ≤ x.val.length) :
    add_lanes out a x b len ⦃ r => Became .Wide out.val r.val fun i =>
      see .Wide out.val i + if a.val ≤ i ∧ i < a.val + len.val then see .Wide x.val (b.val + (i - a.val)) else 0 ⦄ := by
  unfold add_lanes add_lanes_loop
  have := out.property
  have := x.property
  step as ⟨a1, ha1⟩
  step as ⟨o1, back, h1, h2, h3⟩
  step as ⟨b1, hb1⟩
  step as ⟨x1, h4, h5⟩
  have h2 : o1.val.length = len.val := by scalar_tac
  have h5 : x1.val.length = len.val := by scalar_tac
  apply spec_bind (wide.all_loop _ o1 _ (fun i => see .Wide x.val (b.val + i)) h2.symm ?_ ?_)
  · intro r hr
    refine (spec_ok _).2 (wide.became (by simp [h3]) fun j hj => ?_)
    rw [h3, Slice.setSlice!_val, wide.see_eq, num_back _ _ _ _ (by rw [hr.1]; omega), hr.1, h2]
    split
    · rw [← wide.see_eq, hr.2.2 _ (by rw [wide.per]; omega)]
      dsimp only
      rw [h1, wide.slice _ (by omega), show a.val + (j - a.val) = j by omega]
    · rw [← wide.see_eq, add_zero]
  · intro i it it' o hi e ho
    simp only [add_lanes_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, wide.got hu, wide.got hv, h4, wide.slice _ (by omega)]
  · intro it it' y e
    simp [add_lanes_loop.body, e]
theorem fill_spec (out : Slice U64) (count : Usize) (v s) (h : out.val.length = count.val) (hv : IsScalar .Wide v s) :
    fill out count v ⦃ r => Plane .Wide count.val r.val fun _ => s ⦄ := by
  unfold fill
  step as ⟨o1, back, h1, h2, h3⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU64 o1 _ ((spec_ok _).2 rfl) as ⟨o2, h4, h5⟩
  refine wide.plane (by rw [h3, List.length_setSlice!, h]) fun i hi => ?_
  have : o2.val.length = count.val := h4.trans h2
  rw [h3, wide.see_eq, num_back _ _ _ _ (by omega), if_pos (by omega), h5, num_replicate _ _ (by omega), word_of hv]
theorem get_spec (x : Slice U64) (i : Usize) (h : i.val < x.val.length) : base.Wide.Insts.Large_engineBaseBaseU64.get x i ⦃ r => r.val = lane .Wide x.val i.val % 2 ^ 64 ⦄ := by
  unfold base.Wide.Insts.Large_engineBaseBaseU64.get
  step as ⟨u, hu⟩
  rw [wide.lane, ← num_get hu]
  exact (Nat.mod_eq_of_lt u.hBounds).symm
theorem put_spec (x : Slice U64) (i : Usize) (v : U64) (h : i.val < x.val.length) : put x i v ⦃ r =>
    Became .Wide x.val r.val fun j => see .Wide x.val j + if j = i.val then (v.val : ZMod (size .Wide)) else 0 ⦄ := by
  unfold put
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨z, hz⟩
  rw [hz]
  exact wide.put h (by rw [plus, wide.got hu])

/-! ## Two rows of a matrix on a block -/
abbrev Sums := Array U64 8#usize × Array U64 8#usize
def both (p : Sums) := (see .Wide p.1.val, see .Wide p.2.val)
theorem block_spec (a b : Array U64 8#usize) (s t : U64) (x : Array U64 8#usize) :
    base.wide_rows_loop0_loop0 ⟨0#usize, 8#usize⟩ a b s t x ⦃ r => both r = both (a, b) + ∑ i ∈ range 8,
      ((Pi.single i (see .Wide x.val i * s.val) : ℕ → _), (Pi.single i (see .Wide x.val i * t.val) : ℕ → _)) ⦄ := by
  unfold base.wide_rows_loop0_loop0
  refine spec_mono (sum_loop _ both (fun _ => True) _ 8#usize (a, b) trivial ?_ ?_) fun _ h => h.2
  · rintro i it it' ⟨u, w⟩ hi e -
    simp only [base.wide_rows_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨u1, h1⟩
    step as ⟨x1, h2⟩
    step as ⟨u', h3⟩
    step as ⟨w1, h4⟩
    step as ⟨x2, h5⟩
    step as ⟨w', h6⟩
    refine ⟨_, rfl, ?_⟩
    simp only [both, h3, h6, Array.set_val_eq, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨wide.set (by simpa using hi) (by rw [plus, times, wide.got h1, wide.got h2]),
      wide.set (by simpa using hi) (by rw [plus, times, wide.got h4, wide.got h5])⟩
  · rintro it it' ⟨u, w⟩ e
    simp [base.wide_rows_loop0_loop0.body, e]
theorem sums_spec (x : Slice (Array U64 8#usize)) (a b : Slice U64) (f g) (n : Usize) (hx : x.val.length = n.val) (ha : a.val.length = n.val)
    (hb : b.val.length = n.val) (hf : IsRow .Wide a.val f) (hg : IsRow .Wide b.val g) (y : ℕ → ZMod (size .Wide))
    (hy : ∀ c (hc : c < x.val.length), ∀ i < 8, see .Wide x.val[c].val i = y (c * 8 + i)) :
    base.wide_rows_loop0 ⟨0#usize, n⟩ x (.repeat 8#usize 0#u64) (.repeat 8#usize 0#u64) a b ⦃ u w => ∀ i < 8,
      see .Wide u.val i = ∑ c ∈ range n.val, f c * y (c * 8 + i) ∧ see .Wide w.val i = ∑ c ∈ range n.val, g c * y (c * 8 + i) ⦄ := by
  unfold base.wide_rows_loop0
  refine spec_mono (sum_loop _ both (fun _ => True) (fun c => ∑ i ∈ range 8,
    ((Pi.single i (f c * y (c * 8 + i)) : ℕ → _), (Pi.single i (g c * y (c * 8 + i)) : ℕ → _))) n _ trivial ?_ ?_) ?_
  · rintro c it it' ⟨u, w⟩ hc e -
    simp only [base.wide_rows_loop0.body, e, bind_tc_ok]
    step as ⟨s, h1⟩
    step as ⟨t, h2⟩
    step as ⟨z, h3⟩
    step with block_spec as ⟨u', w', h4⟩
    refine ⟨_, rfl, h4.trans (congrArg _ (sum_congr rfl fun i hi => ?_))⟩
    rw [h3, hy _ _ i (mem_range.1 hi), h1, h2, word_of (hf _ _), word_of (hg _ _), mul_comm (y _), mul_comm (y _)]
  · rintro it it' ⟨u, w⟩ e
    simp [base.wide_rows_loop0.body, e]
  · rintro ⟨u, w⟩ ⟨-, h⟩ i hi
    have z : see .Wide (Array.repeat 8#usize 0#u64).val = 0 := by rw [Array.repeat_val]; exact wide.zeros _ rfl
    simp only [both, z, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, zero_add] at h
    rw [h.1, h.2, Finset.sum_apply, Finset.sum_apply]
    exact ⟨sum_congr rfl fun c _ => first_sum _ hi, sum_congr rfl fun c _ => first_sum _ hi⟩
theorem last_spec (out : Slice U64) (a b : Array U64 8#usize) (h : out.val.length = 2 * 8) :
    base.wide_rows_loop1 ⟨0#usize, 8#usize⟩ out a b ⦃ r => Became .Wide out.val r.val fun i =>
      see .Wide out.val i + if i < 8 then see .Wide a.val (i % 8) else see .Wide b.val (i % 8) ⦄ := by
  unfold base.wide_rows_loop1
  refine spec_mono (sum_loop _ (fun x => see .Wide x.val) (fun x => x.val.length = 2 * 8)
    (fun i => Pi.single i (see .Wide a.val i) + Pi.single (8 + i) (see .Wide b.val i)) 8#usize out h ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [base.wide_rows_loop1.body, e, bind_tc_ok, lift]
    step as ⟨u, h1⟩
    step as ⟨v, h2⟩
    step as ⟨o1, h3⟩
    have ho1 : o1.val.length = 2 * 8 := by simp [h3, ho]
    step as ⟨j, h4⟩
    step as ⟨u', h5⟩
    step as ⟨v', h6⟩
    step as ⟨j', h7⟩
    step as ⟨o2, h8⟩
    refine ⟨_, rfl, by simp [h8, ho1], ?_⟩
    rw [h8, Slice.set_val_eq, h7, wide.set (by scalar_tac) (by rw [plus, wide.got h5, wide.got h6, h4]), h3, Slice.set_val_eq,
      wide.set (by scalar_tac) (by rw [plus, wide.got h1, wide.got h2]), add_assoc]
  · intro it it' o e
    simp [base.wide_rows_loop1.body, e]
  · rintro r ⟨h1, h2⟩
    exact wide.became (h1.trans h.symm) fun j hj => by rw [h2, Pi.add_apply]; exact congrArg _ (two_sum _ _ (h ▸ hj))
theorem add_rows_spec (out x : Slice U64) (a b : Slice U64) (f g cols) (ho : out.val.length = 2 * 8)
    (hx : x.val.length = cols * 8) (ha : a.val.length = cols) (hb : b.val.length = cols) (hf : IsRow .Wide a.val f) (hg : IsRow .Wide b.val g) :
    add_rows out (a, b) x ⦃ r => Became .Wide out.val r.val fun i => see .Wide out.val i +
      ∑ c ∈ range cols, ((if i < 8 then f c else g c : ℤ) : ZMod (size .Wide)) * see .Wide x.val (c * 8 + i % 8) ⦄ := by
  unfold add_rows base.wide_rows
  dsimp only
  step with chunks 8#usize (by simp) x cols hx as ⟨s, t, h1, h2⟩
  step as ⟨a1, h3, h4⟩
  step as ⟨b1, h5, h6⟩
  have e1 : a1.val = a.val := by rw [h3]; simp [List.slice, h1, ha]
  have e2 : b1.val = b.val := by rw [h5]; simp [List.slice, h1, hb]
  step with sums_spec s a1 b1 f g s.len (by simp) h4 h6 (e1 ▸ hf) (e2 ▸ hg) (see .Wide x.val)
    (fun c hc i hi => by rw [wide.see_eq, wide.see_eq, h2 c hc i hi]) as ⟨u, w, h7⟩
  refine spec_mono (last_spec out u w ho) fun r hr => wide.became hr.1 fun i hi => (hr.2.2 i (by simpa [per] using hi)).trans ?_
  have := h7 (i % 8) (Nat.mod_lt _ (by norm_num))
  rw [Slice.len_val, Slice.length, h1] at this
  dsimp only
  split <;> simp only [this]

end Refine.LargeEngine.Proof.OnWide
