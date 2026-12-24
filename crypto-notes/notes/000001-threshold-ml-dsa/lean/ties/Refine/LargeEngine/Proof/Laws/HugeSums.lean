import Refine.LargeEngine.Proof.Laws.Words
/-! # Sums and products modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnHuge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine OnWords
open base.Huge.Insts.Large_engineBaseBaseU128

abbrev Z := ZMod (size .Huge)
theorem plus (a b : U128) : ((core.num.U128.wrapping_add a b).val : Z) = a.val + b.val := mod_add huge.size a b
theorem times (a b : U128) : ((core.num.U128.wrapping_mul a b).val : Z) = a.val * b.val := mod_mul huge.size a b
theorem signed_spec {a : U64} {s : ℤ} (h : IsScalar .Huge a s) : base.signed a ⦃ r => (r.val : Z) = s ⦄ := by
  unfold base.signed
  simp only [lift, bind_tc_ok, spec_ok]
  have := a.hBounds
  rw [← scalar_see h, IScalar.hcast_val_eq, UScalar.hcast_val_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
    ZMod.intCast_eq_intCast_iff]
  simp only [scalar, size, Int.bmod, Int.ModEq, IScalarTy.numBits, UScalarTy.numBits] at this ⊢
  split <;> split <;> omega
/-- A word moved up by 64 places. -/
theorem up {a : U64} {r : U128} (h : r.val = (UScalar.cast .U128 a).val <<< 64 % U128.size) : (r.val : Z) = 2 ^ 64 * a.val := by
  rw [h, show U128.size = size .Huge by simp [U128.size, U128.numBits, size], ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul,
    mod_narrow huge.size, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
theorem above_eq (n : ℕ) : (above .Huge n : Z) = 2 ^ 64 * n := by
  simp only [above, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
theorem up_mod (n : ℕ) : (2 ^ 64 * (n % 2 ^ 64 : ℕ) : Z) = 2 ^ 64 * n := by
  have : ((2 ^ 64 * (n % 2 ^ 64) : ℕ) : Z) = (2 ^ 64 * n : ℕ) := by
    rw [← Nat.mul_mod_mul_left]; exact ZMod.natCast_mod _ (size .Huge)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
theorem up_step (s : U64) (x : U128) (a : U64) : (2 ^ 64 * (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 x) a)).val : Z) =
    2 ^ 64 * s.val + 2 ^ 64 * a.val * x.val := by
  show (2 ^ 64 * (UScalar.wrapping_add s (UScalar.wrapping_mul _ a)).val : Z) = _
  rw [UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq, UScalar.cast_val_eq, Scalar.size_eq]
  show (2 ^ 64 * ((s.val + x.val % 2 ^ 64 * a.val % 2 ^ 64) % 2 ^ 64 : ℕ) : Z) = _
  rw [up_mod, Nat.cast_add, mul_add, up_mod, Nat.cast_mul, ← mul_assoc, up_mod]; ring

theorem add_scaled_spec (out x : Slice U128) (a s) (h : out.val.length ≤ x.val.length) (ha : IsScalar .Huge a s) :
    add_scaled out x a ⦃ r => Became .Huge out.val r.val fun i => see .Huge out.val i + s * see .Huge x.val i ⦄ := by
  unfold add_scaled add_scaled_loop
  refine huge.all_loop _ out _ (fun i => s * see .Huge x.val i) (by simp) ?_ ?_
  · intro i it it' y hi e hy
    simp only [add_scaled_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with signed_spec ha as ⟨t, ht⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, times, huge.got hu, huge.got hv, ht, mul_comm]
  · intro it it' y e
    simp [add_scaled_loop.body, e]
theorem add_product_spec (out x y : Slice U128) (h : out.val.length ≤ x.val.length) (h' : out.val.length ≤ y.val.length) :
    add_product out x y ⦃ r => Became .Huge out.val r.val fun i => see .Huge out.val i + see .Huge x.val i * see .Huge y.val i ⦄ := by
  unfold add_product add_product_loop
  refine huge.all_loop _ out _ (fun i => see .Huge x.val i * see .Huge y.val i) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    simp only [add_product_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    refine ⟨_, by rw [hz], ?_⟩
    rw [plus, times, huge.got hu, huge.got hv, huge.got hw]
  · intro it it' y e
    simp [add_product_loop.body, e]
theorem add_lanes_spec (out x : Slice U128) (a b len : Usize) (ha : a.val + len.val ≤ out.val.length) (hb : b.val + len.val ≤ x.val.length) :
    add_lanes out a x b len ⦃ r => Became .Huge out.val r.val fun i =>
      see .Huge out.val i + if a.val ≤ i ∧ i < a.val + len.val then see .Huge x.val (b.val + (i - a.val)) else 0 ⦄ := by
  unfold add_lanes add_lanes_loop
  have := out.property
  have := x.property
  refine huge.add_loop _ out a.val _ (fun i => see .Huge x.val (b.val + i)) ha ?_ ?_
  · intro i it it' o hi e ho
    simp only [add_lanes_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    step as ⟨j', hj'⟩
    step as ⟨z, hz⟩
    refine ⟨_, _, by rw [hz], hj', ?_⟩
    rw [plus, huge.got hu, huge.got hv, hj, hj', hk]
  · intro it it' y e
    simp [add_lanes_loop.body, e]
theorem fill_spec (out : Slice U128) (count : Usize) (v s) (h : out.val.length = count.val) (hv : IsScalar .Huge v s) :
    fill out count v ⦃ r => Plane .Huge count.val r.val fun _ => s ⦄ := by
  unfold fill
  step as ⟨o1, back, h1, h2, h3⟩
  step with signed_spec hv as ⟨t, ht⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU128 o1 _ ((spec_ok _).2 rfl) as ⟨o2, h4, h5⟩
  refine huge.plane (by rw [h3, List.length_setSlice!, h]) fun i hi => ?_
  have : o2.val.length = count.val := h4.trans h2
  rw [h3, huge.see_eq, num_back _ _ _ _ (by omega), if_pos (by omega), h5, num_replicate _ _ (by omega), ht]
theorem get_spec (x : Slice U128) (i : Usize) (h : i.val < x.val.length) :
    base.Huge.Insts.Large_engineBaseBaseU128.get x i ⦃ r => r.val = lane .Huge x.val i.val % 2 ^ 64 ⦄ := by
  unfold base.Huge.Insts.Large_engineBaseBaseU128.get
  step as ⟨u, hu⟩
  rw [huge.lane, ← num_get hu, UScalar.cast_val_eq]; rfl
theorem put_spec (x : Slice U128) (i : Usize) (v : U64) (h : i.val < x.val.length) : put x i v ⦃ r =>
    Became .Huge x.val r.val fun j => see .Huge x.val j + if j = i.val then (v.val : Z) else 0 ⦄ := by
  unfold put
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨z, hz⟩
  rw [hz]
  exact huge.put h (by rw [plus, huge.got hu, mod_narrow huge.size])
theorem high_spec (x : Slice U128) (i : Usize) (h : i.val < x.val.length) : high x i ⦃ r => r.val = lane .Huge x.val i.val / 2 ^ 64 ⦄ := by
  unfold high
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have : u.val < 2 ^ 128 := u.hBounds
  rw [huge.lane, ← num_get hu, UScalar.cast_val_eq, hv, Nat.shiftRight_eq_div_pow]
  show u.val / 2 ^ 64 % 2 ^ 64 = _
  omega
theorem put_high_spec (x : Slice U128) (i : Usize) (v : U64) (h : i.val < x.val.length) : put_high x i v ⦃ r =>
    Became .Huge x.val r.val fun j => see .Huge x.val j + if j = i.val then (above .Huge v.val : Z) else 0 ⦄ := by
  unfold put_high
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  step as ⟨z, hz⟩
  rw [hz]
  exact huge.put h (by rw [plus, huge.got hu, up hw, above_eq])

/-! ## Two rows of a matrix on a block -/
/-- What column c adds to the two halves of a block. -/
def column (x : Slice U128) (c : ℕ) (s t : Z) : ℕ → Z :=
  ∑ i ∈ range 4, ((Pi.single i (s * see .Huge x.val (c * 4 + i)) : ℕ → Z) + Pi.single (4 + i) (t * see .Huge x.val (c * 4 + i)))
theorem columns (x : Slice U128) (n : ℕ) (s t : ℕ → Z) {i : ℕ} (h : i < 2 * 4) : (∑ c ∈ range n, column x c (s c) (t c)) i =
    ∑ c ∈ range n, (if i < 4 then s c else t c) * see .Huge x.val (c * 4 + i % 4) := by
  rw [Finset.sum_apply]
  refine sum_congr rfl fun c _ => (two_sum _ _ h).trans ?_
  split <;> rfl
theorem block_spec (out x : Slice U128) (c : Usize) (s t : U128) (ho : out.val.length = 2 * 4) (hc : c.val * 4 + 4 ≤ x.val.length) :
    add_rows_loop0_loop0 ⟨0#usize, 4#usize⟩ out x c s t ⦃ r => r.val.length = 2 * 4 ∧
      see .Huge r.val = see .Huge out.val + column x c.val s.val t.val ⦄ := by
  unfold add_rows_loop0_loop0
  have := x.property
  refine sum_loop _ (fun o => see .Huge o.val) (fun o => o.val.length = 2 * 4) _ 4#usize out ho ?_ ?_
  · intro i it it' o hi e ho
    simp only [add_rows_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨u, h1⟩
    step as ⟨k, h2⟩
    step as ⟨k1, h3⟩
    step as ⟨v, h4⟩
    step as ⟨o1, h5⟩
    have ho1 : o1.val.length = 2 * 4 := by simp [h5, ho]
    step as ⟨j, h6⟩
    step as ⟨u', h7⟩
    step as ⟨m, h8⟩
    step as ⟨m1, h9⟩
    step as ⟨v', h10⟩
    step as ⟨j', h11⟩
    step as ⟨o2, h12⟩
    refine ⟨_, rfl, by simp [h12, ho1], ?_⟩
    rw [h12, Slice.set_val_eq, h11, huge.set (by scalar_tac) (by rw [plus, times, huge.got h7, huge.got h10, h6]), h5, Slice.set_val_eq,
      huge.set (by scalar_tac) (by rw [plus, times, huge.got h1, huge.got h4]), add_assoc, h3, h9, h2, h8, mul_comm 4, mul_comm (s.val : Z),
      mul_comm (t.val : Z)]
  · intro it it' o e
    simp [add_rows_loop0_loop0.body, e]
theorem add_rows_spec (out x : Slice U128) (a b : Slice U64) (f g cols) (ho : out.val.length = 2 * 4)
    (hx : x.val.length = cols * 4) (ha : a.val.length = cols) (hb : b.val.length = cols) (hf : IsRow .Huge a.val f) (hg : IsRow .Huge b.val g) :
    add_rows out (a, b) x ⦃ r => Became .Huge out.val r.val fun i => see .Huge out.val i +
      ∑ c ∈ range cols, ((if i < 4 then f c else g c : ℤ) : Z) * see .Huge x.val (c * 4 + i % 4) ⦄ := by
  unfold add_rows add_rows_loop0
  dsimp only
  step as ⟨n, hn⟩
  have hn : n.val = cols := by scalar_tac
  refine spec_mono (sum_loop _ (fun o => see .Huge o.val) (fun o => o.val.length = 2 * 4) (fun c => column x c (f c) (g c)) n out ho ?_ ?_) ?_
  · intro c it it' o hc e ho
    simp only [add_rows_loop0.body, e, bind_tc_ok]
    step as ⟨s, h1⟩
    step with signed_spec (h1 ▸ hf _ _) as ⟨s1, h2⟩
    step as ⟨t, h3⟩
    step with signed_spec (h3 ▸ hg _ _) as ⟨t1, h4⟩
    step with block_spec o x c s1 t1 ho (by omega) as ⟨r, h5, h6⟩
    exact ⟨_, rfl, h5, by rw [h6, h2, h4]⟩
  · intro it it' o e
    simp [add_rows_loop0.body, e]
  · rintro r ⟨h1, h2⟩
    refine huge.became (h1.trans ho.symm) fun i hi => ?_
    rw [h2, Pi.add_apply, columns _ _ _ _ (ho ▸ hi), hn]
    simp only [Int.cast_ite]

/-- Words of 64 bits, moved up by 64 places. -/
abbrev raised (l : List U64) : ℕ → Z := look (fun n => 2 ^ 64 * n) l
theorem high_block_spec (a b : Slice U64) (x : Slice U128) (sums : Array U64 8#usize) (c : Usize) (ha : c.val < a.val.length)
    (hb : c.val < b.val.length) (hc : c.val * 4 + 4 ≤ x.val.length) :
    add_high_loop0_loop0 ⟨0#usize, 4#usize⟩ a b x sums c ⦃ r =>
      raised r.val = raised sums.val + column x c.val (raised a.val c.val) (raised b.val c.val) ⦄ := by
  unfold add_high_loop0_loop0
  have := x.property
  refine spec_mono (sum_loop _ (fun o => raised o.val) (fun _ => True) _ 4#usize sums trivial ?_ ?_) fun _ h => h.2
  · intro i it it' o hi e _
    simp only [add_high_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨u, h1⟩
    step as ⟨k, h2⟩
    step as ⟨k1, h3⟩
    step as ⟨v, h4⟩
    step as ⟨s, hs⟩
    step as ⟨o1, h5⟩
    step as ⟨j, h6⟩
    step as ⟨u', h7⟩
    step as ⟨m, h8⟩
    step as ⟨m1, h9⟩
    step as ⟨v', h10⟩
    step as ⟨t, ht⟩
    step as ⟨j', h11⟩
    step as ⟨o2, h12⟩
    refine ⟨_, rfl, ?_⟩
    rw [h12, Array.set_val_eq, h11, raised, look_set _ (by scalar_tac) (by rw [up_step, num_get h7, huge.got h10, num_get ht, h6]; rfl), h5,
      Array.set_val_eq, look_set _ (by scalar_tac) (by rw [up_step, num_get h1, huge.got h4, num_get hs]; rfl), add_assoc, h3, h9, h2, h8,
      mul_comm 4]
    rfl
  · intro it it' o e
    simp [add_high_loop0_loop0.body, e]
theorem add_high_spec (out x : Slice U128) (a b : Slice U64) (cols) (ho : out.val.length = 2 * 4)
    (hx : x.val.length = cols * 4) (ha : a.val.length = cols) (hb : b.val.length = cols) :
    add_high out (a, b) x ⦃ r => Became .Huge out.val r.val fun i => see .Huge out.val i + ∑ c ∈ range cols,
      (above .Huge ((nats (if i < 4 then a.val else b.val)).getD c 0) : Z) * see .Huge x.val (c * 4 + i % 4) ⦄ := by
  unfold add_high add_high_loop0 add_high_loop1
  dsimp only
  step as ⟨n, hn⟩
  have hn : n.val = cols := by scalar_tac
  apply spec_bind (sum_loop _ (fun o => raised o.val) (fun _ => True) (fun c => column x c (raised a.val c) (raised b.val c)) n _ trivial ?_ ?_)
  · rintro sums ⟨-, h⟩
    refine spec_mono (huge.all_loop _ out 8#usize (raised sums.val) ho.symm ?_ ?_) fun r hr => huge.became hr.1 fun i hi => ?_
    · intro i it it' o hi e ho'
      simp only [add_high_loop1.body, e, bind_tc_ok, lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      refine ⟨_, by rw [hz], ?_⟩
      rw [plus, huge.got hu, up hw, num_get hv]; rfl
    · intro it it' o e
      simp [add_high_loop1.body, e]
    · refine (hr.2.2 i (by simpa [per] using hi)).trans (congrArg _ ?_)
      rw [h, Pi.add_apply, columns _ _ _ _ (ho ▸ hi), hn, raised, look, Array.repeat_val, num_replicate _ _ (by scalar_tac)]
      simp only [show (0#u64).val = 0 from rfl, Nat.cast_zero, mul_zero, zero_add]
      refine sum_congr rfl fun c _ => ?_
      rw [above_eq]
      split <;> rfl
  · intro c it it' o hc e _
    simp only [add_high_loop0.body, e, bind_tc_ok]
    step with high_block_spec a b x o c (by omega) (by omega) (by omega) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' o e
    simp [add_high_loop0.body, e]

end Refine.LargeEngine.Proof.OnHuge
