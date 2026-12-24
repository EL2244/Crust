import Refine.SeedEngine.Proof.Short.Sums
/-! # Lagrange bases and inner products in the check ring modulo p -/
noncomputable section
namespace Refine.SeedEngine.Proof.Short26
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset Residue
open Refine.Mldsa (Gives read)

theorem inP_inv (x : Fs) : inP x⁻¹ = Ring.inverse (inP x) := by
  by_cases h : x = 0
  · simp [h, inP]
  · have e : inP x * inP x⁻¹ = 1 := by rw [← inP_mul, mul_inv_cancel₀ h, inP_one]
    have u : IsUnit (inP x) := IsUnit.of_mul_eq_one _ e
    calc inP x⁻¹ = Ring.inverse (inP x) * (inP x * inP x⁻¹) := by rw [← mul_assoc, Ring.inverse_mul_cancel _ u, one_mul]
      _ = _ := by rw [e, mul_one]
theorem inP_prod (s : Finset ℕ) (f : ℕ → Fs) : inP (∏ m ∈ s, f m) = ∏ m ∈ s, inP (f m) := map_prod _ _ _
theorem small_cast {i : Usize} (h : i.val < 15) : IsS (UScalar.cast .U32 i) (i.val : Fs) :=
  isS_of_val (by rw [UScalar.cast_val_eq]; simp; omega) (by omega)

theorem basis_row_spec (n i : Usize) (a one : fp.P) (ha : RedS a.val) (h1 : IsP26 one 1) (hn : n.val ≤ 15) (hi : i.val < n.val) :
    fp.P.basis_loop0_loop0 { start := 0#usize, «end» := n } a i one 1#u32 ⦃ r =>
      IsP26 r.1 (∏ m ∈ (range n.val).erase i.val, (elP a - m)) ∧ IsS r.2 (∏ m ∈ (range n.val).erase i.val, ((i.val : Fs) - m)) ⦄ := by
  unfold fp.P.basis_loop0_loop0
  refine index_loop _ (fun k r => IsP26 r.1 (∏ m ∈ (range k).filter (· ≠ i.val), (elP a - m)) ∧
    IsS r.2 (∏ m ∈ (range k).filter (· ≠ i.val), ((i.val : Fs) - m))) _ _ _ _ (by simp)
    ⟨by simpa using h1, by simpa using isS_one⟩ ?_ ?_
  · rintro m it it' ⟨x, y⟩ hm e ⟨hx, hy⟩
    simp only [fp.P.basis_loop0_loop0.body, e, lift, bind_tc_ok]
    rw [prod_filter_succ, prod_filter_succ]
    have cm := small_cast (i := m) (by omega)
    change spec (ite _ _ _) _
    by_cases c : m.val ≠ i.val
    · rw [if_pos (by simpa using c), if_pos c, if_pos c]
      refine spec_bind (fp.P.embed_spec _ cm.1) fun f hf => spec_bind (fp.P.minus_spec a f ha hf.1) fun g hg =>
        spec_bind (fp.P.times_spec x g hx.1 hg.1) fun x' hx' => spec_bind (fp.sub_spec _ _ (small_cast (by omega)) cm) fun d hd =>
        spec_bind (fp.mul_spec _ _ hy hd) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_, hy'⟩
      rwa [hx.2, hg.2, hf.2, cm.2, inP_nat] at hx'
    · rw [if_neg (by simpa using c), if_neg c, if_neg c, mul_one, mul_one]
      exact (spec_ok _).2 ⟨_, rfl, hx, hy⟩
  · rintro it it' ⟨x, y⟩ e h
    simp only [fp.P.basis_loop0_loop0.body, e, bind_tc_ok]
    rw [filter_ne'] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem _root_.Refine.SeedEngine.Proof.fp.P.basis_spec (n : Usize) (a : fp.P) (ha : RedS a.val) (h : n.val ≤ 15) :
    fp.P.basis n a ⦃ r => RedPs r.val ∧ elsP r.val = (List.range n.val).map fun j => lag nodeP n.val j (elP a) ⦄ := by
  unfold fp.P.basis fp.P.basis_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.P) => RedPs r.val ∧ elsP r.val = (List.range k).map fun j => lag nodeP n.val j (elP a))
    _ _ _ _ (by simp) ⟨by simp [RedPs], by simp [elsP]⟩ ?_ ?_
  · rintro i it it' out hi e ⟨h1, h2⟩
    simp only [fp.P.basis_loop0.body, e, bind_tc_ok]
    refine spec_bind (fp.P.embed_spec _ isS_one.1) fun one h0 => ?_
    rw [isS_one.2, inP_one] at h0
    refine spec_bind (basis_row_spec n i a one ha h0 h hi) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hl : out.val.length = i.val := by simpa [elsP] using congrArg List.length h2
    refine spec_bind (fp.inverse_spec' y hy) fun z hz => spec_bind (fp.P.scale_spec x z hx.1 hz.1) fun f hf =>
      spec_bind (alloc.vec.Vec.push_spec out f (by have := usize_big; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ho]; intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact h1 g hg
      · rw [List.mem_singleton.1 hg]; exact hf.1
    · rw [ho, List.range_succ, List.map_append, ← h2, elsP, List.map_append, List.map_singleton, List.map_singleton, hf.2, hx.2,
        hz.2, ← prod_inv_distrib, inP_prod, ← prod_mul_distrib, lag]
      simp only [inP_inv, inP_sub, inP_nat, nodeP, elsP]
  · intro it it' out e h
    simp only [fp.P.basis_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem dot_wrap_spec (b : Slice fp.P) (right : Array fp.Padded 16#usize) (run here : Usize) (hb : RedPs b.val) (h : here.val ≤ 16)
    (hl : 16 * run.val + here.val ≤ b.val.length) : fp.P.dot_loop0_loop0 { start := 0#usize, «end» := here } b right run ⦃ r =>
      ∀ m < here.val, IsPadded r.val[m]! b.val[16 * run.val + m]! ⦄ := by
  unfold fp.P.dot_loop0_loop0
  refine spec_mono (fill_loop _ (fun m w => IsPadded w b.val[16 * run.val + m]!) _ _ right (by simp) h ?_ ?_)
    fun r hr m hm => hr.1 m (by simp) hm
  · intro i it it' x _ hi e _ _
    have := b.property
    simp only [fp.P.dot_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    refine spec_bind (slice_at_spec b k (by omega)) fun f ef => ?_
    refine spec_bind (fp.P.padded_spec f (ef ▸ redPs_get hb (by omega))) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨w, by rwa [ef, ek, ej] at hw, by rw [ey]⟩
  · intro it it' x e
    simp [fp.P.dot_loop0_loop0.body, e]
theorem dot_run_spec {B y} (a : Slice fp.P) (b : ℕ → fp.P) (right : Array fp.Padded 16#usize) (s : fp.Sum) (run here : Usize)
    (ha : RedPs a.val) (h : here.val ≤ 16) (hl : 16 * run.val + here.val ≤ a.val.length) (hs : IsSumP s B y)
    (hr : ∀ m < here.val, IsPadded right.val[m]! (b (16 * run.val + m))) (hB : B + 16 * (26 * 2 ^ 20) < 2 ^ 32) :
    fp.P.dot_loop0_loop1 { start := 0#usize, «end» := here } a s right run ⦃ r => IsSumP r (B + 16 * (26 * 2 ^ 20))
      (y + ∑ m ∈ range here.val, elP a.val[16 * run.val + m]! * elP (b (16 * run.val + m))) ⦄ := by
  unfold fp.P.dot_loop0_loop1
  refine index_loop _ (fun k t => IsSumP t (B + k * (26 * 2 ^ 20))
    (y + ∑ m ∈ range k, elP a.val[16 * run.val + m]! * elP (b (16 * run.val + m)))) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro i it it' t hi e ht
    have := a.property
    simp only [fp.P.dot_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    refine spec_bind (slice_at_spec a k (by omega)) fun f ef => spec_bind (at_spec right i (by show _ < 16; omega)) fun w ew =>
      spec_bind (fp.Sum.add_product_spec t f w ht (ef ▸ redPs_get ha (by omega)) (ew ▸ hr _ hi) (by omega)) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ef, ek, ej] at hr
    rw [sum_range_succ, ← add_assoc, add_mul, one_mul, ← add_assoc]; exact hr
  · intro it it' t e ht
    simp only [fp.P.dot_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.mono (by omega)⟩
/-- After k runs of sixteen, the reduced part and the open sum hold the first 16 k products. -/
def Runs (a b : Slice fp.P) (k : ℕ) (r : fp.P × fp.Sum × Array fp.Padded 16#usize) : Prop :=
  ∃ y z, IsP26 r.1 y ∧ IsSumP r.2.1 (k % 8 * (16 * (26 * 2 ^ 20))) z ∧
    y + z = ∑ m ∈ range (min (16 * k) a.val.length), elP a.val[m]! * elP b.val[m]!
theorem dot_runs_spec (a b : Slice fp.P) (n : Usize) (right : Array fp.Padded 16#usize) (s : fp.Sum) (ha : RedPs a.val) (hb : RedPs b.val)
    (h : a.val.length = b.val.length) (hn : n.val = (a.val.length + 15) / 16) (hs : IsSumP s 0 0) :
    fp.P.dot_loop0 { start := 0#usize, «end» := n } a b fp.P.ZERO s right ⦃ Runs a b n.val ⦄ := by
  unfold fp.P.dot_loop0
  refine index_loop _ (Runs a b) _ _ _ _ (by simp) ⟨0, 0, isP26_zero, by simpa using hs, by simp⟩ ?_ ?_
  · rintro run it it' ⟨out, s, right⟩ hr e ⟨y, z, hy, hz, sum⟩
    have := a.property
    have la : a.len.val = a.val.length := by simp
    simp only [fp.P.dot_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have hh : (if i2 < 16#usize then do let i4 ← 16#usize * run; a.len - i4 else ok 16#usize) ⦃ r =>
        r.val = min (a.val.length - 16 * run.val) 16 ⦄ := by
      split <;> rename_i c
      · have c : i2.val < 16 := c
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        omega
      · have c : ¬ i2.val < 16 := c
        refine (spec_ok _).2 ?_
        show 16 = _
        omega
    refine spec_bind hh fun here eh => spec_bind (dot_wrap_spec b right run here hb (by omega) (by omega)) fun right' hw =>
      spec_bind (dot_run_spec a (b.val[·]!) right' s run here ha (by omega) (by omega) hz hw (by omega)) fun s' hs' => ?_
    have sum' : y + (z + ∑ m ∈ range here.val, elP a.val[16 * run.val + m]! * elP b.val[16 * run.val + m]!) =
        ∑ m ∈ range (min (16 * (run.val + 1)) a.val.length), elP a.val[m]! * elP b.val[m]! := by
      rw [← add_assoc, sum, show min (16 * run.val) a.val.length = 16 * run.val by omega,
        show min (16 * (run.val + 1)) a.val.length = 16 * run.val + here.val by omega, sum_range_add]
    have terms : fp.TERMS.val = 128 := by unfold fp.TERMS; rfl
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e4 : i4.val = 8 := by rw [e4, terms]
    step as ⟨i5, e5⟩
    rw [e4, e3] at e5
    split <;> rename_i c
    · refine spec_bind (fp.Sum.reduce_spec s' hs') fun f hf => spec_bind (fp.P.plus_spec out f hy.1 hf.1) fun o ho =>
        spec_bind fp.Sum.default_spec fun t ht => (spec_ok _).2 ⟨_, rfl, _, _, ho, ht.mono (Nat.zero_le _), ?_⟩
      rw [add_zero, hy.2, hf.2, sum']
    · have c : i5.val ≠ 0 := fun h => c (UScalar.eq_of_val_eq (by simpa using h))
      exact (spec_ok _).2 ⟨_, rfl, _, _, hy, hs'.mono (by omega), sum'⟩
  · rintro it it' ⟨out, s, right⟩ e h
    simp only [fp.P.dot_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem wipe_padded (s : Slice fp.Padded) :
    Slice.Insts.ZeroizeZeroize.zeroize fp.Padded.Insts.ZeroizeDefaultIsZeroes s ⦃ _ => True ⦄ := by
  have each : ∀ l : List fp.Padded,
      ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize fp.Padded.Insts.ZeroizeDefaultIsZeroes) l = ok m := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨⟨_ :: m.val, by simp [m.property]⟩, by
        simp only [zeroize.each, hm, zeroize.Zeroize.Blanket.zeroize, fp.Padded.Insts.CoreDefaultDefault.default, bind_tc_ok]; rfl⟩
  obtain ⟨m, hm⟩ := each s.val
  simp [Slice.Insts.ZeroizeZeroize.zeroize, hm]
theorem _root_.Refine.SeedEngine.Proof.fp.P.dot_spec
    (x y : Slice fp.P) (hx : RedPs x.val) (hy : RedPs y.val) (h : x.val.length = y.val.length) :
    fp.P.dot x y ⦃ r => IsP26 r (dot (elsP x.val) (elsP y.val)) ⦄ := by
  unfold fp.P.dot
  have la : x.len.val = x.val.length := by simp
  refine spec_bind fp.Sum.default_spec fun s hs => spec_bind fp.Padded.default_spec fun w _ => ?_
  step as ⟨n, en⟩
  have en : n.val = (x.val.length + 15) / 16 := by rw [en, la]; rfl
  refine spec_bind (dot_runs_spec x y n _ s hx hy h en hs) ?_
  rintro ⟨out, t, right⟩ ⟨u, v, hu, hv, sum⟩
  have hh : (if x.len < 16#usize then ok x.len else ok 16#usize) ⦃ (r : Usize) => r.val ≤ 16 ⦄ := by
    split <;> rename_i c
    · exact (spec_ok _).2 (le_of_lt c)
    · exact (spec_ok _).2 le_rfl
  refine spec_bind hh fun k hk => ?_
  have hm : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice fp.Padded))
      right { «end» := k } ⦃ _ => True ⦄ := by
    unfold core.array.Array.index_mut
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ _ (by simpa using hk)) ?_
    rintro ⟨a, b⟩ -
    exact (spec_ok _).2 trivial
  refine spec_bind hm ?_
  rintro ⟨p, _⟩ -
  refine spec_bind (wipe_padded p) fun _ _ => spec_bind (fp.Sum.reduce_spec t hv) fun f hf =>
    spec_mono (fp.P.plus_spec out f hu.1 hf.1) fun r hr => ?_
  rw [hu.2, hf.2, sum, show min (16 * n.val) x.val.length = x.val.length by omega] at hr
  rw [dot_eq _ _ (n := x.val.length) (by simp [elsP, h]), sum_congr rfl (g := fun m => elP x.val[m]! * elP y.val[m]!)]
  · exact hr
  · intro m hm
    have hm := mem_range.1 hm
    have hm' : m < y.val.length := by omega
    simp [elsP, hm, hm']

end Refine.SeedEngine.Proof.Short26
