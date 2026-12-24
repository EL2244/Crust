import Refine.GraupelKeygen.Proof.ProjectionBase
/-! # src/projection.rs: the matrix times a vector -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Proj
@[step] theorem signed_spec (x : I64) (h : |x.val| < 2 ^ 60) : projection.signed x ⦃ y => Word y (x.val : Fp) ⦄ := by
  unfold projection.signed
  simp only [Std.lift, bind_tc_ok]
  step with p_val as ⟨p, hp⟩
  step as ⟨i2, h2⟩
  refine spec_mono (fp_reduce _) fun y hy => hy.congr ?_
  have e2 : i2.val = Moulin.P * 2 ^ 17 := by
    rw [h2, hp, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits, Moulin.P]
  have s64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have e : ((core.num.U64.wrapping_add (IScalar.hcast .U64 x) i2).val : ℤ) = x.val + Moulin.P * 2 ^ 17 := by
    rw [core.num.U64.wrapping_add_val_eq, IScalar.hcast_val_eq, e2, s64]
    rw [abs_lt] at h
    simp only [UScalarTy.numBits, Moulin.P]
    omega
  rw [← Int.cast_natCast, e]
  push_cast
  simp

section
variable {m : projection.Projection} {row : ℕ → Stream} (hm : MatrixIs m row)
theorem integers_row (x : Slice I128) (r : alloc.vec.Vec I16) (k n : ℕ) (hn : n ≤ 61440) (e : ℕ → ℤ) (hx : ints x.val = upTo n e)
    (he : ∀ i < n, |e i| < 2 ^ 100) (hr : ints r.val = upTo n (entryOf row k)) (b : Usize) (hb : b.val = n) :
    projection.Projection.of_integers_loop0_loop0 ⟨0#usize, b⟩ x r 0#i128 ⦃ s => s.val = ∑ i ∈ Finset.range n, entryOf row k i * e i ⦄ := by
  have l1 := len hx
  have l2 := len hr
  unfold projection.Projection.of_integers_loop0_loop0
  refine index_loop _ (fun j (s : I128) => s.val = ∑ i ∈ Finset.range j, entryOf row k i * e i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    unfold projection.Projection.of_integers_loop0_loop0.body
    simp only [en, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    have ea : a.val = entryOf row k i := ha ▸ get hr _
    have ec : c.val = e i := hc ▸ get hx _
    have t (j) (hj : j < n) : |entryOf row k j * e j| ≤ 2 ^ 100 := (term_bound ..).trans (he j hj).le
    have u := sum_bound (f := fun j => entryOf row k j * e j) (n := i + 1) fun j hj => t j (by omega)
    rw [core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_mul_val_eq, wide _ (by decide), ea, ec,
      bmod_small (k := 127) ((t i (by omega)).trans_lt (by norm_num)), hs, ← Finset.sum_range_succ (fun j => entryOf row k j * e j)]
    refine bmod_small (k := 127) (u.trans_lt ?_)
    have : ((i.val + 1 : ℕ) : ℤ) ≤ 61440 := by exact_mod_cast (by omega)
    nlinarith
  · intro it it' s en hs
    unfold projection.Projection.of_integers_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb ▸ hs⟩
theorem errors_row (x : Slice I16) (r : alloc.vec.Vec I16) (k : ℕ) (e : ℕ → ℤ) (hx : ints x.val = upTo 61440 e)
    (he : ∀ i, |e i| < 2 ^ 14) (hr : ints r.val = upTo 61440 (entryOf row k)) :
    projection.Projection.of_errors_loop0_loop0_loop0 ⟨0#usize, draws.places.MAIN⟩ r x 0#i32 ⦃ s =>
      s.val = ∑ i ∈ Finset.range 61440, entryOf row k i * e i ⦄ := by
  have l1 := len hx
  have l2 := len hr
  have := main_val
  unfold projection.Projection.of_errors_loop0_loop0_loop0
  refine index_loop _ (fun j (s : I32) => s.val = ∑ i ∈ Finset.range j, entryOf row k i * e i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    unfold projection.Projection.of_errors_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    have ea : a.val = entryOf row k i := ha ▸ get hr _
    have ec : c.val = e i := hc ▸ get hx _
    have t (j) : |entryOf row k j * e j| ≤ 2 ^ 14 := (term_bound ..).trans (he j).le
    have u := sum_bound (f := fun j => entryOf row k j * e j) (n := i + 1) fun j _ => t j
    rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, wide _ (by decide), wide _ (by decide), ea, ec,
      bmod_small (k := 31) ((t i).trans_lt (by norm_num)), hs, ← Finset.sum_range_succ (fun j => entryOf row k j * e j)]
    refine bmod_small (k := 31) (u.trans_lt ?_)
    have : ((i.val + 1 : ℕ) : ℤ) ≤ 61440 := by exact_mod_cast (by omega)
    nlinarith
  · intro it it' s en hs
    unfold projection.Projection.of_errors_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, this ▸ hs⟩
theorem values_row (x : Slice U64) (r : alloc.vec.Vec I16) (k n : ℕ) (hn : n ≤ 28672) (e : ℕ → Fp) (hx : nats x.val = upTo n fun i => (e i).val)
    (hr : ints r.val = upTo n (entryOf row k)) (b : Usize) (hb : b.val = n) :
    projection.Projection.of_values_loop0_loop0 ⟨0#usize, b⟩ x r 0#i64 ⦃ s =>
      s.val = ∑ i ∈ Finset.range n, entryOf row k i * (e i).val ∧ |s.val| < 2 ^ 60 ⦄ := by
  have l1 := len hx
  have l2 := len hr
  have t (j) : |entryOf row k j * (e j).val| ≤ 2 ^ 44 := (term_bound ..).trans (by
    have := (e j).val_lt; rw [Nat.abs_cast]; simp only [Moulin.P] at this; omega)
  have u (j) (hj : j ≤ n) : |∑ i ∈ Finset.range j, entryOf row k i * (e i).val| < 2 ^ 60 := by
    refine (sum_bound (f := fun j => entryOf row k j * (e j).val) fun j _ => t j).trans_lt ?_
    have : (j : ℤ) ≤ 28672 := by exact_mod_cast (by omega)
    nlinarith
  unfold projection.Projection.of_values_loop0_loop0
  refine index_loop _ (fun j (s : I64) => s.val = ∑ i ∈ Finset.range j, entryOf row k i * (e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    unfold projection.Projection.of_values_loop0_loop0.body
    simp only [en, bind_tc_ok, Std.lift, fp_value]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    have ea : a.val = entryOf row k i := ha ▸ get hr _
    have ec : c.val = (e i).val := hc ▸ get hx _
    have hc' : (UScalar.hcast .I64 c).val = (e i).val := by
      rw [UScalar.hcast_val_eq, ec]
      have := (e i).val_lt
      exact bmod_small (k := 63) (by rw [Nat.abs_cast]; simp only [Moulin.P] at this; omega)
    rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, wide _ (by decide), ea, hc',
      bmod_small (k := 63) ((t i).trans_lt (by norm_num)), hs, ← Finset.sum_range_succ (fun j => entryOf row k j * (e j).val)]
    exact bmod_small (k := 63) ((u _ (by omega)).trans (by norm_num))
  · intro it it' s en hs
    unfold projection.Projection.of_values_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb ▸ hs, hs ▸ u _ hb.le⟩
include hm
theorem of_integers_spec (x : Slice I128) (n : ℕ) (hn : n ≤ 61440) (e : ℕ → ℤ) (hx : ints x.val = upTo n e) (he : ∀ i < n, |e i| < 2 ^ 100) :
    projection.Projection.of_integers m x ⦃ v => ints v.val = upTo 512 fun k => ∑ i ∈ Finset.range n, entryOf row k i * e i ⦄ := by
  have l1 := len hx
  have := usize_big
  unfold projection.Projection.of_integers projection.Projection.of_integers_loop0
  rw [← projection_val]
  refine push_loop _ _ _ _ _ rfl ?_ fun it it' s en => by unfold projection.Projection.of_integers_loop0.body; simp [en]
  intro k it it' s hk en hs
  rw [projection_val] at hk
  unfold projection.Projection.of_integers_loop0.body
  simp only [en, bind_tc_ok]
  have hl : (Slice.len x).val = n := by simpa using l1
  refine spec_bind (row_spec hm k _ hk (by omega)) fun r hr => ?_
  refine spec_bind (integers_row x r k n hn e hx he (hl ▸ hr) _ hl) fun a ha => ?_
  step as ⟨o, ho⟩
  exact ⟨_, _, rfl, ho, ha⟩
theorem of_values_spec (x : Slice U64) (n : ℕ) (hn : n ≤ 28672) (e : ℕ → Fp) (hx : Holding x.val (upTo n e)) :
    projection.Projection.of_values m x ⦃ v => Holding v.val (upTo 512 fun k => ∑ i ∈ Finset.range n, (entryOf row k i : Fp) * e i) ⦄ := by
  have hx : nats x.val = upTo n fun i => (e i).val := by rw [hx]; simp [upTo]
  have l1 := len hx
  have := usize_big
  unfold projection.Projection.of_values projection.Projection.of_values_loop0
  refine spec_mono (push_loop (·.val) (fun k => (∑ i ∈ Finset.range n, (entryOf row k i : Fp) * e i).val) _ _ _ rfl ?_
    fun it it' s en => by unfold projection.Projection.of_values_loop0.body; simp [en]) fun v hv => by
      rw [projection_val] at hv; unfold Holding nats; rw [hv]; simp [upTo]
  intro k it it' s hk en hs
  rw [projection_val] at hk
  unfold projection.Projection.of_values_loop0.body
  simp only [en, bind_tc_ok]
  have hl : (Slice.len x).val = n := by simpa using l1
  refine spec_bind (row_spec hm k _ hk (by omega)) fun r hr => ?_
  refine spec_bind (values_row x r k n hn e hx (hl ▸ hr) _ hl) fun a ha => ?_
  refine spec_bind (signed_spec a ha.2) fun f hf => ?_
  step as ⟨o, ho⟩
  refine ⟨_, _, rfl, ho, hf.trans ?_⟩
  rw [ha.1]; push_cast; simp
theorem of_errors_spec (x : Slice I16) (g : ℕ) (hg : g ≤ 54) (e : ℕ → ℤ) (hx : ints x.val = upTo (g * 61440) e) (he : ∀ i, |e i| < 2 ^ 14) :
    projection.Projection.of_errors m x ⦃ v => ints v.val = upTo (g * 512) fun n =>
      ∑ i ∈ Finset.range 61440, entryOf row (n % 512) i * e (61440 * (n / 512) + i) ⦄ := by
  have l1 := len hx
  have := usize_big
  have hM := main_val
  have hP := projection_val
  generalize hF : (fun n => ∑ i ∈ Finset.range 61440, entryOf row (n % 512) i * e (61440 * (n / 512) + i)) = F
  unfold projection.Projection.of_errors
  step as ⟨G, hG⟩
  have eG : G.val = g := by rw [hG, hM]; simp; omega
  step as ⟨i1, h1⟩
  rw [hP, eG] at h1
  step as ⟨o, ho⟩
  unfold projection.Projection.of_errors_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec I128) => ints s.val = upTo (g * 512) fun n => if n % 512 < k then F n else 0) _ _ _ _
    (by simp) (by rw [ho, ints, replicate, h1]; simp) ?_ ?_
  · intro k it it' s hk en hs
    rw [hP] at hk
    unfold projection.Projection.of_errors_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (row_spec hm k _ hk (by omega)) fun r hr => ?_
    rw [hM] at hr
    refine spec_bind (Pₘ := fun s : alloc.vec.Vec I128 => ints s.val = upTo (g * 512) fun n => if n % 512 < k + 1 then F n else 0) ?_
      fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
    unfold projection.Projection.of_errors_loop0_loop0
    refine index_loop _ (fun b (s : alloc.vec.Vec I128) => ints s.val = upTo (g * 512) fun n =>
      if n % 512 < k ∨ n % 512 = k ∧ n / 512 < b then F n else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
    · intro b it it' s hb en hs
      have l2 := len hs
      unfold projection.Projection.of_errors_loop0_loop0.body
      simp only [en, bind_tc_ok, Std.lift]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [hM] at hi hi2
      step as ⟨y, hy⟩
      have ey : ints y.val = upTo 61440 fun j => e (61440 * b + j) := by
        rw [hy, ints, part_of hx (by omega), show i2.val - i.val = 61440 by omega, hi, Nat.mul_comm]
      refine spec_bind (errors_row y r k _ ey (fun _ => he _) hr) fun a ha => ?_
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      rw [hP] at hi3
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      refine put hs _ _ ?_ fun j hj ne => if_congr (by omega) rfl rfl
      rw [if_pos (by omega), wide _ (by decide), ha, ← hF]
      simp only [show i4.val % 512 = k by omega, show i4.val / 512 = b by omega]
    · intro it it' s en hs
      unfold projection.Projection.of_errors_loop0_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun j hj => if_congr (by omega) rfl rfl)⟩
  · intro it it' s en hs
    unfold projection.Projection.of_errors_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun j hj => if_pos (by omega))⟩
end
end Refine.GraupelKeygen
