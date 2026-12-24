import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.K.Signed
/-! # Weights in the rings that a plain plan does not use -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)

namespace Returns
/-! ## Modulo p -/
theorem fpOnce (x : U32) : fp.once x ⦃ _ => True ⦄ := by
  unfold fp.once
  step*
theorem fpReduce (x : U32) : fp.reduce x ⦃ _ => True ⦄ := by
  unfold fp.reduce
  iterate 6 step
  exact fpOnce _
theorem fpSub (a b : U32) : fp.sub a b ⦃ _ => True ⦄ := by
  unfold fp.sub
  iterate 2 step
  exact fpOnce _
theorem fpMul (a b : U32) : fp.mul a b ⦃ _ => True ⦄ := by
  unfold fp.mul
  step
  exact fpReduce _
theorem fpInverse (x : U32) : fp.inverse x ⦃ _ => True ⦄ := by
  unfold fp.inverse fp.inverse_loop
  have hm : fp.MOD.val = 1021 := by simp [fp.MOD]
  refine signed_loop _ 10 (fun _ _ => True) _ _ _ _ rfl rfl trivial ?_ ?_
  · rintro k u it it' ⟨a, b⟩ hu hk nx -
    simp only [fp.inverse_loop.body, nx, bind_tc_ok]
    iterate 3 step
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => spec_bind (fpMul ..) fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
    split
    · exact fpMul ..
    · exact (spec_ok _).2 trivial
  · rintro it it' ⟨a, b⟩ nx -
    simp only [fp.inverse_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

/-! ## Modulo P -/
theorem primeP : prime.P ⦃ r => r.val = 362484545617921 ⦄ := by
  unfold prime.P
  step as ⟨i, hi⟩
  have hi : i.val = 131072 := by rw [hi]; simp [U64.size, U64.numBits]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  omega
theorem primeOver : prime.OVER ⦃ _ => True ⦄ := by
  unfold prime.OVER
  step as ⟨i, hi⟩
  step with primeP as ⟨p, hp⟩
  step as ⟨i2, h2⟩
  have h2 : i2.val = 362484545617921 := by rw [h2, U64.cast_U128_val_eq, hp]
  step as ⟨r, hr⟩
theorem primeOnce (x : U64) : prime.once x ⦃ _ => True ⦄ := by
  unfold prime.once
  step with primeP
  iterate 3 step
  step with primeP
  step
theorem primeReduce (x : U128) : prime.reduce x ⦃ _ => True ⦄ := by
  unfold prime.reduce
  iterate 3 step
  step with primeOver
  iterate 4 step
  step with primeP
  iterate 2 step
  exact spec_bind (primeOnce _) fun _ _ => primeOnce _
theorem primeSub (a b : U64) : prime.sub a b ⦃ _ => True ⦄ := by
  unfold prime.sub
  step with primeP
  iterate 2 step
  exact primeOnce _
theorem primeMul (a b : U64) : prime.mul a b ⦃ _ => True ⦄ := by
  unfold prime.mul
  iterate 3 step
  exact primeReduce _
theorem primeInverse (x : U64) : prime.inverse x ⦃ _ => True ⦄ := by
  unfold prime.inverse prime.power prime.power_loop
  step with primeP
  step
  refine signed_loop _ 49 (fun _ _ => True) _ _ _ _ rfl rfl trivial ?_ ?_
  · rintro k u it it' ⟨a, b⟩ hu hk nx -
    simp only [prime.power_loop.body, nx, bind_tc_ok]
    iterate 2 step
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => spec_bind (primeMul ..) fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
    split
    · exact primeMul ..
    · exact (spec_ok _).2 trivial
  · rintro it it' ⟨a, b⟩ nx -
    simp only [prime.power_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem primePhi (U : U32) (j : Usize) (hj : j.val < 32) : prime.phi U j ⦃ _ => True ⦄ := by
  unfold prime.phi prime.phi_loop
  refine spec_bind (span_loop (inst := core.iter.range.StepU64) core.iter.range.IteratorRange.next_U64_spec _ (fun _ _ => True)
    (fun _ => True) _ _ _ trivial ?_ ?_) ?_
  · rintro u it it' ⟨a, b⟩ - hu nx -
    have hu : u.val < 32 := hu
    simp only [prime.phi_loop.body, nx, bind_tc_ok]
    iterate 2 step
    split
    · step
      step as ⟨c, hc⟩
      have : c.val = j.val := by rw [hc, usize_cast_u64]
      step
      refine spec_bind (primeSub ..) fun _ _ => spec_bind (primeMul ..) fun _ _ => ?_
      step
      exact spec_bind (primeMul ..) fun _ _ => (spec_ok _).2 (.inl ⟨_, rfl⟩)
    · exact (spec_ok _).2 (.inl ⟨_, rfl⟩)
  · rintro it it' ⟨a, b⟩ nx -
    simp only [prime.phi_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro ⟨a, b⟩ -
    exact spec_bind (primeInverse _) fun _ _ => primeMul ..

/-! ## The Galois ring -/
theorem grLift (a : U8) : gr.lift a ⦃ _ => True ⦄ := by
  unfold gr.lift gr.lift_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · rintro c it it' s hc nx -
    have hc : c.val < 8 := hc
    simp only [gr.lift_loop.body, nx, bind_tc_ok]
    iterate 4 step
    exact ⟨_, rfl⟩
  · rintro it it' s nx -
    simp only [gr.lift_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem grSub (a b : Array U64 8#usize) : gr.sub a b ⦃ _ => True ⦄ := by
  unfold gr.sub gr.sub_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · rintro c it it' s hc nx -
    have hc : c.val < 8 := hc
    simp only [gr.sub_loop.body, nx, bind_tc_ok]
    iterate 4 step
    exact ⟨_, rfl⟩
  · rintro it it' s nx -
    simp only [gr.sub_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem grLow (e : small.Small) (wide : Slice U64) (top : U64) (h : e.m.val ≤ 8) (hw : e.m.val ≤ wide.val.length) :
    gr.sub_low e wide top ⦃ r => r.val.length = wide.val.length ⦄ := by
  unfold gr.sub_low gr.sub_low_loop
  refine index_loop _ (fun _ (s : Slice U64) => s.val.length = wide.val.length) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro c it it' s hc nx hs
    simp only [gr.sub_low_loop.body, nx, bind_tc_ok]
    iterate 6 step
    step as ⟨s', h'⟩
    exact ⟨_, rfl, by simp [h', hs]⟩
  · rintro it it' s nx hs
    simp only [gr.sub_low_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem grMul (e : small.Small) (a b : Array U64 8#usize) (h1 : 2 ≤ e.m.val) (h : e.m.val ≤ 8) : gr.mul e a b ⦃ _ => True ⦄ := by
  unfold gr.mul gr.mul_loop0 gr.mul_loop1
  refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun w1 _ => ?_
  · rintro c it it' s hc nx -
    simp only [gr.mul_loop0.body, nx, bind_tc_ok]
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 ⟨_, rfl, trivial⟩
    unfold gr.mul_loop0_loop0
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · rintro d it it' s hd nx -
      simp only [gr.mul_loop0_loop0.body, nx, bind_tc_ok]
      iterate 8 step
      exact ⟨_, rfl⟩
    · rintro it it' s nx -
      simp only [gr.mul_loop0_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro it it' s nx -
    simp only [gr.mul_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun w2 _ => ?_
  · rintro c it it' s hc nx -
    simp only [gr.mul_loop1.body, nx, bind_tc_ok]
    iterate 6 step
    step as ⟨x, back, hx, hl⟩
    exact spec_bind (grLow e x _ h (by rw [hx, List.length_drop, s.property]; show _ ≤ 15 - _; omega)) fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
  · rintro it it' s nx -
    simp only [gr.mul_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  step as ⟨x, back, hx, hl⟩
  step as ⟨y, hy, hl'⟩
  have : x.length = y.length := hl.trans hl'.symm
  step
theorem grInverse {m : ℕ} (e : small.Small) (a : Array U64 8#usize) (h : IsSmall e m) : gr.inverse e a ⦃ _ => True ⦄ := by
  unfold gr.inverse gr.inverse_loop0 gr.inverse_loop1
  have hb := h.1.bounds
  have hm := h.2.1
  refine spec_bind (index_loop _ (fun k (x : U8) => x.val < 2 ^ k) (fun x => x.val < 2 ^ m) _ _ _ (by simp) (by simp) ?_ ?_) fun low hl => ?_
  · rintro c it it' s hc nx hs
    simp only [gr.inverse_loop0.body, nx, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine ⟨_, rfl, ?_⟩
    have a1 : i1.val ≤ 1 := by rw [h1, UScalar.val_and]; exact Nat.and_le_right
    have a2 : i2.val ≤ 1 := by rw [h2, UScalar.cast_val_eq]; exact (Nat.mod_le ..).trans a1
    have a3 : i3.val < 2 ^ (c.val + 1) := by
      rw [h3, Nat.shiftLeft_eq, pow_succ]
      refine (Nat.mod_le ..).trans_lt ?_
      have := Nat.mul_le_mul_right (2 ^ c.val) a2
      have := Nat.two_pow_pos c.val
      omega
    rw [h4, UScalar.val_or]
    exact Nat.or_lt_two_pow (by rw [pow_succ]; omega) a3
  · rintro it it' s nx hs
    simp only [gr.inverse_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hs⟩
  refine spec_bind (inverseE_spec e low h ⟨hl, rfl⟩) fun i _ => spec_bind (grLift _) fun o _ => ?_
  step
  refine signed_loop _ 6 (fun _ _ => True) _ _ _ _ rfl rfl trivial ?_ ?_
  · rintro k u it it' s hu hk nx -
    simp only [gr.inverse_loop1.body, nx, bind_tc_ok]
    exact spec_bind (grMul e _ _ (by omega) (by omega)) fun _ _ => spec_bind (grSub ..) fun _ _ =>
      spec_bind (grMul e _ _ (by omega) (by omega)) fun _ _ => (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro it it' s nx -
    simp only [gr.inverse_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem grPhi {m : ℕ} (e : small.Small) (U : U32) (x a : U8) (h : IsSmall e m) : gr.phi e U x a ⦃ _ => True ⦄ := by
  unfold gr.phi gr.phi_loop
  have hb := h.1.bounds
  have hm := h.2.1
  refine spec_bind (signed_loop _ 32 (fun _ _ => True) (fun _ => True) _ _ _ rfl rfl trivial ?_ ?_) ?_
  · rintro k u it it' ⟨o, d⟩ hu hk nx -
    simp only [gr.phi_loop.body, nx, bind_tc_ok]
    iterate 2 step
    split
    · refine spec_bind (grLift _) fun _ _ => spec_bind (cast_small u k hu hk) fun _ _ => ?_
      step
      refine spec_bind (grLift _) fun _ _ => spec_bind (grSub ..) fun _ _ => spec_bind (grMul e _ _ (by omega) (by omega)) fun _ _ =>
        spec_bind (grLift _) fun _ _ => spec_bind (cast_small u k hu hk) fun _ _ => ?_
      step
      exact spec_bind (grLift _) fun _ _ => spec_bind (grSub ..) fun _ _ => spec_bind (grMul e _ _ (by omega) (by omega)) fun _ _ =>
        (spec_ok _).2 ⟨_, rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl⟩
  · rintro it it' ⟨o, d⟩ nx -
    simp only [gr.phi_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro ⟨o, d⟩ -
    exact spec_bind (grInverse e _ h) fun _ _ => grMul e _ _ (by omega) (by omega)
end Returns
open Returns

@[step] theorem fpMul_spec (a b : U32) : fp.mul a b ⦃ _ => True ⦄ := by
  exact fpMul a b
@[step] theorem fpPhi_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) : fp.phi_at U j s ⦃ _ => True ⦄ := by
  unfold fp.phi_at fp.phi_at_loop
  refine spec_bind (span_loop steps32 _ (fun _ _ => True) (fun _ => True) _ _ _ trivial ?_ ?_) ?_
  · rintro u it it' ⟨a, b⟩ - hu nx -
    have hu : u.val < 32 := hu
    simp only [fp.phi_at_loop.body, nx, bind_tc_ok]
    iterate 2 step
    split
    · step
      step as ⟨c, hc⟩
      have : c.val ≤ j.val := by rw [hc, UScalar.cast_val_eq]; exact Nat.mod_le ..
      step
      refine spec_bind (fpSub ..) fun _ _ => spec_bind (fpMul ..) fun _ _ => ?_
      step
      step as ⟨d, hd⟩
      have : d.val ≤ s.val := by rw [hd, UScalar.cast_val_eq]; exact Nat.mod_le ..
      step
      exact spec_bind (fpMul ..) fun _ _ => (spec_ok _).2 (.inl ⟨_, rfl⟩)
    · exact (spec_ok _).2 (.inl ⟨_, rfl⟩)
  · rintro it it' ⟨a, b⟩ nx -
    simp only [fp.phi_at_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro ⟨a, b⟩ -
    exact spec_bind (fpInverse _) fun _ _ => fpMul ..
@[step] theorem fpLagrange_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) : fp.lagrange_at U j s ⦃ _ => True ⦄ := by
  unfold fp.lagrange_at
  iterate 3 step
  exact spec_bind (fpPhi_spec _ j s hj hs) fun _ _ => fpInverse _
@[step] theorem primeLagrange_spec (U : U32) (j : Usize) (hj : j.val < 32) : prime.lagrange U j ⦃ _ => True ⦄ := by
  unfold prime.lagrange
  iterate 3 step
  exact spec_bind (primePhi _ j hj) fun _ _ => primeInverse _
@[step] theorem grLagrange_spec {m : ℕ} (e : small.Small) (U : U32) (j : Usize) (a : U8) (h : IsSmall e m) (hj : j.val < 32) :
    gr.lagrange e U j a ⦃ _ => True ⦄ := by
  unfold gr.lagrange
  iterate 3 step
  step as ⟨c, hc⟩
  have : c.val ≤ j.val := by rw [hc, UScalar.cast_val_eq]; exact Nat.mod_le ..
  step
  exact grPhi e _ _ _ h
/-- No values from no bytes. -/
@[step] theorem fpTake_spec (W : Words64) (b : Slice U8) (count : Usize) (hb : b.val.length = 0) (hc : count.val = 0) :
    fp.take b count ⦃ r => ∃ v, r = .Ok v ∧ v.val = [] ⦄ := by
  unfold fp.take
  step as ⟨r, hr⟩
  have e : unpack 10 count.val (bytes b.val) = some [] := by
    rw [hc, List.length_eq_zero_iff.1 hb]; simp [unpack, split, number]
  rw [e] at hr
  rcases Take.cases hr with ⟨-, e⟩ | ⟨v, l, rfl, e, hv⟩
  · cases e
  cases e
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (Pₘ := fun o => o = false) ?_ ?_
  · unfold fp.take_loop
    refine index_loop _ (fun _ o => o = false) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by omega) ?_
    rintro it it' s nx rfl
    simp only [fp.take_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro _ rfl
    exact (spec_ok _).2 ⟨v, rfl, List.map_eq_nil_iff.1 hv⟩

end Refine.SeedEngine.Batch.Proof
