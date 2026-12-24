import Refine.GraupelKeygen.Proof.DigitsBase
/-! # src/claims.rs: the digit sums and the factors of one claim -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
/-- The weight w names place a among the 972 places of runs. -/
def Hit {n : ℕ} (w : ZMod (target n).p) (a : ℕ) : Prop := w ≠ 0 ∧ a % 243 = runOf (lifted n w) (a / 243)
theorem run_next (x k : ℕ) : x / 243 ^ k / 243 = x / 243 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
theorem places_spec : (claims.RUNS * claims.RUN_VALUES : Result Usize) ⦃ r => r.val = 972 ⦄ := by
  have := runs_val; have := run_values_val
  step as ⟨r, hr⟩
  rw [hr, runs_val, run_values_val]
theorem ne_zero_iff {n : ℕ} {weight : U64} {w : ZMod (target n).p} (hw : weight.val = w.val) : (weight != 0#u64) = true ↔ w ≠ 0 := by
  rw [bne_iff_ne, ne_eq, ne_eq, ← ZMod.val_eq_zero, ← hw, UScalar.eq_equiv]; rfl
theorem cast_rest {n : ℕ} {w : ZMod (target n).p} {r : U32} (hr : r.val = lifted n w) :
    Std.lift (UScalar.cast .Usize r) ⦃ x => x.val = lifted n w ⦄ := by
  step as ⟨x, hx⟩; rw [hx, ← hr]; scalar_tac

theorem fp_zeros (n : Usize) : alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone moulin_core.field.Fp.ZERO n ⦃ v =>
    v.val = List.replicate n.val moulin_core.field.Fp.ZERO ⦄ := spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1
theorem f3_zeros (n : Usize) : alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone moulin_core.field.F3.ZERO n ⦃ v =>
    v.val = List.replicate n.val moulin_core.field.F3.ZERO ⦄ := spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1
theorem add_value_spec (sums : Slice U64) (weight : U64) (c : upload.Claim) (value : U64) {n : ℕ} (hc : ClaimIs c n) (hn : n < 248)
    (w : ZMod (target n).p) (hw : weight.val = w.val) (f : ℕ → ℕ) (hs : Tab (fun x y => x.val = y) sums.val 972 f)
    (hf : ∀ a < 972, f a + value.val < 2 ^ 64) : claims.add_value sums weight c value ⦃ s =>
      Tab (fun x y => x.val = y) s.val 972 fun a => f a + if Hit w a then value.val else 0 ⦄ := by
  have r4 := runs_val; have rv := run_values_val
  unfold claims.add_value
  split
  · have h0 := (ne_zero_iff hw).1 ‹_›
    step with raised_spec weight c hc hn w hw as ⟨r, hr⟩
    step with cast_rest hr as ⟨x, hx⟩
    unfold claims.add_value_loop
    refine index_loop _ (fun k (s : Slice U64 × Usize) => s.2.val = x.val / 243 ^ k ∧
      Tab (fun x y => x.val = y) s.1.val 972 fun a => f a + if a / 243 < k ∧ Hit w a then value.val else 0) _ _ _ _ (by simp)
      ⟨by simp, hs.congr fun a _ => by simp⟩ ?_ ?_
    · rintro k it it' ⟨s, rest⟩ hk en ⟨h1, h2⟩
      dsimp only at h1 h2
      unfold claims.add_value_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
      have l := h2.1
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      rw [rv] at hi hj
      have lj : j.val < 243 := by omega
      step as ⟨a, ha⟩
      step as ⟨y, hy⟩
      have ey : y.val = f a.val := by
        have := h2.2 a.val (by omega)
        beta_reduce at this
        rw [if_neg (by omega), add_zero] at this; rw [hy]; exact this
      rw [fp_value, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨s', hs'⟩
      step as ⟨rest', hr'⟩
      refine ⟨_, rfl, by rw [hr', rv, h1, run_next], ?_⟩
      have hit : ∀ b, b / 243 = k.val → (Hit w b ↔ b = a.val) := fun b hb => by
        unfold Hit runOf; rw [hb, ← hx, ← h1, ← hj]; exact ⟨fun h => by omega, fun h => ⟨h0, by omega⟩⟩
      dsimp only
      rw [hs', Slice.set_val_eq]
      refine h2.set ?_ fun b _ hb => ?_
      · rw [if_pos ⟨by omega, (hit _ (by omega)).2 rfl⟩, hu, core.num.U64.wrapping_add_val_eq, ey]
        exact Nat.mod_eq_of_lt (by have := hf a.val (by omega); scalar_tac)
      · refine congrArg _ (if_congr ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩ rfl rfl)
        by_contra c'; exact hb ((hit b (by omega)).1 h.2)
    · rintro it it' ⟨s, rest⟩ en ⟨-, h2⟩
      unfold claims.add_value_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h2.congr fun a ha => congrArg _ (if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl)⟩
  · have h0 : ¬ w ≠ 0 := fun h => ‹¬ _› ((ne_zero_iff hw).2 h)
    exact (spec_ok _).2 (hs.congr fun a _ => by rw [if_neg fun h => h0 h.1, add_zero])

/-- The runs that a weight names give its digit. -/
theorem hit_sum {R : Type} [CommRing R] {n : ℕ} (hn : n < 248) (w : ZMod (target n).p) {k} (hk : k < (target n).digits) (z : R) :
    ∑ v ∈ Finset.range 243, (if Hit w (k / 5 * 243 + v) then z else 0) * (runDigit v k : R) = (digit w.valMinAbs k : R) * z := by
  by_cases h0 : w = 0
  · subst h0; simp [Hit, digit_zero]
  · rw [Finset.sum_eq_single (runOf (lifted n w) (k / 5))]
    · have := runOf_lt (lifted n w) (k / 5)
      rw [if_pos ⟨h0, by rw [show (k / 5 * 243 + runOf (lifted n w) (k / 5)) / 243 = k / 5 by omega]; omega⟩, digit_lifted hn w hk, mul_comm]
    · intro v hv ne
      have := Finset.mem_range.1 hv
      rw [if_neg fun h => ne (by have := h.2; rw [show (k / 5 * 243 + v) / 243 = k / 5 by omega] at this; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (runOf_lt _ _)) h

theorem digit_sums_spec' (c : upload.Claim) (n : ℕ) (hc : ClaimIs c n) (hn : n < 248) (weights values : Slice U64)
    (w : ℕ → ZMod (target n).p) (z : ℕ → Fp) (hw : nats weights.val = upTo At.long fun i => (w i).val) (hz : Holding values.val (upTo At.long z)) :
    claims.digit_sums c weights values ⦃ s => Holding s.val (upTo (target n).digits fun j =>
      ∑ i ∈ Finset.range At.long, (digit (w i).valMinAbs j : Fp) * z i) ⦄ := by
  have rv := run_values_val; have r5 := run_val
  have tw := tab_nats.2 hw; have tz := tab_holding.2 hz
  have lw : weights.val.length = 256974 := tw.1
  have lz : values.val.length = 256974 := tz.1
  have d19 := (target_facts hn).2.2.2.2
  have ed := hc.2.1
  let S (k a : ℕ) : ℕ := ∑ i ∈ Finset.range k, if Hit (w i) a then (z i).val else 0
  have hS : ∀ k a, S k a ≤ k * 2 ^ 44 := fun k a => by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 44) fun i _ => ?_).trans (by simp)
    have : (z i).val < 16476570255361 := ZMod.val_lt _
    split <;> omega
  unfold claims.digit_sums
  step with places_spec as ⟨m, hm⟩
  step as ⟨v, hv⟩
  step as ⟨sums, hsums⟩
  refine spec_bind (Pₘ := fun s : zeroize.Zeroizing (alloc.vec.Vec U64) => Tab (fun x y => x.val = y) s.val.val 972 (S At.long)) ?_
    fun sums1 h1 => ?_
  · unfold claims.digit_sums_loop0
    refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U64)) => Tab (fun x y => x.val = y) s.val.val 972 (S k)) _ _ _ _
      (by simp) (by rw [hsums, hv, hm]; exact (Tab.replicate (R := fun (x : U64) y => x.val = y) (y := 0) rfl).congr fun a _ => by simp [S]) ?_ ?_
    · rintro k it it' s hk en h2
      have hk' : k.val < 256974 := by simpa [lw] using hk
      unfold claims.digit_sums_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift,
        alloc.vec.Vec.deref_mut]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ey : y.val = (z k.val).val := by rw [hy]; exact tz.2 _ _
      have ly : y.val < 16476570255361 := ey ▸ ZMod.val_lt _
      step with add_value_spec _ x c y hc hn (w k.val) (by rw [hx]; exact tw.2 _ _) (S k.val) h2
        (fun a _ => by have := hS k.val a; omega) as ⟨s1, hs1⟩
      exact ⟨_, rfl, hs1.congr fun a _ => by simp only [S, Finset.sum_range_succ, ey]⟩
    · rintro it it' s en h2
      unfold claims.digit_sums_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [lw] using h2⟩
  have key : ∀ k < (target n).digits, ∑ v ∈ Finset.range 243, (S At.long (k / 5 * 243 + v) : Fp) * (runDigit v k : Fp) =
      ∑ i ∈ Finset.range At.long, (digit (w i).valMinAbs k : Fp) * z i := fun k hk => by
    generalize At.long = N
    simp only [S, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hit_sum hn (w i) hk (z i)
  generalize S At.long = W at h1 key
  clear hS
  let G (k m : ℕ) : Fp := ∑ v ∈ Finset.range m, (W (k / 5 * 243 + v) : Fp) * (runDigit v k : Fp)
  step with fp_zeros c.digits as ⟨out, ho⟩
  unfold claims.digit_sums_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => Tab Word o.val (target n).digits fun j => if j < k then G j 243 else (0 : Fp)) _ _ _ _
    (by simp) (by rw [ho, ed]; exact (Tab.replicate fp_zero).congr fun a _ => by simp) ?_ ?_
  · rintro k it it' o hk en h2
    unfold claims.digit_sums_loop1.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun o : alloc.vec.Vec U64 => Tab Word o.val (target n).digits fun j => if j < k.val + 1 then G j 243 else (0 : Fp))
      ?_ fun o' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    unfold claims.digit_sums_loop1_loop0
    refine index_loop _ (fun m (o : alloc.vec.Vec U64) => Tab Word o.val (target n).digits fun j =>
      if j < k.val then G j 243 else if j = k.val then G j m else (0 : Fp)) _ _ _ _ (by simp)
      (h2.congr fun a _ => by split_ifs <;> rfl) ?_ ?_
    · rintro u it it' o hu en h3
      have l3 := h3.1; have l1 := h1.1
      unfold claims.digit_sums_loop1_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨f, hf⟩
      step as ⟨v1, hv1⟩
      step as ⟨i, hi⟩
      rw [r5] at hi
      step as ⟨i1, hi1⟩
      rw [rv] at hi1 hu
      step as ⟨i2, hi2⟩
      subst hv1
      step as ⟨i3, hi3⟩
      step with fp_reduce i3 as ⟨f1, hf1⟩
      step with digit_spec u k as ⟨i4, hi4⟩
      step with fp_from_i64 i4 as ⟨f2, hf2⟩
      step with fp_mul hf1 hf2 as ⟨f3, hf3⟩
      have wf : Word f (G k.val u.val) := by have := h3.2 k.val (by omega); beta_reduce at this; rw [if_neg (lt_irrefl _), if_pos rfl] at this; rw [hf]; exact this
      step with fp_add wf hf3 as ⟨f4, hf4⟩
      step as ⟨old, back, _, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq]
      refine h3.set ?_ fun b _ hb => by simp [hb]
      have e3 : i3.val = W (k.val / 5 * 243 + u.val) := by rw [hi3, h1.2 _ (by omega), hi2, hi1, hi]
      rw [if_neg (lt_irrefl _), if_pos rfl]
      have e4 : G k.val (u.val + 1) = G k.val u.val + (i3.val : Fp) * (i4.val : Fp) := by rw [e3, hi4]; exact Finset.sum_range_succ _ _
      rw [e4]; exact hf4
    · rintro it it' o en h3
      unfold claims.digit_sums_loop1_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, h3.congr fun a _ => ?_⟩
      rw [rv]
      by_cases c1 : a < k.val
      · rw [if_pos c1, if_pos (by omega)]
      · by_cases c2 : a = k.val
        · rw [if_neg c1, if_pos c2, if_pos (by omega)]
        · rw [if_neg c1, if_neg c2, if_neg (by omega)]
  · rintro it it' o en h2
    unfold claims.digit_sums_loop1.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, tab_holding.1 (h2.congr fun k hk => ?_)⟩
    rw [if_pos (ed ▸ hk)]
    exact key k hk

theorem add_factor_spec (x : moulin_core.field.F3) (weight : U64) (c : upload.Claim) (sums : Slice moulin_core.field.F3) {n : ℕ}
    (hc : ClaimIs c n) (hn : n < 248) (w : ZMod (target n).p) (hw : weight.val = w.val) (a : F) (hx : Elt x a) (T : ℕ → F)
    (hs : Tab Elt sums.val 972 T) : claims.add_factor x weight c sums ⦃ y =>
      Elt y (a + if w ≠ 0 then ∑ r ∈ Finset.range 4, T (r * 243 + runOf (lifted n w) r) else 0) ⦄ := by
  have r4 := runs_val; have rv := run_values_val; have l := hs.1
  unfold claims.add_factor
  split
  · rw [if_pos ((ne_zero_iff hw).1 ‹_›)]
    step with raised_spec weight c hc hn w hw as ⟨r, hr⟩
    step with cast_rest hr as ⟨u, hu⟩
    unfold claims.add_factor_loop
    refine index_loop _ (fun k (s : moulin_core.field.F3 × Usize) => s.2.val = u.val / 243 ^ k ∧
      Elt s.1 (a + ∑ r ∈ Finset.range k, T (r * 243 + runOf (lifted n w) r))) _ _ _ _ (by simp) ⟨by simp, by simpa using hx⟩ ?_ ?_
    · rintro k it it' ⟨s, rest⟩ hk en ⟨h1, h2⟩
      dsimp only at h1 h2
      unfold claims.add_factor_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      rw [rv] at hi hj
      have lj : j.val < 243 := by omega
      step as ⟨b, hb⟩
      step as ⟨y, hy⟩
      have ey : Elt y (T (k.val * 243 + runOf (lifted n w) k.val)) := by
        rw [hy, runOf, ← hu, ← h1, ← hj, ← hi, ← hb]; exact hs.2 _ _
      step with f3_add h2 ey as ⟨s', hs'⟩
      step as ⟨rest', hr'⟩
      exact ⟨_, rfl, by rw [hr', rv, h1, run_next], by simpa only [Finset.sum_range_succ, add_assoc] using hs'⟩
    · rintro it it' ⟨s, rest⟩ en ⟨-, h2⟩
      unfold claims.add_factor_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, r4 ▸ h2⟩
  · rw [if_neg fun h => ‹¬ _› ((ne_zero_iff hw).2 h), add_zero]; exact (spec_ok _).2 hx

theorem add_factors_spec' (c : upload.Claim) (n : ℕ) (hc : ClaimIs c n) (hn : n < 248) (weights : Slice U64)
    (forms factors : Slice moulin_core.field.F3) (w : ℕ → ZMod (target n).p) (g a : ℕ → F)
    (hw : nats weights.val = upTo At.long fun i => (w i).val) (hg : Tab Elt forms.val (target n).digits g) (ha : Tab Elt factors.val At.long a) :
    claims.add_factors c weights forms factors ⦃ s => Tab Elt s.val At.long fun i =>
      a i + ∑ j ∈ Finset.range (target n).digits, g j * MoulinUnaided.el (digit (w i).valMinAbs j) ⦄ := by
  have rv := run_values_val; have r5 := run_val
  have tw := tab_nats.2 hw
  have lw : weights.val.length = 256974 := tw.1
  have lg := hg.1
  have d19 := (target_facts hn).2.2.2.2
  have ed := hc.2.1
  let t (j b : ℕ) : F := if j / 5 = b / 243 then g j * MoulinUnaided.el (runDigit (b % 243) j) else 0
  let T (k b : ℕ) : F := ∑ j ∈ Finset.range k, t j b
  unfold claims.add_factors
  step with places_spec as ⟨m, hm⟩
  step with f3_zeros m as ⟨v, hv⟩
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec moulin_core.field.F3 => Tab Elt s.val 972 (T (target n).digits)) ?_ fun sums h1 => ?_
  · unfold claims.add_factors_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec moulin_core.field.F3) => Tab Elt s.val 972 (T k)) _ _ _ _
      (by simp) (by rw [hv, hm]; exact (Tab.replicate f3_zero).congr fun a _ => by simp [T]) ?_ ?_
    · rintro k it it' s hk en h2
      unfold claims.add_factors_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (Pₘ := fun s : alloc.vec.Vec moulin_core.field.F3 => Tab Elt s.val 972 (T (k.val + 1))) ?_
        fun o' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
      unfold claims.add_factors_loop0_loop0
      refine index_loop _ (fun u (s : alloc.vec.Vec moulin_core.field.F3) => Tab Elt s.val 972 fun b =>
        T k.val b + if b % 243 < u then t k.val b else 0) _ _ _ _ (by simp) (h2.congr fun a _ => by simp) ?_ ?_
      · rintro u it it' o hu en h3
        have l3 := h3.1
        unfold claims.add_factors_loop0_loop0.body
        simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
        step as ⟨i, hi⟩
        rw [r5] at hi
        step as ⟨i1, hi1⟩
        rw [rv] at hi1 hu
        step as ⟨b, hb⟩
        step as ⟨f, hf⟩
        step as ⟨f1, hf1⟩
        step with digit_spec u k as ⟨i2, hi2⟩
        step with fp_from_i64 i2 as ⟨f2, hf2⟩
        step with f3_scale (show Elt f1 (g k.val) from hf1 ▸ hg.2 _ _) hf2 as ⟨f3, hf3⟩
        have wf : Elt f (T k.val b.val) := by
          have := h3.2 b.val (by omega); beta_reduce at this; rw [if_neg (by omega), add_zero] at this; rw [hf]; exact this
        step with f3_add wf hf3 as ⟨f4, hf4⟩
        step as ⟨old, back, _, hback⟩
        refine ⟨_, rfl, ?_⟩
        rw [hback, alloc.vec.Vec.set_val_eq]
        refine h3.set ?_ fun e _ he => ?_
        · rw [if_pos (by omega)]
          have e : t k.val b.val = g k.val * MoulinUnaided.el (i2.val : Fp) := by
            simp only [t]; rw [if_pos (by omega), show b.val % 243 = u.val by omega, hi2]
          rw [e]; exact hf4
        · congr 1
          by_cases c' : e % 243 = u.val
          · rw [if_neg (by omega), if_pos (by omega)]; exact (if_neg (by omega)).symm
          · exact if_congr (by omega) rfl rfl
      · rintro it it' o en h3
        unfold claims.add_factors_loop0_loop0.body
        simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, h3.congr fun b _ => by rw [if_pos (by omega)]; simp only [T, Finset.sum_range_succ]⟩
    · rintro it it' s en h2
      unfold claims.add_factors_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, ed ▸ h2⟩
  have key : ∀ x : ZMod (target n).p, (if x ≠ 0 then ∑ r ∈ Finset.range 4, T (target n).digits (r * 243 + runOf (lifted n x) r) else 0) =
      ∑ j ∈ Finset.range (target n).digits, g j * MoulinUnaided.el (digit x.valMinAbs j) := fun x => by
    split
    · simp only [T]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [Finset.sum_eq_single (j / 5)]
      · have := runOf_lt (lifted n x) (j / 5)
        simp only [t]
        rw [if_pos (by omega), show (j / 5 * 243 + runOf (lifted n x) (j / 5)) % 243 = runOf (lifted n x) (j / 5) by omega,
          digit_lifted hn x hj]
      · intro r _ ne
        have := runOf_lt (lifted n x) r
        exact if_neg (by omega)
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · obtain rfl : x = 0 := by simpa using ‹¬ x ≠ 0›
      simp [digit_zero]
  unfold claims.add_factors_loop1
  refine index_loop _ (fun k (s : Slice moulin_core.field.F3) => Tab Elt s.val At.long fun i => a i + if i < k then
    ∑ j ∈ Finset.range (target n).digits, g j * MoulinUnaided.el (digit (w i).valMinAbs j) else 0) _ _ _ _ (by simp)
    (ha.congr fun i _ => by simp) ?_ ?_
  · rintro k it it' s hk en h2
    have hk' : k.val < 256974 := by simpa [lw] using hk
    have l2 : s.val.length = 256974 := h2.1
    unfold claims.add_factors_loop1.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨f, hf⟩
    step as ⟨x, hx⟩
    have wf : Elt f (a k.val) := by have := h2.2 k.val (by omega); beta_reduce at this; rw [if_neg (lt_irrefl _), add_zero] at this; rw [hf]; exact this
    step with add_factor_spec f x ⟨c.prime, c.digits, c.on_shares⟩ sums.deref hc hn (w k.val) (by rw [hx]; exact tw.2 _ _) _ wf _
      (by simpa only [deref_val] using h1) as ⟨f1, hf1⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs1, Slice.set_val_eq]
    refine h2.set (by rw [if_pos (by omega), ← key]; exact hf1) fun i _ hi => congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' s en h2
    unfold claims.add_factors_loop1.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2.congr fun i hi => by rw [if_pos (by simpa [lw] using hi)]⟩
end Refine.GraupelKeygen
