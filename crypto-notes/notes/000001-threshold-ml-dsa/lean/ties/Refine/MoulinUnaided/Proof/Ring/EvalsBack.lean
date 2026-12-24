import Refine.MoulinUnaided.Proof.Ring.EvalsRows
import Refine.MoulinUnaided.Proof.Ring.Crt
/-! # src/ring/evals.rs: back to coefficients -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

theorem cast_up (a : U64) : (UScalar.cast .U128 a).val = a.val := by scalar_tac
theorem cast_down {a : U128} (h : a.val < 2 ^ 64) : (UScalar.cast .U64 a).val = a.val := by scalar_tac
theorem cofactor_spec (s : Sums) (hk : s.primes.val ≤ 3) (skip : Usize) (m : U64) (hm : 1 < m.val) :
    Sums.cofactor s skip m ⦃ r => r.val = cof s.primes.val skip.val % m.val ⦄ := by
  unfold Sums.cofactor Sums.cofactor_loop
  refine index_loop _ (fun k (r : U64) => r.val = cof k skip.val % m.val) _ _ _ _ (by simp) (by simp [cof, Nat.mod_eq_of_lt hm])
    (fun c it it' r hc hn h => ?_) fun it it' r hn h => ?_
  · unfold Sums.cofactor_loop.body
    simp only [hn, bind_tc_ok]
    change (if (c != skip) = true then _ else _) ⦃ _ ⦄
    split
    · have ne : c.val ≠ skip.val := by scalar_tac
      step as ⟨a, ha⟩
      refine aux_bind (by omega) fun t T => ?_
      step as ⟨b, hb⟩
      have ea : a.val = r.val := ha ▸ cast_up r
      have eb : b.val = aux c.val := hb ▸ (cast_up _).trans T.prime
      have : a.val * b.val < 2 ^ 64 * 2 ^ 61 := Nat.mul_lt_mul'' (ea ▸ r.bv.isLt) (eb ▸ (aux_range _).2)
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      have eq : q.val = m.val := hq ▸ cast_up m
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have : u.val < m.val := by rw [hu, eq]; exact Nat.mod_lt _ (by omega)
      refine ⟨v, rfl, ?_⟩
      rw [hv, cast_down (by scalar_tac), hu, hp, ea, eb, eq, h, cof, cof, prod_range_succ, if_neg ne, Nat.mod_mul_mod]
    · have e : c.val = skip.val := by scalar_tac
      exact (spec_ok _).2 ⟨r, rfl, by rw [h, cof, cof, prod_range_succ, if_pos e, Nat.mul_one]⟩
  · unfold Sums.cofactor_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem reciprocals_spec : reciprocals ⦃ a => ∀ c < 3, (a.val[c]!).val = 2 ^ 124 / aux c ⦄ := by
  unfold reciprocals reciprocals_loop
  refine cells (fun a : Array U64 3#usize => a.val) (fun _ => True) (fun c v => v.val = 2 ^ 124 / aux c) _ _ _ _ trivial
    (fun c it it' s hc hn _ hl _ => ?_) (by simp) fun it it' s hn _ h => ?_
  · unfold reciprocals_loop.body
    simp only [hn, bind_tc_ok]
    step as ⟨a, ha, _⟩
    have ea : a.val = 2 ^ 124 := by rw [ha]; simp [U128.size, U128.numBits]
    refine aux_bind (by scalar_tac) fun t T => ?_
    step as ⟨b, hb⟩
    have eb : b.val = aux c.val := hb ▸ (cast_up _).trans T.prime
    have := aux_range c.val
    step as ⟨q, hq⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    have : q.val < 2 ^ 64 := by rw [hq, ea, eb]; exact Nat.div_lt_of_lt_mul (by omega)
    exact ⟨s', v, rfl, by simp [hs'], by rw [hv, cast_down this, hq, ea, eb]⟩
  · unfold reciprocals_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => h.2.1 c (by omega) (by simpa using hc)⟩
theorem bmod_wide {x : ℤ} (h : 0 ≤ x) (h' : x < 2 ^ 126) : x.bmod (2 ^ 128) = x :=
  Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)
theorem weighed_spec (d f : Array U64 4#usize) {m : ℕ} (hm : m < 2 ^ 50) (hd : ∀ c < 4, (d.val[c]!).val < 2 ^ 61 ∧ (f.val[c]!).val < m) :
    weighed d f ⦃ r => r.val = (∑ c ∈ range 4, (d.val[c]!).val * (f.val[c]!).val : ℕ) ∧ r.val < 2 ^ 63 * m ⦄ := by
  unfold weighed weighed_loop
  refine index_loop _ (fun k (r : I128) => r.val = (∑ c ∈ range k, (d.val[c]!).val * (f.val[c]!).val : ℕ) ∧ r.val + k ≤ k * (2 ^ 61 * m))
    _ _ _ _ (by simp) (by simp) (fun c it it' r hc hn ⟨h1, h2⟩ => ?_) fun it it' r hn h => ?_
  · unfold weighed_loop.body
    simp only [hn, bind_tc_ok]
    have c4 : c.val < 4 := by simpa using hc
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    have h := get_of ha ▸ get_of hu ▸ hd c c4
    have eb : b.val = a.val := by rw [hb, UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (m := 2 ^ 64) (by omega) (by omega)
    have eu : signed u = u.val := Int.bmod_eq_of_le (by omega) (by omega)
    refine spec_bind (product_spec b u) fun p hp => ?_
    rw [eb, eu, ← Nat.cast_mul] at hp
    have p1 : p.val < 2 ^ 61 * m := by rw [hp]; exact_mod_cast Nat.mul_lt_mul'' h.1 h.2
    have m1 : (m : ℤ) < 2 ^ 50 := by exact_mod_cast hm
    have c0 : (0 : ℤ) ≤ c.val := Int.natCast_nonneg _
    have c3 : (c.val : ℤ) * (2 ^ 61 * m) ≤ 3 * (2 ^ 61 * m) := mul_le_mul_of_nonneg_right (by omega) (mul_nonneg (by norm_num) (Int.natCast_nonneg _))
    step as ⟨v, hv⟩
    have ev : v.val = r.val + p.val := by
      rw [hv, core.num.I128.wrapping_add_val_eq]; exact bmod_wide (by rw [h1, hp]; exact add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by linarith only [h2, p1, m1, c0, c3])
    refine ⟨v, rfl, by rw [ev, h1, hp, sum_range_succ, get_of ha, get_of hu, Nat.cast_add], ?_⟩
    rw [ev, Nat.cast_add, Nat.cast_one, add_mul]; linarith only [h2, p1]
  · unfold weighed_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, by
      have h2 : r.val + 4 ≤ 4 * (2 ^ 61 * m) := h.2
      linarith only [h2]⟩
variable [X : Ext]
/-- The digits of the coefficient x on k primes, and their excess. -/
structure DigitsOf (d : Array U64 4#usize) (k : ℕ) (x : ℤ) : Prop where
  used : ∀ c < k, (d.val[c]!).val < aux c ∧ ((d.val[c]!).val : ZMod (aux c)) * cof k c = x
  unused : ∀ c, k ≤ c → c < 3 → (d.val[c]!).val = 0
  last : (d.val[3]!).val = excess k fun c => (d.val[c]!).val
  small : (d.val[3]!).val ≤ 3
theorem digits_spec (s : Sums) {k n x} (hk : s.primes.val = k) (k3 : k ≤ 3) (hn' : s.len.val = n) (hl : s.values.val.length = k * n)
    (i : Usize) (hi : i.val < n) (h : ∀ c < k, (s.values.val[n * c + i.val]!).val < aux c ∧
      ((s.values.val[n * c + i.val]!).val : ZMod (aux c)) * cof k c = x)
    {a : Array U64 3#usize} (ha : ∀ c < 3, (a.val[c]!).val = 2 ^ 124 / aux c) : Sums.digits s i a ⦃ d => DigitsOf d k x ⦄ := by
  have := s.values.property
  unfold Sums.digits
  step as ⟨z, hz, _⟩
  have ez : z.val = 2 ^ 123 := by rw [hz]; simp [U128.size, U128.numBits]
  let I (j : ℕ) (r : Array U64 4#usize × U128) : Prop :=
    Patch (Array.repeat 4#usize 0#u64).val r.1.val 0 j (fun c v => v = s.values.val[n * c + i.val]!) ∧
      r.2.val = 2 ^ 123 + ∑ c ∈ range j, (s.values.val[n * c + i.val]!).val * (2 ^ 124 / aux c) ∧ r.2.val ≤ 2 ^ 123 + j * 2 ^ 124
  refine spec_bind (Pₘ := I k) ?_ fun ⟨d, u⟩ ⟨h1, h2, h3⟩ => ?_
  · unfold Sums.digits_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨.zero, by simp [ez], by simp [ez]⟩ (fun c it it' ⟨d, u⟩ hc hn ⟨h1, h2, h3⟩ => ?_)
      fun it it' ⟨d, u⟩ hn h => ?_
    · unfold Sums.digits_loop.body
      simp only [hn, bind_tc_ok, secret_deref]
      dsimp only at *
      have := row_le (n := n) (hk ▸ hc : c.val < k)
      have f : s.len.val * c.val = n * c.val := by rw [hn']
      step as ⟨i2, a2⟩
      step as ⟨i3, a3⟩
      step as ⟨v, hv⟩
      have ev : s.values.val[n * c.val + i.val]! = v := by rw [← get_of hv, a3, a2, f]
      step as ⟨d', hd'⟩
      step as ⟨v', hv'⟩
      obtain rfl : v' = v := by rw [hv']; simp [hd']
      step as ⟨q, hq⟩
      have eq := get_of hq ▸ ha c (by omega)
      have : v'.val * q.val ≤ 2 ^ 124 := by
        rw [eq]; exact (Nat.mul_le_mul_right _ (ev ▸ h c (by omega)).1.le).trans (Nat.mul_div_le _ _)
      refine spec_bind (wide_spec v' q) fun p hp => ?_
      step as ⟨w, hw⟩
      have ew : w.val = u.val + p.val := by
        rw [hw, core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
      refine ⟨(d', w), rfl, h1.next ?_, by rw [ew, h2, hp, sum_range_succ, ev, eq, Nat.add_assoc], by dsimp only; omega⟩
      rw [hd', Nat.zero_add, Array.set_val_eq]; exact .set (by simp; omega) ev.symm
    · unfold Sums.digits_loop.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
  dsimp only at *
  step as ⟨t, ht, _⟩
  have et : t.val = u.val / 2 ^ 124 := by rw [ht, Nat.shiftRight_eq_div_pow]
  step as ⟨t', ht'⟩
  have et' : t'.val = u.val / 2 ^ 124 := by rw [ht', cast_down (by omega), et]
  step as ⟨r, hr⟩
  have st : Patch d.val r.val 3 1 fun _ v => v = t' := by rw [hr, Array.set_val_eq]; exact .set (by simp) rfl
  have rd : ∀ c < k, r.val[c]! = s.values.val[n * c + i.val]! := fun c hc => (st.2.2 c (by omega)).trans (h1.2.1 c (by omega) (by omega))
  have l3 : r.val[3]! = t' := st.2.1 3 le_rfl (by omega)
  refine ⟨fun c hc => rd c hc ▸ h c hc, fun c h4 h5 => ?_, ?_, by rw [l3]; omega⟩
  · rw [st.2.2 c (by omega), h1.2.2 c (by omega)]; interval_cases c <;> rfl
  · rw [l3, et', h2, excess]; congr 2; exact sum_congr rfl fun c hc => by rw [rd c (mem_range.1 hc)]
theorem at'_smul {R : Type} [CommRing R] (d : ℕ) (u : R) (x : ℕ → R) (w : R) : at' d (fun i => u * x i) w = u * at' d x w := by
  simp only [at', mul_sum, mul_assoc]
theorem back_spec {s e k n x} (hs : SumsAre s e k n x) : Sums.back s ⦃ r => r.primes.val = k ∧ r.len.val = n ∧
    r.values.val.length = k * n ∧ ∀ c < k, ∀ i < n, (r.values.val[n * c + i]!).val < aux c ∧
      ((r.values.val[n * c + i]!).val : ZMod (aux c)) * cof k c = x i ⦄ := by
  have k3 := hs.shape.2.2.2; have nl := hs.shape.2.2.1; have hl := hs.length; have hk0 := hs.primes; have l0 := hs.len; have hd := hs.degree
  obtain ⟨m, hm⟩ := hs.shape.2.1
  have d0 : 0 < 2 ^ e := by positivity
  have quot : s.len.val / s.degree.val = m := by rw [l0, hd, hm, Nat.mul_div_cancel_left _ d0]
  have kn : k * n ≤ 3 * n := Nat.mul_le_mul_right _ k3
  have cm : m * 2 ^ e = n := by rw [hm, Nat.mul_comm]
  set P := RowsMeet n fun c i a => a * cof k c = x i
  unfold Sums.back
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch s.values.val r.val 0 (n * s.primes.val) P) ?_ fun r hr => (spec_ok _).2
      ⟨hk0, l0, hr.1.trans hl, fun c hc i hi => hr.rows c (hk0 ▸ hc) i hi⟩
  unfold Sums.back_loop0
  refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True) P 0 n _ _ _ s.values trivial
    (fun c it it' u hc hn _ hl' old => ?_) fun it it' u hn _ h => ?_
  · unfold Sums.back_loop0.body
    simp only [hn, bind_tc_ok]
    have := row_le (n := n) (hk0 ▸ hc : c.val < k)
    refine aux_bind (by omega) fun t T => ?_
    have pr := T.prime; have := T.range
    refine spec_bind (cofactor_spec _ (by simpa using hk0 ▸ k3) c _ (by omega)) fun f hf => ?_
    dsimp only at hf
    rw [pr, hk0] at hf
    have := Nat.mod_lt (cof k c.val) (show 0 < aux c.val by omega)
    step as ⟨i4, a4⟩
    step as ⟨i5, a5⟩
    have e4 : i4.val = f.val := a4 ▸ cast_up f
    have : 2 ^ e ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hs.shape.1.2
    have e5 : i5.val = 2 ^ e := by rw [a5, UScalar.cast_val_eq, hd]; exact Nat.mod_eq_of_lt (b := 2 ^ 128) (by omega)
    have : i4.val * i5.val ≤ 2 ^ 61 * 2 ^ 14 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i6, a6⟩
    step as ⟨i7, a7⟩
    have e7 : i7.val = aux c.val := a7 ▸ (cast_up _).trans pr
    step as ⟨w, hw⟩
    have := Nat.mod_lt i6.val (show 0 < i7.val by omega)
    step as ⟨i8, a8⟩
    have e8 : i8.val = w.val := a8 ▸ cast_down (by omega)
    step as ⟨i9, a9⟩
    refine spec_bind (power_spec _ _ _ (by omega)) fun i10 a10 => ?_
    step as ⟨i11, a11⟩
    refine spec_bind (power_spec _ _ _ (by omega)) fun i12 a12 => ?_
    step as ⟨i13, a13⟩
    have e11 : i11.val = i10.val := a11 ▸ cast_up _
    have e13 : i13.val = i12.val := a13 ▸ cast_up _
    have : i11.val * i13.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (e11 ▸ i10.bv.isLt) (e13 ▸ i12.bv.isLt)
    step as ⟨i14, a14⟩
    step as ⟨i15, a15⟩
    have e15 : i15.val = aux c.val := a15 ▸ (cast_up _).trans pr
    step as ⟨i16, a16⟩
    have := Nat.mod_lt i14.val (show 0 < i15.val by omega)
    step as ⟨sc, hsc⟩
    have esc : sc.val = i16.val := hsc ▸ cast_down (by omega)
    have key : (sc.val : ZMod (aux c.val)) * (cof k c.val * 2 ^ e) = 2 ^ 64 := by
      have := fermat k3 (show c.val < 3 by omega) e
      rw [show aux c.val - 1 = aux c.val - 2 + 1 by omega, pow_succ] at this
      rw [esc, a16, e15, ZMod.natCast_mod, a14, e11, e13, a10, a12, pr, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow,
        e8, hw, e7, ZMod.natCast_mod, a6, e4, e5, hf, Nat.cast_mul, ZMod.natCast_mod, a9, pr, Nat.cast_pow, Nat.cast_pow, mul_right_comm]
      exact (congrArg (· * _) this).trans (one_mul _)
    step as ⟨q1, hq1⟩
    rw [quot] at hq1
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch u.val r.val (n * c.val) (2 ^ e * q1.val) P) ?_ fun r hr =>
      (spec_ok _).2 ⟨r, rfl, by rw [Nat.zero_add]; rwa [hq1, ← hm] at hr⟩
    unfold Sums.back_loop0_loop0
    refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True) P (n * c.val) (2 ^ e) _ _ _ u trivial
      (fun r it it' u' hr hn _ hl'' old' => ?_) fun it it' u hn _ h => ?_
    · unfold Sums.back_loop0_loop0.body
      simp only [hn, bind_tc_ok, aux_deref_mut_eq]
      have b1 := row_le (n := 2 ^ e) (hq1 ▸ hr : r.val < m)
      have f3 : s.degree.val * r.val = 2 ^ e * r.val := by rw [hd]
      have f4 : s.len.val * c.val = n * c.val := by rw [l0]
      step as ⟨j2, b2⟩
      step as ⟨j3, b3⟩
      step as ⟨st, hst⟩
      step as ⟨en, hen⟩
      step as ⟨el, back, t1, t2, t3⟩
      obtain ⟨v, hv⟩ := (aux_two_unit c.val).exists_right_inv
      have hel : Loose (aux c.val) (2 * aux c.val) el.val (2 ^ e) fun j =>
          at' (2 ^ e) (fun i => v * (x (2 ^ e * r.val + i) : ZMod (aux c.val))) (pointOf (auxRoot c.val) e j) := by
        refine ⟨by scalar_tac, fun j hj => ?_⟩
        have was := hs.holds c (hk0 ▸ hc) (2 ^ e * r.val + j) (by omega)
        rw [t1, sliced_at (by omega), old' _ (by omega), old _ (by omega), show st.val + j = n * c.val + (2 ^ e * r.val + j) by omega]
        refine ⟨by omega, ?_⟩
        beta_reduce
        rw [at'_smul, ← transform_one hj, ← was.2, mul_comm v, mul_assoc, hv, mul_one]
      refine aux_bind (by omega) fun t1' T1 => spec_bind (backward_spec T1 hs.shape.1 el hel) fun y hy => ?_
      refine aux_bind (by omega) fun t2' T2 => spec_bind (scale_spec T2 y sc (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hy.1] at hz
      rw [t3, show st.val = n * c.val + 2 ^ e * r.val by omega]
      refine Patch.vec hz.1 (by omega) fun j hj => ?_
      rw [Nat.add_assoc]
      refine (RowsMeet.at (by omega)).2 ⟨(hz.2 j hj).1, ?_⟩
      rw [(hz.2 j hj).2]
      beta_reduce
      rw [(hy.2 j hj).2]
      linear_combination (v * x (2 ^ e * r.val + j)) * key + (x (2 ^ e * r.val + j) : ZMod (aux c.val)) * hv
    · unfold Sums.back_loop0_loop0.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · unfold Sums.back_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Refine.MoulinUnaided.Ring
