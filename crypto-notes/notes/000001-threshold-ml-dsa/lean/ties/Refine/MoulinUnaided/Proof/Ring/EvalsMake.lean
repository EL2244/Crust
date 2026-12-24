import Refine.MoulinUnaided.Proof.Ring.EvalsBase
/-! # src/ring/evals.rs: forming, raising and multiplying elements -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

theorem at'_congr {R : Type} [CommRing R] {d : ℕ} {x y : ℕ → R} (h : ∀ i < d, x i = y i) (w : R) : at' d x w = at' d y w :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
/-- The words of rows, one for each prime, meet P. -/
def RowsMeet (n : ℕ) (f : (c : ℕ) → ℕ → ZMod (aux c) → Prop) (j : ℕ) (v : U64) : Prop :=
  v.val < aux (j / n) ∧ f (j / n) (j % n) (v.val : ZMod (aux (j / n)))
theorem RowsMeet.at {n c i f v} (hi : i < n) : RowsMeet n f (n * c + i) v ↔ v.val < aux c ∧ f c i (v.val : ZMod (aux c)) := by
  unfold RowsMeet
  have := at_row (c := c) hi
  generalize (n * c + i) / n = c', (n * c + i) % n = i' at this
  obtain ⟨rfl, rfl⟩ := this; rfl
theorem Patch.rows {l l' : List U64} {n k f} (h : Patch l l' 0 (n * k) (RowsMeet n f)) (c : ℕ) (hc : c < k) (i : ℕ) (hi : i < n) :
    (l'[n * c + i]!).val < aux c ∧ f c i ((l'[n * c + i]!).val : ZMod (aux c)) :=
  (RowsMeet.at hi).1 (h.2.1 _ (Nat.zero_le _) (by have := row_le (n := n) hc; rw [Nat.mul_comm k] at this; omega))

theorem lift_loop {t p psi} (ht : NttIs t p psi) (src : Slice I64) (dst : Slice U64) (d : Usize) (hs : src.val.length = d.val)
    (hd : dst.val.length = d.val) (small : ∀ i < d.val, |(src.val[i]!).val| < 2 ^ 61) (big : 2 ^ 60 < p) :
    Evals.in_rows_loop0_loop0 ⟨0#usize, d⟩ t src dst ⦃ r => r.1 = t ∧ Loose p (4 * p) r.2.val d.val fun i => ((src.val[i]!).val : ℤ) ⦄ := by
  unfold Evals.in_rows_loop0_loop0
  refine cells (·.val) (fun _ => True) (fun i v => v.val < 4 * p ∧ (v.val : ZMod p) = ((src.val[i]!).val : ℤ)) _ _ d dst trivial
    (fun e it it' s he hn _ hl _ => ?_) hd.ge fun it it' s hn _ h => ?_
  · unfold Evals.in_rows_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    have := ht.prime; have := ht.range; have hx := abs_lt.1 (small e he)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    have e1 : src.val[e.val]! = a := by rw [ha, getElem!_pos]
    rw [e1] at hx
    have e2 : (v.val : ℤ) = a.val + 2 * p := by
      simp only [hv, hb, core.num.U64.wrapping_add_val_eq, IScalar.hcast_val_eq, UScalar.size, UScalarTy.numBits, hc]
      omega
    refine ⟨s', v, rfl, by simp [hs'], by omega, ?_⟩
    rw [e1, ← Int.cast_natCast, e2]; simp
  · unfold Evals.in_rows_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h.1.trans hd, fun i hi => h.2.1 i (by omega) (by omega)⟩
theorem aux_two_unit (c : ℕ) : IsUnit ((2 : ZMod (aux c)) ^ 64) :=
  ((ZMod.isUnit_iff_coprime 2 (aux c)).2 (by unfold aux; split <;> norm_num)).pow _
theorem times_row (c : Usize) (hc : c.val < 3) {n} {x y out : Slice U64} {a b : ℕ → ZMod (aux c.val)} (hx : Loose _ (aux c.val) x.val n a)
    (hy : Loose _ (aux c.val) y.val n fun i => 2 ^ 64 * b i) (ho : out.val.length = n) (m : Usize) (hm : m.val = n) :
    Evals.times_loop0_loop0 ⟨0#usize, m⟩ c x y out ⦃ r => Loose _ (aux c.val) r.val n fun i => a i * b i ⦄ := by
  unfold Evals.times_loop0_loop0
  refine cells (·.val) (fun _ => True) (fun i v => v.val < aux c.val ∧ (v.val : ZMod (aux c.val)) = a i * b i) _ _ m out trivial
    (fun e it it' s he hn _ hl _ => ?_) (by omega) fun it it' s hn _ h => ?_
  · unfold Evals.times_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    have := hx.1; have := hy.1
    refine aux_bind hc fun t T => ?_
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have h1 := get_of hu ▸ hx.2 e (by omega)
    have h2 := get_of hv ▸ hy.2 e (by omega)
    have := wide_lt h1.1 h2.1 (aux_range _).2
    refine spec_bind (wide_spec u v) fun z hz => spec_bind (reduce_spec T z (by omega)) fun r hr => ?_
    step as ⟨s', hs'⟩
    refine ⟨s', r, rfl, by simp [hs'], hr.1, (aux_two_unit c).mul_right_cancel ?_⟩
    rw [hr.2, hz, Nat.cast_mul, h1.2, h2.2]; ring
  · unfold Evals.times_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans ho, fun i hi => h.2.1 i (by omega) (by omega)⟩
/-- One element of degree 2^e at place r of a vector, modulo prime c. -/
theorem transform_one {c e r j : ℕ} (hj : j < 2 ^ e) (x : ℕ → ℤ) : transform c e 1 x (2 ^ e * r + j) =
    at' (2 ^ e) (fun i => (x (2 ^ e * r + i) : ZMod (aux c))) (pointOf (auxRoot c) e j) := by
  have := at_row (c := r) hj
  simp only [transform, Nat.mul_one, Nat.one_mul, Nat.mod_one, Nat.add_zero, Nat.div_one, this.1, this.2]
theorem aux_root (c : ℕ) : auxRoot c ^ 2 ^ 14 = -1 := by
  match c with
  | 0 => exact aux_root0
  | 1 => exact aux_root1
  | _ + 2 => exact aux_root2
theorem at'_mul {c e j : ℕ} (he : e ≤ 14) (x y : ℕ → ℤ) :
    at' (2 ^ e) (fun i => (x i : ZMod (aux c))) (pointOf (auxRoot c) e j) * at' (2 ^ e) (fun i => (y i : ZMod (aux c))) (pointOf (auxRoot c) e j) =
      at' (2 ^ e) (fun i => ((nega (2 ^ e) x y i : ℤ) : ZMod (aux c))) (pointOf (auxRoot c) e j) := by
  rw [← at'_nega (pointOf_pow (aux_root c) he j)]
  exact at'_congr (fun i _ => (nega_map (Int.castRingHom (ZMod (aux c))) (2 ^ e) x y i).symm) _
variable [X : Ext]
theorem in_rows_spec {e w n : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (hw : 0 < w) (d rows : Usize) (hd : d.val = 2 ^ e * w) (hr : rows.val = 2 ^ e)
    (bits : U32) (hb : bits.val ≤ 181) (l : Slice I64) {x} (hl : Ints l.val n x) (hn : 2 ^ e * w ∣ n ∧ 0 < n ∧ n < 2 ^ 26)
    (small : ∀ i < n, |x i| < 2 ^ 61) :
    Evals.in_rows d rows bits l ⦃ v => EvalsAre v e w (primesFor bits.val) 0 n x ⦄ := by
  obtain ⟨⟨m, hm⟩, n0, nl⟩ := id hn
  rw [← hd] at hm
  have d0 : 0 < d.val := Nat.pos_of_mul_pos_right (hm ▸ n0)
  have m0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ n0)
  have len : (Slice.len l).val = n := by simpa using hl.1
  have quot : n / d.val = m := by rw [hm, Nat.mul_div_cancel_left _ d0]
  have mn : m ≤ n := hm ▸ Nat.le_mul_of_pos_left _ d0
  unfold Evals.in_rows
  dsimp only
  generalize Slice.len l = L at len ⊢
  step with primes_for_spec as ⟨k, hk, k3⟩
  have kn : k.val * n ≤ 3 * n := Nat.mul_le_mul_right _ k3
  have km : k.val * m ≤ 3 * m := Nat.mul_le_mul_right _ k3
  step as ⟨i, hi⟩
  step as ⟨v, hv, hv'⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨q, hq⟩
  rw [len, quot] at hq
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch v.val r.val 0 (d.val * z.val)
    (RowsMeet n fun c i a => a = transform c e w x i)) ?_ fun r hr => (spec_ok _).2 ?_
  · unfold Evals.in_rows_loop0
    refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True) (RowsMeet n fun c i a => a = transform c e w x i) 0 d.val _ _ z v trivial (fun g it it' s hg hn _ hl' _ => ?_)
      fun it it' s hn _ h => ?_
    · unfold Evals.in_rows_loop0.body
      simp only [hn, bind_tc_ok, aux_deref_mut_eq]
      have gc : g.val / m < k.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hq, ← hz]; exact hg)
      have gm : g.val % m < m := Nat.mod_lt _ m0
      have b1 : d.val * (g.val % m) + d.val ≤ n := by have := row_le (n := d.val) gm; rw [hm, Nat.mul_comm d.val m]; exact this
      have b2 : d.val * g.val + d.val ≤ k.val * n := by
        have := row_le (n := d.val) hg; rw [hz, hq] at this; rw [hm]; nlinarith
      refine spec_bind aux_spec fun A hA => ?_
      step as ⟨q1, hq1⟩
      rw [len, quot] at hq1
      step as ⟨c, hc⟩
      rw [hq1] at hc
      step as ⟨t, ht⟩
      have T : NttIs t (aux c.val) (auxRoot c.val) := by
        have := hA c (by omega)
        rwa [getElem!_pos _ _ (by simp; omega), ← ht] at this
      step as ⟨q2, hq2⟩
      rw [len, quot] at hq2
      step as ⟨o, ho⟩
      rw [hq2] at ho
      have : d.val * o.val ≤ n := by rw [ho]; omega
      step as ⟨st, hst⟩
      rw [ho] at hst
      step as ⟨en, hen⟩
      have := hl.1
      step as ⟨src, s1, s2⟩
      step as ⟨a, ha⟩
      step as ⟨g1, hg1⟩
      have e1 : d.val * g1.val = d.val * g.val + d.val := by rw [hg1, Nat.mul_succ]
      step as ⟨b, hb'⟩
      have : s.val.length = k.val * n := by rw [hl', ← len, ← hi]; exact hv'
      step as ⟨dst, back, t1, t2, t3⟩
      have rd : ∀ i < d.val, (src.val[i]!).val = x (st.val + i) := fun i hi => by
        rw [s1, sliced_at (by omega), hl.2 _ (by omega)]
      refine spec_bind (lift_loop T src dst d (by scalar_tac) (by scalar_tac)
        (fun i hi => by rw [rd i hi]; exact small _ (by omega)) (aux_range _).1) ?_
      rintro ⟨_, u⟩ ⟨rfl, hu⟩
      refine spec_bind (forward_spec T he hw rows hr u (hd ▸ hu)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [t3, Nat.zero_add, ← ha]
      refine Patch.vec (hy.1.trans hd.symm) (by omega) fun j hj => ?_
      have e2 : a.val + j = n * c.val + (st.val + j) := by
        rw [ha, hst, hc, hm, Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, Nat.div_add_mod]
      rw [e2, RowsMeet.at (by omega)]
      refine ⟨(hy.2 j (hd ▸ hj)).1, (hy.2 j (hd ▸ hj)).2.trans ?_⟩
      have := at_row (c := g.val % m) hj
      have e3 : (st.val + j) % w = j % w := by rw [hst, hd, Nat.mul_assoc, Nat.mul_comm w, ← Nat.mul_assoc, Nat.mul_comm _ w, Nat.mul_add_mod]
      rw [transform, ← hd, e3, hst, this.1, this.2, ← hst]
      refine at'_congr (fun i hi => ?_) _
      have : w * i + j % w < d.val := by
        have := row_le (n := w) hi; have := Nat.mod_lt j hw; omega
      rw [rd _ this, Nat.add_assoc]
    · unfold Evals.in_rows_loop0.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · have e : d.val * z.val = n * k.val := by rw [hz, hq, hm]; ring
    rw [e] at hr
    refine ⟨hd, len, hk, ⟨he, hw, hn.1, nl, hk ▸ k3⟩, ?_, fun c hc i hi' => ?_⟩
    · rw [← hk, ← len, ← hi]; exact hr.1.trans hv'
    · simpa using hr.rows c (hk ▸ hc) i hi'
theorem evals_of {e n : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (d : Usize) (hd : d.val = 2 ^ e) (bits : U32) (hb : bits.val ≤ 181)
    (l : Slice I64) {x} (hl : Ints l.val n x) (hn : 2 ^ e ∣ n ∧ 0 < n ∧ n < 2 ^ 26) (small : ∀ i < n, |x i| < 2 ^ 61) :
    Evals.of d bits l ⦃ v => EvalsAre v e 1 (primesFor bits.val) 0 n x ⦄ := by
  unfold Evals.of
  exact in_rows_spec he one_pos d d (by simpa using hd) hd bits hb l hl (by simpa using hn) small
theorem evals_of_parts {w n : ℕ} (hw : 0 < w) (d : Usize) (hd : d.val = 128 * w) (bits : U32) (hb : bits.val ≤ 181)
    (l : Slice I64) {x} (hl : Ints l.val n x) (hn : 128 * w ∣ n ∧ 0 < n ∧ n < 2 ^ 26) (small : ∀ i < n, |x i| < 2 ^ 61) :
    Evals.of_parts d bits l ⦃ v => EvalsAre v 7 w (primesFor bits.val) 0 n x ⦄ := by
  unfold Evals.of_parts
  exact in_rows_spec (by omega) hw d _ (by simpa using hd) (by simp [ring.BASE]) bits hb l hl (by simpa using hn) small
theorem raised_spec {v e w k n x} (h : EvalsAre v e w k 0 n x) : Evals.raised v ⦃ r => EvalsAre r e w k 1 n x ⦄ := by
  have k3 := h.shape.2.2.2.2; have nl := h.shape.2.2.2.1; have hl := h.length; have hk := h.primes; have hn' := h.len
  unfold Evals.raised
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch v.values.val r.val 0 (n * v.primes.val)
    (RowsMeet n fun c i a => a = 2 ^ (64 * 1) * transform c e w x i)) ?_ fun r hr => (spec_ok _).2
      ⟨h.degree, h.len, h.primes, h.shape, hr.1.trans hl, fun c hc i hi => hr.rows c (hk ▸ hc) i hi⟩
  unfold Evals.raised_loop
  refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True) (RowsMeet n fun c i a => a = 2 ^ (64 * 1) * transform c e w x i)
    0 n _ _ _ v.values trivial (fun c it it' s hc hn _ hl' old => ?_) fun it it' s hn _ h => ?_
  · unfold Evals.raised_loop.body
    simp only [hn, bind_tc_ok, aux_deref_mut_eq]
    have := row_le (n := n) (hk ▸ hc : c.val < k)
    have : k * n ≤ 3 * n := Nat.mul_le_mul_right _ k3
    refine aux_bind (by omega) fun t T => ?_
    have := T.prime; have := T.range
    refine spec_bind (power_spec _ _ _ (by omega)) fun f hf => aux_bind (by omega) fun t' T' => ?_
    have e0 : v.len.val * c.val = n * c.val := by rw [hn']
    step as ⟨a, ha⟩
    step as ⟨c1, hc1⟩
    have e1 : v.len.val * c1.val = n * c.val + n := by rw [hc1, hn', Nat.mul_succ]
    step as ⟨b, hb⟩
    step as ⟨u, back, t1, t2, t3⟩
    have lu : u.val.length = n := by scalar_tac
    refine spec_bind (scale_spec T' u f (by rw [hf, T.prime]; exact Nat.mod_lt _ (by omega))) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [t3, Nat.zero_add, ha, e0]
    refine Patch.vec (hy.1.trans lu) (by omega) fun j hj => (RowsMeet.at hj).2 ⟨(hy.2 j (lu ▸ hj)).1, (hy.2 j (lu ▸ hj)).2.trans ?_⟩
    beta_reduce
    rw [t1, sliced_at (by omega), ha, e0, old _ (by omega), (h.holds c (hk ▸ hc) j hj).2, hf, T.prime, ZMod.natCast_mod]
    rw [Nat.mul_zero, pow_zero, one_mul, mul_comm, Nat.cast_pow]; rfl
  · unfold Evals.raised_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem evals_times {u v e k k' x y} (hu : EvalsAre u e 1 k 0 (2 ^ e) x) (hv : EvalsAre v e 1 k' 1 (2 ^ e) y) (hk : k ≤ k') :
    Evals.times u v ⦃ r => EvalsAre r e 1 k 0 (2 ^ e) (nega (2 ^ e) x y) ⦄ := by
  have k3 := hu.shape.2.2.2.2; have nl := hu.shape.2.2.2.1; have hk1 := hu.primes; have hk2 := hv.primes
  have l1 := hu.len; have l2 := hv.len
  have kn : k * 2 ^ e ≤ 3 * 2 ^ e := Nat.mul_le_mul_right _ k3
  have e0 : u.primes.val * u.len.val = k * 2 ^ e := by rw [hk1, l1]
  unfold Evals.times
  step
  step
  step as ⟨i, hi⟩
  step as ⟨z, hz, hz'⟩
  simp only [secret_new, bind_tc_ok]
  have lz : z.val.length = k * 2 ^ e := by scalar_tac
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch z.val r.val 0 (2 ^ e * u.primes.val)
    (RowsMeet (2 ^ e) fun c i a => a = 2 ^ (64 * 0) * transform c e 1 (nega (2 ^ e) x y) i)) ?_ fun r hr => (spec_ok _).2
      ⟨hu.degree, hu.len, hu.primes, hu.shape, hr.1.trans lz, fun c hc i hi => hr.rows c (hk1 ▸ hc) i hi⟩
  unfold Evals.times_loop0
  refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True)
    (RowsMeet (2 ^ e) fun c i a => a = 2 ^ (64 * 0) * transform c e 1 (nega (2 ^ e) x y) i)
    0 (2 ^ e) _ _ _ z trivial (fun c it it' s hc hn _ hl' _ => ?_) fun it it' s hn _ h => ?_
  · unfold Evals.times_loop0.body
    simp only [hn, bind_tc_ok, aux_deref_mut_eq]
    have := row_le (n := 2 ^ e) (hk1 ▸ hc : c.val < k)
    refine spec_bind (evals_row hu c (by omega)) fun p hp => spec_bind (evals_row hv c (by omega)) fun q hq => ?_
    have e0 : u.len.val * c.val = 2 ^ e * c.val := by rw [l1]
    step as ⟨a, ha⟩
    step as ⟨c1, hc1⟩
    have e1 : u.len.val * c1.val = 2 ^ e * c.val + 2 ^ e := by rw [hc1, l1, Nat.mul_succ]
    step as ⟨b, hb⟩
    step as ⟨o, back, t1, t2, t3⟩
    have lo : o.val.length = 2 ^ e := by scalar_tac
    refine spec_bind (times_row c (by omega) hp hq lo _ (by simpa using lo)) fun y' hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [t3, Nat.zero_add, ha, e0]
    refine Patch.vec hy.1 (by omega) fun j hj => (RowsMeet.at hj).2 ⟨(hy.2 j hj).1, (hy.2 j hj).2.trans ?_⟩
    have := fun z => transform_one (c := c.val) (r := 0) hj z
    simp only [Nat.mul_zero, Nat.zero_add] at this
    simp only [this, Nat.mul_zero, pow_zero, one_mul, at'_mul hu.shape.1.2]
  · unfold Evals.times_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem sums_zero {e : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (d : Usize) (hd : d.val = 2 ^ e) (bits : U32) (hb : bits.val ≤ 181)
    (n : Usize) (hn : 2 ^ e ∣ n.val ∧ n.val < 2 ^ 26) :
    Sums.zero d bits n ⦃ s => SumsAre s e (primesFor bits.val) n.val 0 ⦄ := by
  unfold Sums.zero
  step with primes_for_spec as ⟨k, hk, k3⟩
  have : k.val * n.val ≤ 3 * n.val := Nat.mul_le_mul_right _ k3
  step as ⟨i, hi⟩
  step as ⟨v, hv, hv'⟩
  simp only [secret_new, bind_tc_ok]
  refine (spec_ok _).2 ⟨hd, rfl, hk, ⟨he, hn.1, hn.2, hk ▸ k3⟩, by rw [← hk, ← hi]; exact hv', fun c hc j hj => ?_⟩
  have := row_le (n := n.val) (hk ▸ hc : c < k.val)
  have e : v.val[n.val * c + j]! = 0#u64 := by rw [hv, getElem!_pos _ _ (by simp; omega)]; simp
  have := aux_range c
  exact ⟨by rw [e]; simp; omega, by rw [e]; simp [transform, at']⟩
/-- A row may be replaced by values below the prime. -/
theorem sums_row_mut {s e k n x} (h : SumsAre s e k n x) (c : Usize) (hc : c.val < k) :
    Sums.row_mut s c ⦃ r => r.1.val = (s.values.val.drop (n * c)).take n ∧ ∀ l : Slice U64, l.val.length = n →
      (r.2 l).values.val = s.values.val.take (n * c) ++ l.val ++ s.values.val.drop (n * (c + 1)) ∧
      (r.2 l).degree = s.degree ∧ (r.2 l).len = s.len ∧ (r.2 l).primes = s.primes ⦄ := by
  have k3 := h.shape.2.2.2; have nl := h.shape.2.2.1; have hl := h.length; have l1 := h.len
  have := row_le (n := n) hc
  have : k * n ≤ 3 * n := Nat.mul_le_mul_right _ k3
  have e0 : s.len.val * c.val = n * c.val := by rw [l1]
  unfold Sums.row_mut
  simp only [bind_tc_ok, aux_deref_mut_eq]
  step as ⟨a, ha⟩
  step as ⟨c1, hc1⟩
  have e1 : s.len.val * c1.val = n * c.val + n := by rw [hc1, l1, Nat.mul_succ]
  step as ⟨b, hb⟩
  step as ⟨o, back, t1, t2, t3⟩
  refine ⟨by rw [t1, List.slice, ha, hb, e0, e1, Nat.add_sub_cancel_left], fun l ll => ?_⟩
  rw [t3, setSlice_val, List.setSlice!, ha, e0, show min l.val.length (s.values.val.length - n * c.val) = n by omega,
    List.take_of_length_le (l := l.val) ll.le, Nat.mul_succ]
end Refine.MoulinUnaided.Ring
