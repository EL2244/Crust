import Refine.MoulinUnaided.Proof.Ring.EvalsRows
/-! # src/ring/evals.rs: products of matrices and vectors -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

theorem at'_add {R : Type} [CommRing R] (d : ℕ) (x y : ℕ → R) (w : R) : at' d (fun i => x i + y i) w = at' d x w + at' d y w := by
  simp only [at', add_mul, sum_add_distrib]
theorem at'_sum {R : Type} [CommRing R] (d : ℕ) (s : Finset ℕ) (x : ℕ → ℕ → R) (w : R) :
    at' d (fun i => ∑ j ∈ s, x j i) w = ∑ j ∈ s, at' d (x j) w := by
  simp only [at', sum_mul]; exact sum_comm
theorem transform_product {c e cols r i : ℕ} (he : e ≤ 14) (hi : i < 2 ^ e) (x A y : ℕ → ℤ) :
    transform c e 1 (x + matVec (2 ^ e) cols A y) (2 ^ e * r + i) = transform c e 1 x (2 ^ e * r + i) +
      ∑ j ∈ range cols, transform c e 1 A (2 ^ e * cols * r + (2 ^ e * j + i)) * transform c e 1 y (2 ^ e * j + i) := by
  have e1 (j) : 2 ^ e * cols * r + (2 ^ e * j + i) = 2 ^ e * (cols * r + j) + i := by ring
  simp only [e1, transform_one hi, at'_mul he, ← at'_sum, ← at'_add]
  refine at'_congr (fun t ht => ?_) _
  have := at_row (c := r) ht
  simp only [Pi.add_apply, matVec, this.1, this.2]; push_cast; rfl
theorem transform_part {c w a j t : ℕ} (hj : j < 128) (ht : t < w) (x : ℕ → ℤ) : transform c 7 w x (w * (128 * a + j) + t) =
    at' (2 ^ 7) (fun u => (x (128 * w * a + w * u + t) : ZMod (aux c))) (pointOf (auxRoot c) 7 j) := by
  have h1 : w * j + t < 2 ^ 7 * w := by have := row_le (n := w) hj; omega
  have h2 := at_row (c := a) h1
  have h3 := at_row (c := j) ht
  have h4 := at_row (c := 128 * a + j) ht
  rw [transform, h4.2, show w * (128 * a + j) + t = 2 ^ 7 * w * a + (w * j + t) by ring, h2.1, h2.2, h3.1]; rfl
theorem transform_inner {c w m r j : ℕ} (hj : j < 128) (x A y : ℕ → ℤ) :
    transform c 7 1 (x + innerParts w (128 * w * m) A y) (128 * r + j) = transform c 7 1 x (128 * r + j) +
      ∑ a ∈ range m, ∑ t ∈ range w, transform c 7 w A (128 * w * m * r + (w * (128 * a + j) + t)) *
        transform c 7 w y (w * (128 * a + j) + t) := by
  have e0 := fun z => transform_one (c := c) (e := 7) (r := r) hj z
  have e1 (a t) : 128 * w * m * r + (w * (128 * a + j) + t) = w * (128 * (m * r + a) + j) + t := by ring
  rw [show 2 ^ 7 * r = 128 * r from rfl] at e0
  rw [e0, e0, sum_congr rfl fun a _ => sum_congr rfl fun t ht => by
    rw [e1, transform_part hj (mem_range.1 ht), transform_part hj (mem_range.1 ht), at'_mul (by norm_num)]]
  simp only [← at'_sum, ← at'_add]
  refine at'_congr (fun u hu => ?_) _
  have := at_row (n := 128) (c := r) hu
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [innerParts]
  simp only [Pi.add_apply, innerParts, this.1, this.2, Nat.mul_div_cancel_left _ (show 0 < 128 * w by omega)]
  push_cast
  refine congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun t _ => congrArg _ (congrFun (congrArg₂ _ (funext fun v => ?_) rfl) _))
  congr 1; ring
theorem sum_mod {M : Type} [AddCommMonoid M] (g : ℕ → M) {j : ℕ} (hj : j < 128) : ∀ m,
    ∑ ρ ∈ range (128 * m), (if ρ % 128 = j then g ρ else 0) = ∑ a ∈ range m, g (128 * a + j)
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_mod g hj m, sum_range_succ _ m, sum_eq_single_of_mem j (mem_range.2 hj)]
    · rw [if_pos (at_row hj).2]
    · exact fun b hb ne => if_neg fun e => ne ((at_row (mem_range.1 hb)).2.symm.trans e)
variable [X : Ext]
theorem add_product_spec {s M v e k k₁ k₂ n cols x A y} (hs : SumsAre s e k n x) (hc : 0 < cols)
    (hM : EvalsAre M e 1 k₁ 0 (n * cols) A) (hv : EvalsAre v e 1 k₂ 0 (2 ^ e * cols) y) (hk : k ≤ k₁ ∧ k ≤ k₂) :
    Sums.add_product s M v ⦃ r => SumsAre r e k n (x + matVec (2 ^ e) cols A y) ⦄ := by
  have k3 := hs.shape.2.2.2; have nl := hs.shape.2.2.1; have hl := hs.length; have hk0 := hs.primes; have l0 := hs.len
  have l1 := hM.len; have l2 := hv.len; have k1 := hM.primes; have k2 := hv.primes; have nc := hM.shape.2.2.2.1; have hd := hs.degree
  obtain ⟨m, hm⟩ := hs.shape.2.1
  have d0 : 0 < 2 ^ e := by positivity
  have quot : s.len.val / s.degree.val = m := by rw [l0, hd, hm, Nat.mul_div_cancel_left _ d0]
  have e0 : m * v.len.val = n * cols := by rw [l2, hm]; ring
  have kn : k * n ≤ 3 * n := Nat.mul_le_mul_right _ k3
  have wide : 2 ^ e ≤ 2 ^ e * cols := Nat.le_mul_of_pos_right _ hc
  set P := RowsMeet n fun c i a => a * 2 ^ 64 = transform c e 1 (x + matVec (2 ^ e) cols A y) i
  let J (o : alloc.vec.Vec U128) : Prop := 2 ^ e < v.len.val → o.val.length = 2 ^ e ∧ ∀ i < 2 ^ e, (o.val[i]!).val = 0
  unfold Sums.add_product
  step as ⟨q, hq⟩
  rw [quot] at hq
  have := hq ▸ e0
  step as ⟨q', hq'⟩
  step
  step
  step
  refine spec_bind (Pₘ := fun z => 2 ^ e < v.len.val → z.val = 2 ^ e) ?_ fun z hz => ?_
  · split
    · exact (spec_ok _).2 fun _ => hd
    · exact (spec_ok _).2 fun h => by scalar_tac
  step as ⟨o, ho, ho'⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch s.values.val r.val 0 (n * s.primes.val) P) ?_ fun r hr => (spec_ok _).2
      ⟨hs.degree, hs.len, hs.primes, hs.shape, hr.1.trans hl, fun c hc i hi => hr.rows c (hk0 ▸ hc) i hi⟩
  unfold Sums.add_product_loop0
  refine blocks (fun s : alloc.vec.Vec U64 × alloc.vec.Vec U128 => s.1.val) (fun s => J s.2) P 0 n _ _ _ (s.values, o)
    (fun h => ⟨by scalar_tac, fun i hi => by rw [ho, getElem!_pos _ _ (by simp; scalar_tac)]; simp⟩)
    (fun c it it' ⟨u, o⟩ hc hn hJ hl' old => ?_) fun it it' ⟨u, o⟩ hn _ h => ?_
  · unfold Sums.add_product_loop0.body
    simp only [hn, bind_tc_ok]
    dsimp only at *
    have := row_le (n := n) (hk0 ▸ hc : c.val < k)
    step as ⟨q1, hq1⟩
    rw [quot] at hq1
    refine spec_bind (Pₘ := fun r => J r.2 ∧ Patch u.val r.1.val (n * c.val) (2 ^ e * q1.val) P) ?_ fun ⟨r1, r2⟩ hr => (spec_ok _).2
      ⟨(r1, r2), rfl, hr.1, by rw [Nat.zero_add]; have := hr.2; rwa [hq1, ← hm] at this⟩
    unfold Sums.add_product_loop0_loop0
    refine blocks (fun s : alloc.vec.Vec U64 × alloc.vec.Vec U128 => s.1.val) (fun s => J s.2) P (n * c.val) (2 ^ e) _ _ _ (u, o) hJ
      (fun r it it' ⟨u', o'⟩ hr hn hJ hl'' old' => ?_) fun it it' ⟨u, o⟩ hn hJ h => ?_
    · unfold Sums.add_product_loop0_loop0.body
      simp only [hn, bind_tc_ok, aux_deref_mut_eq]
      dsimp only at *
      have b1 := row_le (n := 2 ^ e) (hq1 ▸ hr : r.val < m)
      have b2 := row_le (n := v.len.val) (hq1 ▸ hr : r.val < m)
      have cm : m * 2 ^ e = n := by rw [hm, Nat.mul_comm]
      refine spec_bind (evals_row hM c (by omega)) fun row hrow => ?_
      have := hrow.1
      have f1 : v.len.val * (r.val + 1) = v.len.val * r.val + v.len.val := Nat.mul_succ ..
      have f2 : s.degree.val * (r.val + 1) = 2 ^ e * r.val + 2 ^ e := by rw [hd, Nat.mul_succ]
      have f3 : s.degree.val * r.val = 2 ^ e * r.val := by rw [hd]
      have f4 : s.len.val * c.val = n * c.val := by rw [l0]
      step as ⟨i6, a6⟩
      have : r.val + 1 ≤ Usize.max := by have := q1.hBounds; scalar_tac
      step as ⟨i7, a7⟩
      have f1' := a7 ▸ f1
      step as ⟨i8, a8⟩
      step as ⟨p, p1, p2⟩
      have hp := hrow.part (a := v.len.val * r.val) (d := 2 ^ e * cols) (by omega) (z := i8.val) (by omega) (by rw [p1, a6])
      step as ⟨i9, a9⟩
      step as ⟨i10, a10⟩
      step as ⟨i11, a11⟩
      step as ⟨i12, a12⟩
      step as ⟨i13, a13⟩
      have f2' := a13 ▸ f2
      step as ⟨i14, a14⟩
      step as ⟨i15, a15⟩
      step as ⟨out, back, t1, t2, t3⟩
      have lo : out.val.length = 2 ^ e := by scalar_tac
      have rd : ∀ i < 2 ^ e, out.val[i]! = s.values.val[n * c.val + (2 ^ e * r.val + i)]! := fun i hi => by
        rw [t1, sliced_at (by omega), old' _ (by omega), old _ (by omega)]; congr 1; omega
      have was := fun i (hi : i < 2 ^ e) => rd i hi ▸ hs.holds c (hk0 ▸ hc) (2 ^ e * r.val + i) (by omega)
      have fin : ∀ z : Slice U64, Adds (aux c.val) out.val z.val (2 ^ e) (fun i => ∑ j ∈ range cols,
          (2 ^ (64 * 0) * transform c e 1 A (v.len.val * r.val + (2 ^ e * j + i))) * (2 ^ (64 * 0) * transform c e 1 y (2 ^ e * j + i))) →
          Patch u'.val (back z).val (n * c.val + 2 ^ e * r.val) (2 ^ e) P := fun z hz => by
        rw [t3, show i11.val = n * c.val + 2 ^ e * r.val by omega]
        refine Patch.vec hz.1 (by omega) fun j hj => ?_
        rw [Nat.add_assoc]
        refine (RowsMeet.at (by omega)).2 ⟨(hz.2 j hj).1, ?_⟩
        rw [(hz.2 j hj).2, (was j hj).2, transform_product hs.shape.1.2 hj, l2]; simp
      split
      · have hJ' := hJ (by scalar_tac)
        refine aux_bind (by omega) fun t T => ?_
        simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
        refine spec_bind (evals_row hv c (by omega)) fun w hw => ?_
        refine spec_bind (add_row_spec T d0 (opn := o'.slice) lo (fun i hi => (was i hi).1) hJ'.1 hJ'.2 hp hw) fun ⟨z, o2⟩ hz => ?_
        exact (spec_ok _).2 ⟨(back z, ⟨o2⟩), rfl, fun _ => hz.2, fin z hz.1⟩
      · obtain rfl : cols = 1 := by
          have : 2 ^ e * cols ≤ 2 ^ e * 1 := by scalar_tac
          have := Nat.le_of_mul_le_mul_left this d0; omega
        refine aux_bind (by omega) fun t T => spec_bind (evals_row hv c (by omega)) fun w hw => ?_
        rw [Nat.mul_one] at hp hw
        refine spec_bind (add_one_spec T lo (fun i hi => (was i hi).1) hp hw) fun z hz => ?_
        exact (spec_ok _).2 ⟨(back z, o'), rfl, hJ, fin z (by simpa using hz)⟩
    · unfold Sums.add_product_loop0_loop0.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ, h⟩
  · unfold Sums.add_product_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- One row of add_inner: run ρ adds an inner product to place ρ mod 128 of the element. -/
theorem inner_runs {w m a : ℕ} (L W c r : Usize) (hW : W.val = w) (hc : c.val < 3) (ha : a = L.val * c.val + 128 * r.val)
    (u : alloc.vec.Vec U64) (room : a + 128 ≤ u.val.length) (lo : ∀ j < 128, (u.val[a + j]!).val < aux c.val) {x y : Slice U64} {f g}
    (hx : Loose _ (aux c.val) x.val (128 * m * w) f) (hy : Loose _ (aux c.val) y.val (128 * m * w) g) (R : Usize) (hR : R.val = 128 * m) :
    Sums.add_inner_loop0_loop0_loop0 ⟨0#usize, R⟩ L u W c r x y ⦃ (z : alloc.vec.Vec U64) => Patch u.val z.val a 128 fun i v =>
      v.val < aux c.val ∧ (v.val : ZMod (aux c.val)) * 2 ^ 64 = ((u.val[i]!).val : ZMod (aux c.val)) * 2 ^ 64 +
        ∑ b ∈ range m, ∑ t ∈ range w, f (w * (128 * b + (i - a)) + t) * g (w * (128 * b + (i - a)) + t) ⦄ := by
  have := hx.1; have := hy.1; have := x.property; have := u.property
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  unfold Sums.add_inner_loop0_loop0_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec U64) => Patch u.val z.val a 128 fun i v =>
      v.val < aux c.val ∧ (v.val : ZMod (aux c.val)) * 2 ^ 64 = ((u.val[i]!).val : ZMod (aux c.val)) * 2 ^ 64 +
        ∑ ρ ∈ range k, if ρ % 128 = i - a then ∑ t ∈ range w, f (w * ρ + t) * g (w * ρ + t) else 0) _ _ _ _ (by simp)
    ⟨rfl, fun j h1 h2 => ⟨by have := lo (j - a) (by omega); rwa [Nat.add_sub_cancel' h1] at this, by simp⟩, fun _ _ => rfl⟩
    (fun ρ it it' z hρ hn h => ?_) fun it it' z hn h => ?_
  · unfold Sums.add_inner_loop0_loop0_loop0.body
    simp only [hn, bind_tc_ok, aux_deref_mut_eq, secret_deref]
    have := row_le (n := w) (hR ▸ hρ : ρ.val < 128 * m)
    have f1 : W.val * (ρ.val + 1) = w * ρ.val + w := by rw [hW, Nat.mul_succ]
    have f2 : W.val * ρ.val = w * ρ.val := by rw [hW]
    have f3 : ring.BASE.val * r.val = 128 * r.val := by rw [hb]
    have := h.1
    refine aux_bind hc fun t T => ?_
    step as ⟨i1, a1⟩
    step as ⟨i2, a2⟩
    have f1' := a2 ▸ f1
    step as ⟨i3, a3⟩
    step as ⟨p, p1, p2⟩
    step as ⟨i4, a4⟩
    step as ⟨i5, a5⟩
    have f1'' := a5 ▸ f1
    step as ⟨i6, a6⟩
    step as ⟨q, q1, q2⟩
    have hp := hx.part (a := w * ρ.val) (d := w) (by omega) (z := i3.val) (by omega) (by rw [p1, a1, f2])
    have hq := hy.part (a := w * ρ.val) (d := w) (by omega) (z := i6.val) (by omega) (by rw [q1, a4, f2])
    refine spec_bind (dot_spec T hp hq) fun sm hsm => ?_
    step as ⟨i7, a7⟩
    step as ⟨i8, a8⟩
    step as ⟨i9, a9⟩
    step as ⟨i10, a10⟩
    rw [hb] at a10
    step as ⟨at0, a0⟩
    refine aux_bind hc fun t' T' => ?_
    step as ⟨o, ho⟩
    have now := get_of ho ▸ h.2.1 at0 (by omega) (by omega)
    refine spec_bind (ntt_add T' o sm now.1 hsm.1) fun s' hs' => ?_
    step as ⟨_, back, _, t2⟩
    have st : Patch z.val (back s').val at0.val 1 fun _ v => v = s' := by
      rw [t2]; simpa using Patch.set (P := fun _ v => v = s') (by omega) rfl
    refine ⟨back s', rfl, st.1.trans h.1, fun j h1 h2 => ?_, fun j hj => (st.2.2 j (by omega)).trans (h.2.2 j hj)⟩
    beta_reduce
    rw [sum_range_succ]
    by_cases e : j = at0.val
    · subst e
      rw [st.2.1 _ le_rfl (by omega), if_pos (by omega)]
      exact ⟨hs'.1, by rw [hs'.2, add_mul, now.2, hsm.2, add_assoc]⟩
    · rw [st.2.2 j (by omega), if_neg (by omega), add_zero]; exact h.2.1 j h1 h2
  · unfold Sums.add_inner_loop0_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.mono fun j v h1 h2 hv => ⟨hv.1, ?_⟩⟩
    rw [hv.2, hR, sum_mod _ (by omega)]
theorem add_inner_spec {s M v w k k₁ k₂ rows n x A y} (hs : SumsAre s 7 k (128 * rows) x)
    (hM : EvalsAre M 7 w k₁ 0 (rows * n) A) (hv : EvalsAre v 7 w k₂ 0 n y) (hk : k ≤ k₁ ∧ k ≤ k₂) :
    Sums.add_inner s M v ⦃ r => SumsAre r 7 k (128 * rows) (x + innerParts w n A y) ⦄ := by
  have k3 := hs.shape.2.2.2; have nl := hs.shape.2.2.1; have hl := hs.length; have hk0 := hs.primes; have l0 := hs.len
  have l1 := hM.len; have l2 := hv.len; have k1 := hM.primes; have k2 := hv.primes; have nc := hM.shape.2.2.2.1; have hd := hs.degree
  have d1 := hM.degree; have d2 := hv.degree; have w0 := hv.shape.2.1
  obtain ⟨m, hm⟩ := hv.shape.2.2.1
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  have quot : s.len.val / ring.BASE.val = rows := by rw [l0, hb]; omega
  have kn : k * (128 * rows) ≤ 3 * (128 * rows) := Nat.mul_le_mul_right _ k3
  have hm' : n = 128 * m * w := by rw [hm]; ring
  set P := RowsMeet (128 * rows) fun c i a => a * 2 ^ 64 = transform c 7 1 (x + innerParts w n A y) i
  unfold Sums.add_inner
  step as ⟨W, hW⟩
  have hW : W.val = w := by rw [hW, hb, d2]; omega
  step
  step as ⟨q, hq⟩
  rw [quot] at hq
  have : q.val * v.len.val = rows * n := by rw [hq, l2]
  step as ⟨q', hq'⟩
  step
  step
  step
  step
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch s.values.val r.val 0 (128 * rows * s.primes.val) P) ?_ fun r hr => (spec_ok _).2
      ⟨hs.degree, hs.len, hs.primes, hs.shape, hr.1.trans hl, fun c hc i hi => hr.rows c (hk0 ▸ hc) i hi⟩
  unfold Sums.add_inner_loop0
  refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True) P 0 (128 * rows) _ _ _ s.values trivial
    (fun c it it' u hc hn _ hl' old => ?_) fun it it' u hn _ h => ?_
  · unfold Sums.add_inner_loop0.body
    simp only [hn, bind_tc_ok]
    have := row_le (n := 128 * rows) (hk0 ▸ hc : c.val < k)
    step as ⟨q1, hq1⟩
    rw [quot] at hq1
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Patch u.val r.val (128 * rows * c.val) (128 * q1.val) P) ?_ fun r hr =>
      (spec_ok _).2 ⟨r, rfl, by rw [Nat.zero_add]; rwa [hq1] at hr⟩
    unfold Sums.add_inner_loop0_loop0
    refine blocks (fun s : alloc.vec.Vec U64 => s.val) (fun _ => True) P (128 * rows * c.val) 128 _ _ _ u trivial
      (fun r it it' u' hr hn _ hl'' old' => ?_) fun it it' u hn _ h => ?_
    · unfold Sums.add_inner_loop0_loop0.body
      simp only [hn, bind_tc_ok]
      have b2 := row_le (n := n) (hq1 ▸ hr : r.val < rows)
      refine spec_bind (evals_row hM c (by omega)) fun row hrow => ?_
      have := hrow.1
      have f0 : v.len.val * r.val = n * r.val := by rw [l2]
      have f1 : v.len.val * (r.val + 1) = n * r.val + n := by rw [l2, Nat.mul_succ]
      step as ⟨i6, a6⟩
      step as ⟨i7, a7⟩
      have f1' := a7 ▸ f1
      step as ⟨i8, a8⟩
      step as ⟨p, p1, p2⟩
      have hp := hrow.part (a := n * r.val) (d := n) (by omega) (z := i8.val) (by omega) (by rw [p1, a6, f0])
      refine spec_bind (evals_row hv c (by omega)) fun z hz => ?_
      step as ⟨R, hR⟩
      have hR : R.val = 128 * m := by rw [hR, l2, hW, hm', Nat.mul_div_cancel _ w0]
      have was := fun (j : ℕ) (hj : j < 128) => (show u'.val[128 * rows * c.val + 128 * r.val + j]! = _ by
        rw [old' _ (by omega), old _ (by omega), Nat.add_assoc]) ▸ hs.holds c (hk0 ▸ hc) (128 * r.val + j) (by omega)
      refine spec_bind (inner_runs (a := 128 * rows * c.val + 128 * r.val) s.len W c r hW (by omega) (by rw [l0]) u' (by omega)
        (fun j hj => (was j hj).1) (hm' ▸ hp) (hm' ▸ hz) R hR) fun o ho => (spec_ok _).2 ⟨o, rfl, ho.mono fun j a h1 h2 ha => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.add_sub_cancel_left, (was i (by omega)).2] at ha
      rw [Nat.add_assoc]
      refine (RowsMeet.at (by omega)).2 ⟨ha.1, ?_⟩
      rw [ha.2, show n = 128 * w * m from hm, transform_inner (by omega)]; simp [Nat.mul_right_comm 128 m w]
    · unfold Sums.add_inner_loop0_loop0.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · unfold Sums.add_inner_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Refine.MoulinUnaided.Ring
