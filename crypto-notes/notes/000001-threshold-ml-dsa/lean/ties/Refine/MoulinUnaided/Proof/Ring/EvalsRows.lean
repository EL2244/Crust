import Refine.MoulinUnaided.Proof.Ring.EvalsMake
/-! # src/ring/evals.rs: sums of products modulo one prime -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

variable {t : ring.ntt.Ntt} {p : ℕ} {psi : ZMod p}
/-- The n words l' are those of l plus g over 2^64. -/
def Adds (p : ℕ) (l l' : List U64) (n : ℕ) (g : ℕ → ZMod p) : Prop :=
  l'.length = n ∧ ∀ i < n, (l'[i]!).val < p ∧ ((l'[i]!).val : ZMod p) * 2 ^ 64 = ((l[i]!).val : ZMod p) * 2 ^ 64 + g i
theorem add_one_spec (T : NttIs t p psi) {n} {out x y : Slice U64} {a b} (ho : out.val.length = n) (lo : ∀ i < n, (out.val[i]!).val < p)
    (hx : Loose p p x.val n a) (hy : Loose p p y.val n b) : add_one t out x y ⦃ r => Adds p out.val r.val n fun i => a i * b i ⦄ := by
  have := hx.1; have := hy.1
  unfold add_one
  step as ⟨x', x1, x2⟩
  step as ⟨y', y1, y2⟩
  have ex : x'.val = x.val := by rw [x1]; simp [List.slice, *]
  have ey : y'.val = y.val := by rw [y1]; simp [List.slice, *]
  unfold add_one_loop
  refine cells (·.val) (fun _ => True) (fun i v => v.val < p ∧ (v.val : ZMod p) * 2 ^ 64 = ((out.val[i]!).val : ZMod p) * 2 ^ 64 + a i * b i)
    _ _ _ out trivial (fun e it it' s he hn _ hl old => ?_) (by simp) fun it it' s hn _ h => ?_
  · unfold add_one_loop.body
    simp only [hn, bind_tc_ok]
    have he' : e.val < n := by scalar_tac
    step as ⟨o, ho'⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have h0 := (get_of ho').symm.trans old
    have h1 := hx.2 e he'; rw [← ex, get_of hu] at h1
    have h2 := hy.2 e he'; rw [← ey, get_of hv] at h2
    have := wide_lt h1.1 h2.1 T.range.2.1
    refine spec_bind (wide_spec u v) fun z hz => spec_bind (reduce_spec T z (by omega)) fun r hr => ?_
    refine spec_bind (ntt_add T o r (h0 ▸ lo e he') hr.1) fun w hw => ?_
    step as ⟨s', hs'⟩
    refine ⟨s', w, rfl, by simp [hs'], hw.1, ?_⟩
    rw [hw.2, add_mul, hr.2, hz, Nat.cast_mul, h1.2, h2.2, h0]
  · unfold add_one_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans ho, fun i hi => h.2.1 i (by omega) (by scalar_tac)⟩
theorem gather_loop {n B : ℕ} {opn : Slice U128} {x y : Slice U64} {a b} (hp : p < 2 ^ 61) (ho : opn.val.length = n)
    (lo : ∀ i < n, (opn.val[i]!).val ≤ B) (hB : B + 2 ^ 61 * p < 2 ^ 128) (hx : Loose p p x.val n a) (hy : Loose p p y.val n b)
    (m : Usize) (hm : m.val = n) : add_row_loop0_loop0 ⟨0#usize, m⟩ opn x y ⦃ r => r.val.length = n ∧ ∀ i < n,
      (r.val[i]!).val ≤ B + (2 ^ 61 * p - 1) ∧ ((r.val[i]!).val : ZMod p) = (opn.val[i]!).val + a i * b i ⦄ := by
  have := hx.1; have := hy.1
  unfold add_row_loop0_loop0
  refine cells (·.val) (fun _ => True) (fun i v => v.val ≤ B + (2 ^ 61 * p - 1) ∧ (v.val : ZMod p) = (opn.val[i]!).val + a i * b i)
    _ _ _ opn trivial (fun e it it' s he hn _ hl old => ?_) (by omega) fun it it' s hn _ h => ?_
  · unfold add_row_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    step as ⟨o, ho'⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have h0 := (get_of ho').symm.trans old
    have h1 := get_of hu ▸ hx.2 e (by omega)
    have h2 := get_of hv ▸ hy.2 e (by omega)
    have := wide_lt h1.1 h2.1 hp
    have := h0 ▸ lo e (by omega)
    refine spec_bind (wide_spec u v) fun z hz => ?_
    step as ⟨w, hw⟩
    step as ⟨s', hs'⟩
    have ew : w.val = o.val + z.val := by
      rw [hw, core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
    refine ⟨s', w, rfl, by simp [hs'], by omega, ?_⟩
    rw [ew, Nat.cast_add, hz, Nat.cast_mul, h1.2, h2.2, h0]
  · unfold add_row_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans ho, fun i hi => h.2.1 i (by omega) (by omega)⟩
theorem flush_loop (T : NttIs t p psi) {n} {out : Slice U64} {opn : Slice U128} (ho : out.val.length = n) (ho' : opn.val.length = n)
    (lo : ∀ i < n, (out.val[i]!).val < p ∧ (opn.val[i]!).val < 2 ^ 65 * p) (m : Usize) (hm : m.val = n) :
    add_row_loop0_loop1 ⟨0#usize, m⟩ t out opn ⦃ r => Adds p out.val r.1.val n (fun i => (opn.val[i]!).val) ∧
      r.2.val.length = n ∧ ∀ i < n, (r.2.val[i]!).val = 0 ⦄ := by
  unfold add_row_loop0_loop1
  refine index_loop _ (fun k (s : Slice U64 × Slice U128) => Patch out.val s.1.val 0 k (fun i v => v.val < p ∧
      (v.val : ZMod p) * 2 ^ 64 = ((out.val[i]!).val : ZMod p) * 2 ^ 64 + (opn.val[i]!).val) ∧ Patch opn.val s.2.val 0 k fun _ v => v.val = 0)
    _ _ _ _ (by simp) ⟨.zero, .zero⟩ (fun e it it' ⟨s, o⟩ he hn ⟨h1, h2⟩ => ?_) fun it it' ⟨s, o⟩ hn h => ?_
  · unfold add_row_loop0_loop1.body
    simp only [hn, bind_tc_ok]
    have := h1.1; have := h2.1
    dsimp only at *
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have e1 := (get_of hu).symm.trans (h1.2.2 e (by omega))
    have e2 := (get_of hv).symm.trans (h2.2.2 e (by omega))
    have := lo e (by omega)
    refine spec_bind (reduce_spec T v (e2 ▸ this.2)) fun r hr => spec_bind (ntt_add T u r (e1 ▸ this.1) hr.1) fun w hw => ?_
    step as ⟨s', hs'⟩
    step as ⟨o', ho''⟩
    refine ⟨(s', o'), rfl, h1.next ?_, h2.next ?_⟩
    · rw [hs', Nat.zero_add, Slice.set_val_eq]; exact .set (by omega) ⟨hw.1, by rw [hw.2, add_mul, hr.2, e1, e2]⟩
    · rw [ho'', Nat.zero_add, Slice.set_val_eq]; exact .set (by omega) rfl
  · unfold add_row_loop0_loop1.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨h.1.1.trans ho, fun i hi => h.1.2.1 i (by omega) (by omega)⟩, h.2.1.trans ho',
      fun i hi => h.2.2.1 i (by omega) (by omega)⟩
theorem flush_same : add_row_loop0_loop2 = add_row_loop0_loop1 := by
  funext _ _ _ _; unfold add_row_loop0_loop2 add_row_loop0_loop1 add_row_loop0_loop2.body add_row_loop0_loop1.body; rfl
theorem Loose.part {l : List U64} {n a d b : ℕ} {x} (h : Loose p b l n x) (ha : a + d ≤ n) {s : Slice U64} {z : ℕ} (hz : z = a + d)
    (hs : s.val = l.slice a z) : Loose p b s.val d fun i => x (a + i) := by
  have := h.1
  refine ⟨by rw [hs]; simp [List.slice]; omega, fun i hi => ?_⟩
  rw [hs, sliced_at (by omega)]; exact h.2 _ (by omega)
theorem add_row_spec (T : NttIs t p psi) {d cols} (d0 : 0 < d) {out x y : Slice U64} {opn : Slice U128} {a b} (ho : out.val.length = d)
    (lo : ∀ i < d, (out.val[i]!).val < p) (ho' : opn.val.length = d) (zero : ∀ i < d, (opn.val[i]!).val = 0)
    (hx : Loose p p x.val (d * cols) a) (hy : Loose p p y.val (d * cols) b) :
    add_row t out opn x y ⦃ r => Adds p out.val r.1.val d (fun i => ∑ j ∈ range cols, a (d * j + i) * b (d * j + i)) ∧
      r.2.val.length = d ∧ ∀ i < d, (r.2.val[i]!).val = 0 ⦄ := by
  have := hx.1; have := hy.1; have := y.property; have hp := T.range
  unfold add_row
  dsimp only
  have ld : (Slice.len out).val = d := by simpa using ho
  generalize Slice.len out = D at ld ⊢
  step as ⟨C, hC⟩
  have eC : C.val = cols := by rw [hC, ld]; simp [hy.1, Nat.mul_div_cancel_left _ d0]
  unfold add_row_loop0
  refine index_loop _ (fun k (s : Slice U64 × Slice U128) => s.1.val.length = d ∧ s.2.val.length = d ∧ ∀ i < d, (s.1.val[i]!).val < p ∧
      (s.2.val[i]!).val ≤ k % 16 * (2 ^ 61 * p - 1) ∧ (k = cols → (s.2.val[i]!).val = 0) ∧
      ((s.1.val[i]!).val : ZMod p) * 2 ^ 64 + (s.2.val[i]!).val =
        ((out.val[i]!).val : ZMod p) * 2 ^ 64 + ∑ j ∈ range k, a (d * j + i) * b (d * j + i))
    _ _ _ _ (by simp) ⟨ho, ho', fun i hi => ⟨lo i hi, (zero i hi).trans_le (Nat.zero_le _), fun _ => zero i hi, by rw [zero i hi]; simp⟩⟩
    (fun j it it' ⟨s, o⟩ hj hn ⟨h1, h2, h3⟩ => ?_) fun it it' ⟨s, o⟩ hn h => ?_
  · unfold add_row_loop0.body
    simp only [hn, bind_tc_ok]
    dsimp only at *
    have := row_le (n := d) (eC ▸ hj : j.val < cols)
    have cm : cols * d = d * cols := Nat.mul_comm ..
    have e0 : D.val * j.val = d * j.val := by rw [ld]
    have e1 : D.val * (j.val + 1) = d * j.val + d := by rw [ld, Nat.mul_succ]
    step as ⟨i0, a0⟩
    step as ⟨i1, a1⟩
    have e1' := a1 ▸ e1
    step as ⟨i2, a2⟩
    step as ⟨u, u1, u2⟩
    step as ⟨i3, a3⟩
    step as ⟨i4, a4⟩
    have e4' := a4 ▸ e1
    step as ⟨i5, a5⟩
    step as ⟨v, v1, v2⟩
    have hu := hx.part (a := d * j.val) (d := d) (by omega) (z := i2.val) (by omega) (by rw [u1, a0, e0])
    have hv := hy.part (a := d * j.val) (d := d) (by omega) (z := i5.val) (by omega) (by rw [v1, a3, e0])
    have m1 : j.val % 16 * (2 ^ 61 * p - 1) ≤ 15 * (2 ^ 61 * p - 1) := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (gather_loop hp.2.1 h2 (fun i hi => (h3 i hi).2.1) (by omega) hu hv D ld) fun o1 ⟨g1, g2⟩ => ?_
    have sum : ∀ i < d, ((s.val[i]!).val : ZMod p) * 2 ^ 64 + (o1.val[i]!).val =
        ((out.val[i]!).val : ZMod p) * 2 ^ 64 + ∑ j ∈ range (j.val + 1), a (d * j + i) * b (d * j + i) := fun i hi => by
      rw [(g2 i hi).2, sum_range_succ, ← add_assoc, (h3 i hi).2.2.2, add_assoc]
    have flush := flush_loop T h1 g1 (fun i hi => ⟨(h3 i hi).1, by have := (g2 i hi).1; omega⟩) D ld
    step as ⟨i6, a6⟩
    have lz : LAZY.val = 16 := by unfold LAZY; rfl
    step as ⟨i7, a7⟩
    split
    · refine spec_bind flush fun ⟨s', o'⟩ ⟨f1, f2, f3⟩ => (spec_ok _).2 ⟨(s', o'), rfl, f1.1, f2, fun i hi => ?_⟩
      exact ⟨(f1.2 i hi).1, (f3 i hi).trans_le (Nat.zero_le _), fun _ => f3 i hi, by rw [f3 i hi, (f1.2 i hi).2, sum i hi]; simp⟩
    · step as ⟨i8, a8⟩
      split
      · rw [flush_same]
        refine spec_bind flush fun ⟨s', o'⟩ ⟨f1, f2, f3⟩ => (spec_ok _).2 ⟨(s', o'), rfl, f1.1, f2, fun i hi => ?_⟩
        exact ⟨(f1.2 i hi).1, (f3 i hi).trans_le (Nat.zero_le _), fun _ => f3 i hi, by rw [f3 i hi, (f1.2 i hi).2, sum i hi]; simp⟩
      · refine (spec_ok _).2 ⟨(s, o1), rfl, h1, g1, fun i hi => ⟨(h3 i hi).1, ?_, fun e => by scalar_tac, sum i hi⟩⟩
        rw [show (j.val + 1) % 16 = j.val % 16 + 1 by scalar_tac, Nat.succ_mul]; exact (g2 i hi).1
  · unfold add_row_loop0.body
    simp only [hn, bind_tc_ok]
    rw [eC] at h
    refine (spec_ok _).2 ⟨_, rfl, ⟨h.1, fun i hi => ⟨(h.2.2 i hi).1, ?_⟩⟩, h.2.1, fun i hi => (h.2.2 i hi).2.2.1 rfl⟩
    have := (h.2.2 i hi).2.2.2
    rwa [(h.2.2 i hi).2.2.1 rfl, Nat.cast_zero, add_zero] at this
theorem dot_part (hp : p < 2 ^ 61) {n} (hn' : n ≤ 16) {x y : Slice U64} {a b} (hx : Loose p p x.val n a) (hy : Loose p p y.val n b)
    (m : Usize) (hm : m.val = n) : dot_loop0_loop0 ⟨0#usize, m⟩ x y 0#u128 ⦃ r =>
      r.val ≤ 16 * (2 ^ 61 * p - 1) ∧ (r.val : ZMod p) = ∑ i ∈ range n, a i * b i ⦄ := by
  have := hx.1; have := hy.1
  unfold dot_loop0_loop0
  refine index_loop _ (fun k (s : U128) => s.val ≤ k * (2 ^ 61 * p - 1) ∧ (s.val : ZMod p) = ∑ i ∈ range k, a i * b i)
    _ _ _ _ (by simp) (by simp) (fun e it it' s he hn ⟨h1, h2⟩ => ?_) fun it it' s hn h => ?_
  · unfold dot_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have h1' := get_of hu ▸ hx.2 e (by omega)
    have h2' := get_of hv ▸ hy.2 e (by omega)
    have := wide_lt h1'.1 h2'.1 hp
    have : e.val * (2 ^ 61 * p - 1) ≤ 15 * (2 ^ 61 * p - 1) := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (wide_spec u v) fun z hz => ?_
    step as ⟨w, hw⟩
    have ew : w.val = s.val + z.val := by
      rw [hw, core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
    refine ⟨w, rfl, by rw [Nat.succ_mul]; omega, ?_⟩
    rw [ew, Nat.cast_add, hz, Nat.cast_mul, h1'.2, h2'.2, h2, sum_range_succ]
  · unfold dot_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans (Nat.mul_le_mul_right _ (by omega)), hm ▸ h.2⟩
theorem dot_spec (T : NttIs t p psi) {n} {x y : Slice U64} {a b} (hx : Loose p p x.val n a) (hy : Loose p p y.val n b) :
    dot t x y ⦃ r => r.val < p ∧ (r.val : ZMod p) * 2 ^ 64 = ∑ i ∈ range n, a i * b i ⦄ := by
  have := hx.1; have := hy.1; have hp := T.range
  have lz : LAZY.val = 16 := by unfold LAZY; rfl
  unfold dot dot_loop0
  refine loop.spec_decr_nat (fun s => n - s.2.val) (fun s => s.2.val ≤ n ∧ s.1.val < p ∧
    (s.1.val : ZMod p) * 2 ^ 64 = ∑ i ∈ range s.2.val, a i * b i) _ _ _ ?_ ⟨by simp, by simp; omega, by simp⟩
  rintro ⟨s, k⟩ ⟨h1, h2, h3⟩
  unfold dot_loop0.body
  dsimp only at *
  split
  · step as ⟨i, hi⟩
    refine spec_bind (Pₘ := fun z => k.val < z.val ∧ z.val ≤ n ∧ z.val ≤ k.val + 16) ?_ fun z hz => ?_
    · split
      · step; scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    step as ⟨u, u1, u2⟩
    step as ⟨v, v1, v2⟩
    have hu := hx.part (a := k.val) (d := z.val - k.val) (by omega) (z := z.val) (by omega) u1
    have hv := hy.part (a := k.val) (d := z.val - k.val) (by omega) (z := z.val) (by omega) v1
    refine spec_bind (dot_part hp.2.1 (by omega) hu hv _ (by simpa using hu.1)) fun o ho => ?_
    refine spec_bind (reduce_spec T o (by omega)) fun r hr => spec_bind (ntt_add T s r h2 hr.1) fun w hw => ?_
    refine (spec_ok _).2 ⟨hz.2.1, hw.1, ?_, by dsimp only; omega⟩
    rw [hw.2, add_mul, hr.2, h3, ho.2, ← sum_range_add, Nat.add_sub_cancel' hz.1.le]
  · exact (spec_ok _).2 ⟨h2, by rw [h3, show k.val = n by scalar_tac]⟩
end Refine.MoulinUnaided.Ring
