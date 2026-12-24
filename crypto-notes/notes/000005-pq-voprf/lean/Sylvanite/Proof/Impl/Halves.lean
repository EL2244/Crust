import Sylvanite.Gen.Halves
import Sylvanite.Proof.Impl.ZqVec
/-! Inner products on 32-bit parts (halves.rs). -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

/-- `lo` and `hi` hold the low 24 bits and the high part of `a 0`, ..., `a (n - 1)`. -/
def Parts (lo hi : List U32) (n : ℕ) (a : ℕ → ℕ) : Prop :=
  n ≤ lo.length ∧ n ≤ hi.length ∧ ∀ i < n, lo[i]!.val = a i % 2 ^ 24 ∧ hi[i]!.val = a i / 2 ^ 24

theorem get_set32 (l : List U32) {i : ℕ} (x : U32) (hi : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem split24_spec (a : Slice U64) (n : Usize) (hn : n.val ≤ a.length) (ha : Bd (2 ^ 56) a.val) :
    halves.split24 a n ⦃ r => Parts r.lo.val r.hi.val n.val fun i => a.val[i]!.val ⦄ := by
  unfold halves.split24
  step as ⟨v, _, lv⟩
  have : halves.split24_loop a n v v 0#usize ⦃ lo hi => Parts lo.val hi.val n.val fun i => a.val[i]!.val ⦄ := by
    unfold halves.split24_loop
    apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) => n.val - p.2.2.val)
      (fun p => p.1.val.length = n.val ∧ p.2.1.val.length = n.val ∧ ∀ i < p.2.2.val, i < n.val →
        p.1.val[i]!.val = a.val[i]!.val % 2 ^ 24 ∧ p.2.1.val[i]!.val = a.val[i]!.val / 2 ^ 24)
    · rintro ⟨lo, hi, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold halves.split24_loop.body
      split
      · have hi' : i.val < n.val := by scalar_tac
        step with idx_spec as ⟨x, hx⟩
        have bx : x.val < 2 ^ 56 := hx ▸ ha _ (by scalar_tac)
        step with and_spec' 24 as ⟨x0, h0⟩
        step with vmut_spec as ⟨_, b0, hb0⟩
        step as ⟨y0, hy0⟩
        step with shr_spec 24 as ⟨x1, hx1⟩
        step with vmut_spec as ⟨_, b1, hb1⟩
        step as ⟨y1, hy1⟩
        step as ⟨j, hj⟩
        have e0 : y0.val = x0.val := by
          rw [hy0, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        have e1 : y1.val = x1.val := by
          rw [hy1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        refine ⟨by simp [hb0, h1], by simp [hb1, h2], fun k hk hk' => ?_, by omega⟩
        rw [hb0, hb1, get_set32 _ _ (by omega), get_set32 _ _ (by omega)]
        split_ifs with c
        · subst c; rw [← hx]; omega
        · exact h3 k (by omega) hk'
      · simp only [WP.spec_ok]
        exact ⟨h1.ge, h2.ge, fun k hk => h3 k (by scalar_tac) hk⟩
    · exact ⟨lv, lv, by simp⟩
  step with this as ⟨lo, hi, h⟩
  exact h

theorem widen32_spec (x : U32) : lift (UScalar.cast .U64 x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)

theorem dot_parts_spec (h : Zq.WF z q) (hq : ¬ q < 2 ^ 32) (a0 a1 b0 b1 : Slice U32) {n : ℕ} {a b : ℕ → ℕ}
    (hl : a0.length = n) (hn : n ≤ 2 ^ 15) (ha : Parts a0.val a1.val n a) (hb : Parts b0.val b1.val n b)
    (ba : ∀ i < n, a i < q) (bb : ∀ i < n, b i < q) :
    halves.dot_parts a0 a1 b0 b1 ⦃ s => Acc.Rep q s (2 * n) (∑ i ∈ Finset.range n, (a i : ZMod q) * b i) ⦄ := by
  unfold halves.dot_parts
  have := h.lt; have := u64_max
  obtain ⟨l0, l1, ha⟩ := ha
  obtain ⟨l2, l3, hb⟩ := hb
  have : halves.dot_parts_loop a0 a1 b0 b1 0#u64 0#u64 0#u64 0#usize ⦃ lo mid hi =>
      Acc.Rep q ⟨lo, mid, hi⟩ (2 * n) (∑ i ∈ Finset.range n, (a i : ZMod q) * b i) ⦄ := by
    unfold halves.dot_parts_loop
    apply loop.spec_decr_nat (fun (p : U64 × U64 × U64 × Usize) => n - p.2.2.2.val)
      (fun p => p.2.2.2.val ≤ n ∧ Acc.Rep q ⟨p.1, p.2.1, p.2.2.1⟩ (2 * p.2.2.2.val)
        (∑ i ∈ Finset.range p.2.2.2.val, (a i : ZMod q) * b i))
    · rintro ⟨lo, mid, hi, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold halves.dot_parts_loop.body sylvanite_ct.wasm_barrier64
      simp only [bind_tc_ok]
      split
      · have hi' : i.val < n := by scalar_tac
        have bd := h2.big hq
        dsimp only at bd
        obtain ⟨ea0, ea1⟩ := ha _ hi'
        obtain ⟨eb0, eb1⟩ := hb _ hi'
        have := ba _ hi'; have := bb _ hi'
        step with idx_spec as ⟨u0, hu0⟩
        step with widen32_spec as ⟨x0, hx0⟩
        step with idx_spec as ⟨u1, hu1⟩
        step with widen32_spec as ⟨x1, hx1⟩
        step with idx_spec as ⟨v0, hv0⟩
        step with widen32_spec as ⟨y0, hy0⟩
        step with idx_spec as ⟨v1, hv1⟩
        step with widen32_spec as ⟨y1, hy1⟩
        rw [← hu0, ← hx0] at ea0; rw [← hu1, ← hx1] at ea1; rw [← hv0, ← hy0] at eb0; rw [← hv1, ← hy1] at eb1
        step with mul_spec' x0 y0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p0, hp0, _⟩
        step as ⟨lo1, hlo⟩
        step with mul_spec' x0 y1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p1, hp1, _⟩
        step with mul_spec' x1 y0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p2, hp2, _⟩
        step as ⟨m, hm⟩
        step as ⟨mid1, hmid⟩
        step with mul_spec' x1 y1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p3, hp3, _⟩
        step as ⟨hi1, hhi⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        have := h2.step_big hq (y := m.val) (mid := mid1) 2 (by omega) (by omega) (by omega) hlo hmid hhi
        rw [hj, Finset.sum_range_succ, Nat.mul_succ]
        convert this using 2
        rw [← Nat.cast_mul, show a i.val = x0.val + x1.val * 2 ^ 24 by omega,
          show b i.val = y0.val + y1.val * 2 ^ 24 by omega, hm, hp0, hp1, hp2, hp3]
        congr 1; ring
      · simp only [WP.spec_ok]
        rwa [show i.val = n by scalar_tac] at h2
    · refine ⟨by simp, ?_⟩
      have := acc0_rep q
      unfold zq.ACC0 at this
      simpa using this
  step with this as ⟨lo, mid, hi, hs⟩
  exact hs

theorem dot_halves_spec (h : Zq.WF z q) (hq : ¬ q < 2 ^ 32) (x y : halves.Halves) (o n : Usize) {m : ℕ} {a b : ℕ → ℕ}
    (ho : o.val + n.val ≤ m) (hn : n.val ≤ 2 ^ 15) (ha : Parts x.lo.val x.hi.val m a)
    (hb : Parts y.lo.val y.hi.val n.val b) (ba : ∀ i < m, a i < q) (bb : ∀ i < n.val, b i < q) :
    halves.dot_halves z x o y n ⦃ r => r.val < q ∧
      (r.val : ZMod q) = ∑ i ∈ Finset.range n.val, (a (o.val + i) : ZMod q) * b i ⦄ := by
  unfold halves.dot_halves
  obtain ⟨l0, l1, ha⟩ := ha
  obtain ⟨l2, l3, hb⟩ := hb
  have : x.lo.val.length ≤ Usize.max := by scalar_tac
  step as ⟨e, he⟩
  step as ⟨s0, h0, k0⟩
  step as ⟨s1, h1, k1⟩
  step as ⟨s2, h2, k2⟩
  step as ⟨s3, h3, k3⟩
  have pa : Parts s0.val s1.val n.val fun i => a (o.val + i) :=
    ⟨by scalar_tac, by scalar_tac, fun i hi => by
      have := ha (o.val + i) (by omega)
      rw [h0, h1]; constructor
      · rw [← this.1]; congr 1; simp_lists
      · rw [← this.2]; congr 1; simp_lists⟩
  have pb : Parts s2.val s3.val n.val b :=
    ⟨by scalar_tac, by scalar_tac, fun i hi => by
      have := hb i hi
      rw [h2, h3]; constructor
      · rw [← this.1]; congr 1; simp_lists
      · rw [← this.2]; congr 1; simp_lists⟩
  step with dot_parts_spec h hq s0 s1 s2 s3 (by scalar_tac) hn pa pb (fun i hi => ba _ (by omega)) bb as ⟨s, hs⟩
  step with fin_spec h hs as ⟨r, r1, r2⟩
  exact ⟨r1, r2⟩

end Sylvanite.Impl
