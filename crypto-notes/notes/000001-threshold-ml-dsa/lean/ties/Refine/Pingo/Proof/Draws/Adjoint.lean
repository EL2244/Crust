import Refine.Pingo.Proof.Draws.Ring
/-! # The product with a self-adjoint element, whole -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open Finset Sq

theorem fold_parts (u : ℕ → ℤ) (y : Fin 256 → ℤ) (k : ℤ) (n : ℕ) : let U (p i : ℕ) := part p (u i); let Y (p : ℕ) (i : Fin 256) := part p (y i)
    fold u y k n = fold (U 0) (Y 0) k n + (fold (U 0) (Y 1) k n + fold (U 1) (Y 0) k n) * 2 ^ 58 + fold (U 1) (Y 1) k n * 2 ^ 116 := by
  intro U Y
  have one (i : ℕ) (a0 a1 : ℤ) : u i * (a0 + a1 * 2 ^ 58) = U 0 i * a0 + (U 0 i * a1 + U 1 i * a0) * 2 ^ 58 + U 1 i * a1 * 2 ^ 116 := by
    rw [part_sum (u i)]; ring
  have : ∀ i ∈ Ico 1 n, u i * (ext y (k - i) + ext y (k + i)) = U 0 i * (ext (Y 0) (k - i) + ext (Y 0) (k + i)) +
      (U 0 i * (ext (Y 1) (k - i) + ext (Y 1) (k + i)) + U 1 i * (ext (Y 0) (k - i) + ext (Y 0) (k + i))) * 2 ^ 58 +
      U 1 i * (ext (Y 1) (k - i) + ext (Y 1) (k + i)) * 2 ^ 116 := fun i _ => by
    rw [← one, ext_part y (k - i), ext_part y (k + i)]; ring
  simp only [fold]
  rw [sum_congr rfl this, ext_part y k, one, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib]; ring
theorem wipe2 {N : Usize} (a : Two N) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize N
    (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.array_zeroize_returns (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
    (fun x => (spec_imp_exists (wipe64 x)).imp fun _ h => h.1) a
  simp [hm]
theorem whole_le {x : Fin 128 → ℤ} {B : ℤ} (h : ∀ i, |x i| ≤ B) (i) : |Relation.whole x i| ≤ B := by
  unfold Relation.whole; split_ifs
  exacts [h _, by rw [abs_neg]; exact h _, by simpa using (abs_nonneg _).trans (h 0)]

theorem long_spec (a b : Slice I128) (x : Fin 128 → ℤ) (y : Fin 256 → ℤ) (ha : IntsAre a.val (Relation.whole x))
    (hb : IntsAre b.val y) (bx : ∀ i, |x i| ≤ 2 ^ 116) (by' : ∀ i, |y i| ≤ 2 ^ 116) :
    wide.long a b ⦃ r => r.length = 256 ∧ ∀ k : Fin 256, ∀ w ∈ r.val[k.val]?, wv w = spin (Relation.whole x) y k ∧ |wv w| < 2 ^ 242 ⦄ := by
  have len {s : Slice I128} {v : Fin 256 → ℤ} (h : IntsAre s.val v) : 256 ≤ s.length := by
    have := congrArg List.length h; rw [ints, List.length_map, List.length_ofFn] at this; exact this.ge
  unfold wide.long
  step with parts_spec a (atN (Relation.whole x)) (len ha) (fun i hi => ints_at ha i hi) (fun i => whole_le bx _) as ⟨a1, h1⟩
  step with parts_spec b (atN y) (len hb) (fun i hi => ints_at hb i hi) (fun i => by' _) as ⟨b1, h2⟩
  step with spread_spec b1 _ (fun p i => part p (y i)) h2 (fun p i => part_le p (by' i)) as ⟨t, ht⟩
  have main : wide.long_loop1 ⟨0#usize, wide.N⟩ a1 t (alloc.vec.Vec.with_capacity wide.Wide wide.N) ⦃ r =>
      r.length = 256 ∧ ∀ k : Fin 256, ∀ w ∈ r.val[k.val]?, wv w = spin (Relation.whole x) y k ∧ |wv w| < 2 ^ 242 ⦄ := by
    unfold wide.long_loop1
    rw [N_val]
    refine index_loop _ (fun n (r : alloc.vec.Vec wide.Wide) => r.val.length = n ∧
      ∀ k : Fin 256, ∀ w ∈ r.val[k.val]?, wv w = spin (Relation.whole x) y k ∧ |wv w| < 2 ^ 242) _ _ _ _ (by simp)
      ⟨rfl, fun k w h => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h⟩ ?_ ?_
    · rintro k it it' o hk e ⟨lo, h⟩
      have hk : k.val < 256 := by simpa using hk
      have big := @usize_big
      simp only [wide.long_loop1.body, e, bind_tc_ok, N_val, HALF_val, lift]
      step with get_spec t 0#usize (by simp) as ⟨t0, e0⟩
      step as ⟨i, hi⟩
      step as ⟨low, hlow, llow⟩
      step with get_spec t 1#usize (by simp) as ⟨t1, e1⟩
      step as ⟨i', hi'⟩
      step as ⟨high, hhigh, lhigh⟩
      have l0 : low.val.length = 256 := by have : low.val.length = i.val - k.val := llow
                                           omega
      have l1 : high.val.length = 256 := by have : high.val.length = i'.val - k.val := lhigh
                                            omega
      have g0 (j : ℕ) (hj : j < 256) : (low.val[j]!).val = ext (fun i => part 0 (y i)) (k.val + j - 128) := by
        have := ht 0 (by simp) (k.val + j) (by omega)
        rw [hlow, to_slice_val, slice_get _ _ _ _ (by omega) (by simp; omega), e0]; push_cast at this; exact this
      have g1 (j : ℕ) (hj : j < 256) : (high.val[j]!).val = ext (fun i => part 1 (y i)) (k.val + j - 128) := by
        have := ht 1 (by simp) (k.val + j) (by omega)
        rw [hhigh, to_slice_val, slice_get _ _ _ _ (by omega) (by simp; omega), e1]; push_cast at this; exact this
      step with get_spec a1 0#usize (by simp) as ⟨p0, hp0⟩
      step with get_spec p0 0#usize (by simp) as ⟨x0, hx0⟩
      step with get_spec a1 1#usize (by simp) as ⟨p1, hp1⟩
      step with get_spec p1 0#usize (by simp) as ⟨x1, hx1⟩
      have bu (p i) : |part p (atN (Relation.whole x) i)| ≤ 2 ^ 58 := part_le p (whole_le bx _)
      have v0 : (IScalar.cast .I128 x0).val = part 0 (atN (Relation.whole x) 0) := by rw [up128, hx0, hp0, ← h1 0 (by simp) 0 (by omega)]; rfl
      have v1 : (IScalar.cast .I128 x1).val = part 1 (atN (Relation.whole x) 0) := by rw [up128, hx1, hp1, ← h1 1 (by simp) 0 (by omega)]; rfl
      step as ⟨c, hc⟩
      step as ⟨f, hf⟩
      step as ⟨d, hd⟩
      step as ⟨g, hg⟩
      have w0 : (IScalar.cast .I128 f).val = ext (fun i => part 0 (y i)) k.val := by
        have := g0 c (by omega); rw [getElem!_pos _ _ (by omega), show (k.val : ℤ) + c.val - 128 = k.val by omega] at this; rw [up128, hf, this]
      have w1 : (IScalar.cast .I128 g).val = ext (fun i => part 1 (y i)) k.val := by
        have := g1 d (by omega); rw [getElem!_pos _ _ (by omega), show (k.val : ℤ) + d.val - 128 = k.val by omega] at this; rw [up128, hg, this]
      have q0 := ext_le (fun i => part_le 0 (by' i)) k.val; have q1 := ext_le (fun i => part_le 1 (by' i)) k.val
      generalize IScalar.cast .I128 f = B0 at *
      generalize IScalar.cast .I128 g = B1 at *
      generalize IScalar.cast .I128 x0 = A0 at *
      generalize IScalar.cast .I128 x1 = A1 at *
      obtain ⟨m00, r00⟩ := mul128 A0 B0 (v0 ▸ bu _ _) (by rw [w0]; omega)
      obtain ⟨m01, r01⟩ := mul128 A0 B1 (v0 ▸ bu _ _) (by rw [w1]; omega)
      obtain ⟨m10, r10⟩ := mul128 A1 B0 (v1 ▸ bu _ _) (by rw [w0]; omega)
      obtain ⟨m11, r11⟩ := mul128 A1 B1 (v1 ▸ bu _ _) (by rw [w1]; omega)
      have s := (abs_add_le _ _).trans (add_le_add r01 r10)
      have z1 := add128 (core.num.I128.wrapping_mul A0 B1) (core.num.I128.wrapping_mul A1 B0) (by rw [m01, m10]; omega)
      step as ⟨m, hm⟩
      refine spec_bind (terms_spec a1 low high (fun p i => part p (atN (Relation.whole x) i)) (fun p i => part p (y i)) k.val h1 bu
        (fun p i => part_le p (by' i)) l0 l1 g0 g1 _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ m (by omega)) ?_
      · simp only [fold, Ico_self, sum_empty, add_zero]; rw [m00, v0, w0]
      · simp only [fold, Ico_self, sum_empty, add_zero]; rw [m11, v1, w1]
      · simp only [fold, Ico_self, sum_empty, add_zero]; rw [z1, m01, m10, v0, v1, w0, w1]
      · dsimp only; rw [m00]; push_cast; omega
      · dsimp only; rw [m11]; push_cast; omega
      · dsimp only; rw [z1, m01, m10]; push_cast; omega
      rintro ⟨s0, s2, s1⟩ ⟨f0, f2, f1, b0, b2, b1⟩
      dsimp only at f0 f2 f1 b0 b2 b1 ⊢
      rw [abs_le] at b0 b1 b2
      push_cast at b0 b1 b2
      obtain ⟨c0, d0⟩ := b0; obtain ⟨c1, d1⟩ := b1; obtain ⟨c2, d2⟩ := b2
      step as ⟨w, hw⟩
      step as ⟨w1, hw1⟩
      step with up_spec w1 58#u32 (by simp) (by rw [hw1, abs_lt, show (58#u32).val = 58 from rfl]; constructor <;> linarith) as ⟨w2, hw2⟩
      have hw2 : wv w2 = s1.val * 2 ^ 58 := by rw [hw2, hw1]
      step with plus_spec w w2 (by rw [hw, hw2, abs_lt]; constructor <;> linarith) as ⟨w3, hw3⟩
      step as ⟨w4, hw4⟩
      step as ⟨n, hn⟩
      have vn : n.val = 116 := by omega
      step with up_spec w4 n (by omega) (by rw [hw4, vn, abs_lt]; constructor <;> linarith) as ⟨w5, hw5⟩
      rw [hw4, vn] at hw5
      step with plus_spec w3 w5 (by rw [hw3, hw, hw2, hw5, abs_lt]; constructor <;> linarith) as ⟨w6, hw6⟩
      rw [hw3, hw, hw2, hw5] at hw6
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, by rw [ho', List.length_append, lo]; rfl, fun j w hj => ?_⟩
      rw [ho', Option.mem_def, List.getElem?_append] at hj
      split at hj
      · exact h j w hj
      · have : j.val = k.val := by
          by_contra c
          rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
        rw [show j.val - o.val.length = 0 by omega] at hj
        cases hj
        refine ⟨?_, by rw [hw6, abs_lt]; constructor <;> linarith⟩
        rw [spin_whole, fold_parts, this, hw6, f0, f1, f2]
    · intro it it' o e h
      simp only [wide.long_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with main as ⟨r, hr1, hr2⟩
  step with wipe2 a1
  step with wipe2 b1
  step with wipe2 t
  exact ⟨hr1, hr2⟩
end Dr

end Refine.Pingo
