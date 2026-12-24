import Refine.Pingo.Proof.Draws.Weighed
/-! # The pull in four parts, and its sums -/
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

/-- Part a of x: 26 bits, or the rest. -/
def quarter (a : ℕ) (x : ℤ) : ℤ := if a < 3 then x / 2 ^ (26 * a) % 2 ^ 26 else x / 2 ^ 78
theorem quarter_le (a : ℕ) {x : ℤ} (h : |x| < 2 ^ 100) : |quarter a x| ≤ 2 ^ 26 := by
  rw [abs_lt] at h; rw [abs_le]; unfold quarter; split <;> omega
theorem quarter_sum (x : ℤ) : x = ∑ a ∈ range 4, quarter a x * 2 ^ (26 * a) := by
  simp only [sum_range_succ, sum_range_zero, quarter]; norm_num; omega
theorem spin_quarter (x y : Fin 256 → ℤ) (k) : spin x y k = ∑ a ∈ range 4, spin x (fun i => quarter a (y i)) k * 2 ^ (26 * a) := by
  simp only [spin, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  conv_lhs => rw [quarter_sum (y e)]
  rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
theorem PART_val : nonce.PART = 26#u32 := by simp [nonce.PART]
theorem and26 (x : I128) (m : I64) (h : m.val = 2 ^ 26 - 1) : (IScalar.cast .I64 x &&& m).val = x.val % 2 ^ 26 := by
  have hm : m.bv = BitVec.ofNat 64 (2 ^ 26 - 1) := by apply BitVec.eq_of_toInt_eq; exact h.trans (by decide)
  have c : (IScalar.cast .I64 x).val % 2 ^ 26 = x.val % 2 ^ 26 := by
    rw [IScalar.cast_val_eq]; show x.val.bmod (2 ^ 64) % _ = _
    rw [Int.bmod_def]; split_ifs <;> omega
  rw [← c]
  generalize hy : IScalar.cast .I64 x = y'
  obtain ⟨y, rfl⟩ : ∃ y : I64, y = y' := ⟨y', rfl⟩
  show (y.bv &&& m.bv).toInt = y.bv.toInt % 2 ^ 26
  have e : (y.bv &&& m.bv).toNat = y.bv.toNat % 2 ^ 26 := by
    rw [BitVec.toNat_and, hm, show (BitVec.ofNat 64 (2 ^ 26 - 1)).toNat = 2 ^ 26 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have : y.bv.toNat < 2 ^ 64 := y.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e]
  show (if _ < 2 ^ 64 then _ else _ - ((2 ^ 64 : ℕ) : ℤ)) = (if _ < 2 ^ 64 then _ else _ - ((2 ^ 64 : ℕ) : ℤ)) % _
  split_ifs <;> omega
theorem neg64 (x : I64) (h : |x.val| ≤ 2 ^ 26) : core.num.I64.wrapping_neg x ⦃ r => r.val = -x.val ⦄ := by
  simp only [core.num.I64.wrapping_neg, spec_ok]
  show (-x.bv).toInt = -x.bv.toInt
  rw [BitVec.toInt_neg]; exact Glaze.Rotation.bmod_small (k := 63) (by rw [abs_neg]; exact h.trans_lt (by norm_num))

theorem quarters_spec (p : Std.Array Quad 512#usize) (i : Usize) (hi : i.val < 256) (x : I128) (bx : |x.val| < 2 ^ 100) :
    nonce.centres_loop1_loop0 ⟨0#usize, 4#usize⟩ ⟨p⟩ i x ⦃ r => ∀ n, ∀ a < 4, (cell r.val n a).val =
      if n = 255 - i.val then quarter a x.val else if n = 511 - i.val then -quarter a x.val else (cell p n a).val ⦄ := by
  unfold nonce.centres_loop1_loop0
  refine index_loop _ (fun k (r : Zero' (Std.Array Quad 512#usize)) => ∀ n, ∀ a < 4, (cell r.val n a).val =
    if n = 255 - i.val ∧ a < k then quarter a x.val else if n = 511 - i.val ∧ a < k then -quarter a x.val else (cell p n a).val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨z⟩ ha e h
    have ha : a.val < 4 := by simpa using ha
    simp only [nonce.centres_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, PART_val]
    have ca : (UScalar.cast .U32 a).val = a.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨n, hn⟩
    step as ⟨s, hs⟩
    rw [hn, ca, Int.shiftRight_eq_div_pow] at hs
    refine spec_bind (Pₘ := fun v => v.val = quarter a x.val) ?_ fun v hv => ?_
    · split
      · step as ⟨m, hm⟩
        have vm : m.val = 2 ^ 26 := by rw [hm]; simp [I64.size, I64.numBits, Int.shiftLeft_eq]
        step as ⟨m1, hm1⟩
        rw [and26 _ _ (by omega), hs, quarter, if_pos (by scalar_tac)]; simp
      · have a3 : a.val = 3 := by scalar_tac
        have := quarter_le 3 bx
        simp only [spec_ok, a3]
        rw [IScalar.cast_val_eq, hs, a3]; exact Glaze.Rotation.bmod_small (k := 63) (this.trans_lt (by norm_num))
    step as ⟨j, hj⟩
    step as ⟨r1, back, h1, hback⟩
    rw [← getElem!_pos z.val _ (by simp; omega)] at h1
    step with upd_spec r1 a v (by simpa using ha) as ⟨r2, h2⟩
    step as ⟨j', hj'⟩
    step with get_spec (back r2) j' (by simp; omega) as ⟨r3, h3⟩
    step with get_spec r3 a (by simpa using ha) as ⟨v', hv'⟩
    rw [h3, hback, set_get _ _ _ _ (by simp; omega), if_pos (by omega), h2, set_get _ _ _ _ (by simpa using ha), if_pos rfl] at hv'
    step with neg64 v' (by rw [hv', hv]; exact quarter_le _ bx) as ⟨w, hw⟩
    step as ⟨k, hk⟩
    step as ⟨r4, back', h4, hback'⟩
    rw [← getElem!_pos (back r2).val _ (by simp; omega), hback, set_get _ _ _ _ (by simp; omega), if_neg (by omega)] at h4
    step with upd_spec r4 a w (by simpa using ha) as ⟨r5, h5⟩
    refine ⟨_, rfl, fun n b hb => ?_⟩
    have old := h n b hb
    rw [cell] at old ⊢
    dsimp only at old ⊢
    rw [hback', set_get _ _ _ _ (by simp; omega), hback]
    by_cases c1 : n = k.val
    · rw [if_pos c1, h5, set_get _ _ _ _ (by simpa using ha), h4, ← c1]
      by_cases c2 : b = a.val
      · rw [if_pos c2, if_neg (by omega), if_pos (by omega), hw, hv', hv, c2]
      · rw [if_neg c2, old]; split_ifs <;> first | rfl | omega
    · rw [if_neg c1, set_get _ _ _ _ (by simp; omega)]
      by_cases c3 : n = j.val
      · rw [if_pos c3, h2, set_get _ _ _ _ (by simpa using ha), h1, ← c3]
        by_cases c2 : b = a.val
        · rw [if_pos c2, if_pos (by omega), hv, c2]
        · rw [if_neg c2, old]; split_ifs <;> first | rfl | omega
      · rw [if_neg c3, old]; split_ifs <;> first | rfl | omega
  · rintro it it' z e h
    simp only [nonce.centres_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n a ha => ?_⟩
    rw [h n a ha]; simp [ha]

theorem pulled_spec (head tail : alloc.vec.Vec wide.Wide) (H T : Fin 256 → ℤ) (lh : head.length = 256) (lt : tail.length = 256)
    (hh : ∀ k : Fin 256, ∀ w ∈ head.val[k.val]?, wv w = H k) (ht : ∀ k : Fin 256, ∀ w ∈ tail.val[k.val]?, wv w = T k)
    (bH : ∀ k, |H k| ≤ 2 ^ 220) (P : Fin 256 → ℤ) (hP : ∀ k, P k = (H k * 2 ^ 16 - T k) / 2 ^ 112) (bP : ∀ k, |P k| < 2 ^ 100) (p) :
    nonce.centres_loop1 ⟨0#usize, 256#usize⟩ ⟨head⟩ ⟨tail⟩ p ⦃ r =>
      ∀ n : ℕ, n < 512 → ∀ a < 4, (cell r.val n a).val = ext (fun i => quarter a (P i)) (255 - n) ⦄ := by
  unfold nonce.centres_loop1
  refine index_loop _ (fun k (r : Zero' (Std.Array Quad 512#usize)) => ∀ n : ℕ, n < 512 → 255 - n % 256 < k → ∀ a < 4,
    (cell r.val n a).val = ext (fun i => quarter a (P i)) (255 - n)) _ _ _ _ (by simp) (fun _ _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · rintro i it it' ⟨z⟩ hi e h
    have hi : i.val < 256 := by simpa using hi
    have l1 : i.val < head.val.length := by scalar_tac
    have l2 : i.val < tail.val.length := by scalar_tac
    simp only [nonce.centres_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨w, hw⟩
    have vw : wv w = H ⟨i.val, hi⟩ := hh _ _ (by rw [hw]; exact List.getElem?_eq_getElem l1)
    have b1 := abs_le.1 (bH ⟨i.val, hi⟩)
    step with up_spec w 16#u32 (by simp) (by rw [vw, abs_lt, show (16#u32).val = 16 from rfl]; constructor <;> linarith) as ⟨w1, hw1⟩
    step as ⟨w2, hw2⟩
    have vt : wv w2 = T ⟨i.val, hi⟩ := ht _ _ (by rw [hw2]; exact List.getElem?_eq_getElem l2)
    have b2 := bP ⟨i.val, hi⟩
    have e1 : wv w1 - wv w2 = H ⟨i.val, hi⟩ * 2 ^ 16 - T ⟨i.val, hi⟩ := by rw [hw1, vw, vt]
    rw [hP, ← e1] at b2
    step with minus_spec w1 w2 (by
      rw [abs_lt] at b2 ⊢
      have a1 := Int.lt_ediv_add_one_mul_self (wv w1 - wv w2) (show (0 : ℤ) < 2 ^ 112 by norm_num)
      have a2 := Int.ediv_mul_le (wv w1 - wv w2) (show (2 : ℤ) ^ 112 ≠ 0 by norm_num)
      constructor <;> linarith) as ⟨w3, hw3⟩
    step with down_spec w3 112#u32 (by simp) (by simp) (by rw [hw3]; exact b2.trans (by norm_num)) as ⟨x, hx⟩
    have vx : x.val = P ⟨i.val, hi⟩ := by rw [hx, hw3, hP, e1]
    step with quarters_spec z i hi x (vx ▸ bP _) as ⟨r, hr⟩
    refine ⟨_, rfl, fun n hn c a ha => ?_⟩
    rw [hr n a ha, vx]
    split_ifs with c1 c2
    · rw [ext_pos _ ⟨i.val, hi⟩ _ (by dsimp only; omega)]
    · rw [ext_neg _ ⟨i.val, hi⟩ _ (.inl (by dsimp only; omega))]
    · exact h n hn (by omega) a ha
  · rintro it it' z e h
    simp only [nonce.centres_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun n hn => h n hn (by simp; omega)⟩

theorem gather_spec (sums : Std.Array Quad 256#usize) (i : Usize) (hi : i.val < 256) (c : ℕ → ℤ) (hc : ∀ a < 4, (cell sums i a).val = c a)
    (bc : ∀ a < 4, |c a| ≤ 2 ^ 63) (b : |∑ a ∈ range 4, c a * 2 ^ (26 * a)| < 2 ^ 126) :
    nonce.centres_loop2_loop0_loop0 ⟨0#usize, 4#usize⟩ ⟨sums⟩ i 0#i128 ⦃ x => x.val = ∑ a ∈ range 4, c a * 2 ^ (26 * a) ⦄ := by
  have c0 := abs_le.1 (bc 0 (by omega)); have c1 := abs_le.1 (bc 1 (by omega)); have c2 := abs_le.1 (bc 2 (by omega))
  have small : ∀ a < 4, |c a * 2 ^ (26 * a)| < 2 ^ 127 ∧ |∑ k ∈ range (a + 1), c k * 2 ^ (26 * k)| < 2 ^ 127 := by
    intro a ha
    simp only [sum_range_succ, sum_range_zero, abs_lt, Nat.reduceMul] at b
    obtain ⟨b0, b1⟩ := b
    interval_cases a <;> simp only [sum_range_succ, sum_range_zero, abs_lt, Nat.reduceMul] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
  unfold nonce.centres_loop2_loop0_loop0
  refine index_loop _ (fun k (x : I128) => x.val = ∑ a ∈ range k, c a * 2 ^ (26 * a)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro a it it' x ha e h
    have ha : a.val < 4 := by simpa using ha
    simp only [nonce.centres_loop2_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, PART_val]
    have ca : (UScalar.cast .U32 a).val = a.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step with get_spec sums i (by simpa using hi) as ⟨q, hq⟩
    step with get_spec q a (by simpa using ha) as ⟨u, hu⟩
    have vu : u.val = c a := by rw [hu, hq, ← hc _ ha, cell]
    step as ⟨n, hn⟩
    step as ⟨s, hs⟩
    have hs : s.val = c a * 2 ^ (26 * a.val) := by rw [hs, up128, vu, hn, ca]; exact Glaze.Rotation.shl128 (small a ha).1
    exact ⟨_, rfl, by rw [add128 _ _ (by rw [h, hs, ← sum_range_succ (fun a => c a * 2 ^ (26 * a))]; exact (small a ha).2), h, hs, sum_range_succ]⟩
  · intro it it' x e h
    simp only [nonce.centres_loop2_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Dr

end Refine.Pingo
