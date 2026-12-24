import Refine.PingoHelped.Proof.Dealt.Prime
import Refine.PingoHelped.Proof.Dealt.Binary
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
/-! # One form for each element -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Finset (range)
open Polynomial AdjoinRoot

namespace Gf
/-- Lucas's test, with the prime factors of n - 1 in a list. -/
theorem lucas (n a : ℕ) (l : List ℕ) (h1 : l.prod = n - 1) (hl : ∀ q ∈ l, q.Prime) (ha : (a : ZMod n) ^ (n - 1) = 1)
    (hn : ∀ q ∈ l, (a : ZMod n) ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  refine lucas_primality n a ha fun q hq hd => ?_
  obtain ⟨r, hr, e⟩ := hq.prime.dvd_prod_iff.1 (h1 ▸ hd)
  exact (Nat.prime_dvd_prime_iff_eq hq (hl r hr)).1 e ▸ hn r hr
theorem prime_a : Nat.Prime 41280413 := by norm_num
theorem prime_b : Nat.Prime 8270737 := by norm_num
theorem prime_c : Nat.Prime 342102278052729763 :=
  lucas _ 2 [2, 3, 167, 41280413, 8270737] (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl) <;> first | exact prime_a | exact prime_b | norm_num)
    (by reduce_mod_char)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide)
theorem prime_p : Nat.Prime 1208925819614629174706083 :=
  lucas _ 3 [2, 3, 3, 3, 31, 2111, 342102278052729763] (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact prime_c | norm_num)
    (by reduce_mod_char)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide)

/-- Each element of B but zero is a power of y. -/
theorem powers : ∀ n < 32, n ≠ 0 → ∃ k < 31, dbl^[k] 1 = n := by decide +kernel
theorem dbl_iter (k : ℕ) : dbl^[k] 1 < 32 ∧ ofB (dbl^[k] 1) = yB ^ k := by
  induction k with
  | zero => exact ⟨by simp, isB_one.2.trans (pow_zero _).symm⟩
  | succ k ih => rw [Function.iterate_succ_apply', ofB_dbl ih.1, ih.2]; exact ⟨(dbl_bits _ ih.1).1, (pow_succ' yB k).symm⟩
theorem inverse_B (x : B) (h : x ≠ 0) : x * x ^ 30 = 1 := by
  obtain ⟨n, hn, rfl⟩ := ofB_onto x
  obtain ⟨k, -, rfl⟩ := powers n hn fun e => h (e ▸ ofB_zero)
  have y31 : yB ^ 31 = 1 := by rw [← (dbl_iter 31).2, show dbl^[31] 1 = 1 by decide +kernel]; exact isB_one.2
  rw [(dbl_iter k).2, ← pow_succ', ← pow_mul, mul_comm, pow_mul, y31, one_pow]

theorem form_fp (b : Bytes) (x : Fp) (h : b.length = 10) : getFp b = some x ↔ b = putFp x := by
  have big : p < 256 ^ 10 := by unfold p; norm_num
  unfold getFp putFp
  constructor
  · intro e
    split at e
    · cases e; rw [ZMod.val_cast_of_lt ‹_›, ← h, le_number]
    · cases e
  · rintro rfl
    rw [number_le, Nat.mod_eq_of_lt (x.val_lt.trans big), if_pos x.val_lt, ZMod.natCast_zmod_val]
theorem ofK_onto (x : K) : ∃ a b c, x = ofK a b c := by
  obtain ⟨a, h⟩ := root_spans (g := (X ^ 3 - 3 : Fp[X])) (monic_X_pow_sub_C (3 : Fp) (by norm_num)) (natDegree_X_pow_sub_C (n := 3) (r := (3 : Fp)))
    (by norm_num) x
  exact ⟨a 0, a 1, a 2, by simpa [Finset.sum_range_succ, ofK] using h⟩
theorem form_k (b : Bytes) (x : K) (h : b.length = 30) : getK b = some x ↔ b = putK x := by
  obtain ⟨u, v, w, rfl⟩ := ofK_onto x
  have cut : b = (b.drop (10 * 0)).take 10 ++ (b.drop (10 * 1)).take 10 ++ (b.drop (10 * 2)).take 10 := by
    rw [List.take_of_length_le (l := b.drop (10 * 2)) (by simp [h]), List.append_assoc, show b.drop (10 * 2) = (b.drop (10 * 1)).drop 10 by simp,
      List.take_append_drop]
    exact (List.take_append_drop 10 b).symm
  have f (i : ℕ) (hi : i < 3) (z) := form_fp ((b.drop (10 * i)).take 10) z (by simp [h]; omega)
  rw [putK_ofK, getK, getAll_succ, getAll_succ, getAll_succ, show getAll 0 b = some [] from rfl]
  constructor
  · intro e
    rcases e0 : getFp ((b.drop (10 * 0)).take 10) with _ | x0 <;> rcases e1 : getFp ((b.drop (10 * 1)).take 10) with _ | x1 <;>
      rcases e2 : getFp ((b.drop (10 * 2)).take 10) with _ | x2 <;> rw [e0, e1, e2] at e <;> try cases e
    obtain ⟨rfl, rfl, rfl⟩ := ofK_inj (a := x0) (b := x1) (c := x2) (Option.some.inj e)
    rw [cut, (f 0 (by omega) _).1 e0, (f 1 (by omega) _).1 e1, (f 2 (by omega) _).1 e2]
  · intro e
    have lu := putFp_length u
    have lv := putFp_length v
    have lw := putFp_length w
    rw [(f 0 (by omega) u).2 (by rw [e]; simp [lu]), (f 1 (by omega) v).2 (by rw [e]; simp [List.drop_append, lu, lv]),
      (f 2 (by omega) w).2 (by rw [e]; simp [List.drop_append, lu, lv, lw])]
    rfl
theorem form_l (b : Bytes) (x : L) (h : b.length = 32) : getL b = some x ↔ b = putL x := by
  unfold getL
  constructor
  · intro e
    split at e
    · rw [← Option.some.inj e, putL_ofL ‹_›, ← h, le_number]
    · cases e
  · intro e
    obtain ⟨n, hn, en⟩ := ofL_onto x
    rw [e, ← en, putL_ofL hn, number_le, Nat.mod_eq_of_lt (hn.trans (by norm_num)), if_pos hn]
end Gf
open Gf

theorem forms : Forms := ⟨(show p = 1208925819614629174706083 by unfold p; norm_num) ▸ prime_p, inverse_B, form_fp, form_k, form_l⟩

end Refine.PingoHelped.Dealt
