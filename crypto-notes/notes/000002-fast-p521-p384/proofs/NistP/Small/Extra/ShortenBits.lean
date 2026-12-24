import NistP.Small.Extra.ShortenText
import NistP.Small.Extra.ShortenMath
/-! # The functions that shorten calls: those that only read -/
namespace NistP.Small.Shorten
open NistP.Edge
set_option exponentiation.threshold 700
/-- Word i of a number of nine words -/
theorem word (a : ℕ) {i : ℕ} (h : i < 9) : unle (slice (le 72 a) (8 * i) 8) = a / 2 ^ (64 * i) % 2 ^ 64 := by
  have : slice (le 72 a) (8 * i) 8 = le 8 (a / 2 ^ (64 * i)) := by
    apply List.ext_getElem (by simp [slice]; omega)
    intro j h1 h2
    simp [slice, le, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, ← Nat.mul_assoc]
  rw [this, unle_le]; rfl

theorem clz {w : ℕ} (h0 : w ≠ 0) (h : w < 2 ^ 64) : Op.clz.eval ⟨64, false, true⟩ w 0 = some (64 - size w) := by
  have s1 : size w ≤ 64 := size_le.2 h
  have s0 : 0 < size w := lt_size.2 (by omega)
  refine List.find?_range_eq_some.2 ⟨?_, by simp; omega, fun j hj => ?_⟩
  · exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (lt_size.1 (by dsimp only; omega)) (size_le.1 (by dsimp only; omega))
  · simpa using Nat.testBit_lt_two_pow (size_le.1 (by omega))

variable {P : Program} {X : Outside} {ρ γ} (hP : P.Has text ρ γ) {m : Mem} {w x y : Ptr} {a b s t k : ℕ}
include hP

theorem negative (hx : m.ok x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (ha : a < 2 ^ 576) :
    Ran P X (ρ "curve.c:negative") [.ptr x] m (.int (decide (¬ a < 2 ^ 575)).toNat) m := by
  have w := word a (i := 8) (by decide)
  have l : unle (slice (le 72 a) 64 8) < 2 ^ 64 := w ▸ Nat.mod_lt _ (by decide)
  edge_enter hP
  edge
  rw [w, Nat.shiftRight_eq_div_pow]
  by_cases q : a < 2 ^ 575 <;> simp only [q, not_true, not_false_iff, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, Val.int.injEq] <;> omega

theorem length_of (hx : m.ok x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (ha : a < 2 ^ 576) : Ran P X (ρ "curve.c:length_of") [.ptr x] m (.int (size a)) m := by
  edge_enter hP
  edge
  edge_loop (fun i : ℕ => [(1, .int i)]) _ (fun i => i ≤ 8 ∧ a < 2 ^ (64 * (i + 1))) (fun i => i)
  · edge_again 8
  edge_turn i ⟨h8, hi⟩
  edge
  have w := word a (i := i) (by omega)
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))] at w
  edge_split h0
  · edge
    edge_again (i - 1)
    rw [show i - 1 + 1 = i by omega]
    have := h0.2; rw [w] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this
  · edge
    edge_split h1
    · obtain ⟨z, ez⟩ : ∃ z, unle (slice (le 72 a) (8 * i) 8) = z := ⟨_, rfl⟩
      rw [ez] at w h1
      have lz : z < 2 ^ 64 := w ▸ Nat.div_lt_of_lt_mul (by rwa [← pow_add])
      have s1 : size z ≤ 64 := size_le.2 lz
      have s0 : 0 < size z := lt_size.2 (by omega)
      have p := Nat.two_pow_pos (64 * i)
      have e : size a = 64 * i + size z := le_antisymm (size_le.2 (by rw [pow_add, mul_comm]; exact (Nat.div_lt_iff_lt_mul p).1 (w ▸ size_le.1 le_rfl)))
        (by have : 64 * i + (size z - 1) < size a := lt_size.2 (by rw [pow_add, mul_comm]; exact (Nat.le_div_iff_mul_le p).1 (w ▸ lt_size.1 (by omega))); omega)
      edge
      refine Opt.intro (ez ▸ clz h1 lz) ?_
      edge
      rw [ez, e]; congr 1; omega
    · edge
      obtain rfl : i = 0 := by omega
      obtain rfl : a = 0 := by rw [w] at h1; simpa using h1
      rfl

theorem bits_at (hx : m.ok x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (hk : k < 512) (ha : a < 2 ^ (k + 64)) :
    Ran P X (ρ "curve.c:bits_at") [.ptr x, .int k] m (.int (a / 2 ^ k)) m := by
  have w0 := word a (i := k / 64) (by omega)
  have w1 := word a (i := k / 64 + 1) (by omega)
  have l0 := w0 ▸ Nat.mod_lt _ (Nat.two_pow_pos 64)
  have l1 := w1 ▸ Nat.mod_lt _ (Nat.two_pow_pos 64)
  edge_enter hP
  edge
  rw [w0, w1, show 18446744073709551616 = 2 ^ 64 from rfl]
  refine congrArg _ (Nat.eq_of_testBit_eq fun i => ?_)
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : k % 64 + i < 64
  · simp [c, show ¬ 1 ≤ i - (63 - k % 64) by omega, show k % 64 + i + 64 * (k / 64) = i + k by omega]
  by_cases d : i < 64
  · simp [c, d, show 1 ≤ i - (63 - k % 64) by omega, show 63 - k % 64 ≤ i by omega, show i - (63 - k % 64) < 64 by omega, show i - (63 - k % 64) - 1 < 64 by omega, show i - (63 - k % 64) - 1 + 64 * (k / 64 + 1) = i + k by omega]
  · simp [c, d, Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos (show k + 64 ≤ i + k by omega)))]

end NistP.Small.Shorten
