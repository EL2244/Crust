import MirroredPick.Statement.Forms
import PooledBatch.Proof.Field
/-! # Quadratic characters modulo `P` by Euler's criterion -/
namespace MirroredPick

/-- `P` as a numeral. -/
def Pn : ℕ := 4721961158903181869057
theorem Pn_eq : Pn = P := rfl

/-- One hexadecimal digit `d` of a power of `x`. -/
def digitStep (a x d : ℕ) : ℕ := Nat.mod (Nat.mul (Nat.pow a 16) (Nat.pow x d)) Pn
/-- Four squarings. -/
def pow16 (a : ℕ) : ℕ := Nat.mod (Nat.pow a 16) Pn
/-- Sixteen squarings. -/
def pow65536 (a : ℕ) : ℕ := pow16 (pow16 (pow16 (pow16 a)))
/-- `x^((P - 1)/2)` modulo `P`, with `524,243 = 7FFD3` in base 16 and 52 squarings. -/
def euler (x : ℕ) : ℕ :=
  pow16 (pow65536 (pow65536 (pow65536 (digitStep (digitStep (digitStep (digitStep (digitStep 1 x 7) x 15) x 15) x 13) x 3))))
/-- The value 1 for a nonzero square, and `P - 1` for a non-square. -/
def chi (z : ℤ) : ℕ := euler (Int.toNat (Int.emod z (Int.ofNat Pn)))
/-- The test that `z` is a nonzero square, or a non-square. -/
def has (z : ℤ) (square : Bool) : Bool := Nat.beq (chi z) (bif square then 1 else 4721961158903181869056)

theorem cast_digitStep (a x d : ℕ) : (digitStep a x d : ZMod P) = (a : ZMod P) ^ 16 * (x : ZMod P) ^ d := by
  show ((a ^ 16 * x ^ d % P : ℕ) : ZMod P) = _
  rw [ZMod.natCast_mod]; push_cast; rfl

theorem cast_pow16 (a : ℕ) : (pow16 a : ZMod P) = (a : ZMod P) ^ 16 := by
  show ((a ^ 16 % P : ℕ) : ZMod P) = _
  rw [ZMod.natCast_mod]; push_cast; rfl

theorem cast_euler (x : ℕ) : (euler x : ZMod P) = (x : ZMod P) ^ (P / 2) := by
  have e : P / 2 = ((((7 * 16 + 15) * 16 + 15) * 16 + 13) * 16 + 3) * 16 * 16 * 16 * 16 * 16 * 16 * 16 * 16 * 16 * 16 * 16 * 16 * 16 := by
    decide
  simp only [euler, pow65536, cast_pow16, cast_digitStep, Nat.cast_one, one_pow, one_mul]
  rw [e]
  simp only [pow_mul, pow_add]

theorem cast_chi (z : ℤ) : (chi z : ZMod P) = (z : ZMod P) ^ (P / 2) := by
  rw [chi, cast_euler]
  congr 1
  have h : (0 : ℤ) ≤ z % (P : ℕ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne P)
  show (((z % (P : ℕ)).toNat : ℕ) : ZMod P) = z
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, ZMod.intCast_mod]

theorem has_spec {z : ℤ} {square : Bool} (h : has z square = true) :
    (z : ZMod P) ≠ 0 ∧ (IsSquare (z : ZMod P) ↔ square = true) := by
  have e := cast_chi z
  rw [Nat.eq_of_beq_eq_true h] at e
  have m : ((4721961158903181869056 : ℕ) : ZMod P) = -1 := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← Nat.cast_succ]; exact ZMod.natCast_self P
  have z0 : (z : ZMod P) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at e
    cases square
    · rw [cond_false, m] at e; exact one_ne_zero (neg_eq_zero.1 e)
    · rw [cond_true, Nat.cast_one] at e; exact one_ne_zero e
  refine ⟨z0, ?_⟩
  rw [ZMod.euler_criterion P z0, ← e]
  cases square
  · rw [cond_false, m]; simpa using PooledBatch.neg_one_ne_one
  · simp

theorem run_has : (List.range 39).all (fun i => has (N - 36 + i) (36 ≤ i)) = true ∧ has 3 false = true := by
  decide +kernel

/-- The characters on the run around `N`. -/
theorem run_spec {z : ℤ} (h0 : N - 36 ≤ z) (h1 : z ≤ N + 2) : (z : ZMod P) ≠ 0 ∧ (IsSquare (z : ZMod P) ↔ N ≤ z) := by
  have h := has_spec (List.all_eq_true.1 run_has.1 (z - (N - 36)).toNat (List.mem_range.2 (by omega)))
  rw [show N - 36 + ((z - (N - 36)).toNat : ℤ) = z by omega, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.trans (by omega)⟩

theorem three_spec : ((3 : ℤ) : ZMod P) ≠ 0 ∧ ¬ IsSquare ((3 : ℤ) : ZMod P) :=
  ⟨(has_spec run_has.2).1, by simpa using (has_spec run_has.2).2⟩

theorem place : Place := by
  refine ⟨fun i hi => ?_, by simpa using three_spec.2, fun i hi => ?_, by decide, by decide⟩
  · rw [Finset.mem_Icc] at hi
    rw [(run_spec (by omega) (by omega)).2]; omega
  · rw [Finset.mem_Icc] at hi
    exact ⟨(run_spec (by omega) (by omega)).1, (run_spec (by omega) (by omega)).2.2 (by omega)⟩

/-- The verdict that row `τ` owes at the sum `s` of the low part and the bits `b₅`, `b₆`. -/
def owes (τ b₅ b₆ s : ℕ) : Bool :=
  decide (τ / 32 < b₅ + 2 * b₆) || (decide (τ / 32 = b₅ + 2 * b₆) && decide ((counts (1, 1) τ 5).1 ≤ s))

/-- The characters of row `τ` at its four places. -/
def rowOk (τ : ℕ) : Bool :=
  (List.range 2).all fun b₅ => (List.range 2).all fun b₆ =>
    (List.range ((counts (1, 1) τ 5).1 + (counts (1, 1) τ 5).2)).all fun s =>
      has ((table.getD τ 0).1 + s + (table.getD τ 0).2.1 * b₅ + (table.getD τ 0).2.2 * b₆) (owes τ b₅ b₆ s)

end MirroredPick
