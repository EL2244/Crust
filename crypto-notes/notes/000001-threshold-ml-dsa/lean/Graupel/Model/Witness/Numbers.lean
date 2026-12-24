import Graupel.Model.Statement
/-! # Checks on the numbers of the model

The constants agree with the specification's, by evaluation in the kernel. The values `C` and `D` at the slots read
powers of `7 + θ` with exponents near `2 ^ 68`, so they are evaluated by squaring, after a proof that squaring gives the
same power. -/
noncomputable section
namespace Graupel.Model
open Classical Finset Function Common

theorem constants : Constants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by decide +kernel : chainPrimes.Nodup ∧ chainPrimes.length = 34 ∧ ∀ p ∈ chainPrimes, p % 197120 = 1).1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold gammaFactor; norm_num [P4, Graupel.P, q]
  · unfold gammaFactor; norm_num [P4, Graupel.P, q]
  · decide +kernel

/-- The power `x ^ n` by squaring, with `f` steps. -/
def fastPow {M : Type} [Monoid M] (x : M) : ℕ → ℕ → M
  | 0, _ => 1
  | f + 1, n => if n % 2 = 0 then fastPow x f (n / 2) * fastPow x f (n / 2) else fastPow x f (n / 2) * fastPow x f (n / 2) * x
theorem fastPow_eq {M : Type} [Monoid M] (x : M) : ∀ f n, n < 2 ^ f → fastPow x f n = x ^ n
  | 0, n, h => by rw [pow_zero, Nat.lt_one_iff] at h; subst h; rw [pow_zero]; rfl
  | f + 1, n, h => by
    have h2 : n / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have e : x ^ n = x ^ (n / 2) * x ^ (n / 2) * x ^ (n % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    simp only [fastPow, fastPow_eq x f (n / 2) h2, e]
    split_ifs with m
    · rw [m, pow_zero, mul_one]
    · rw [show n % 2 = 1 by omega, pow_one]
theorem pairRoot_fast (e : ℕ) (he : e < 385) :
    pairRoot e = fastPow (fastPow (⟨7, 1⟩ : PairRing) 70 (3 * 769 ^ 6 * 512)) 9 e := by
  rw [pairRoot, fastPow_eq _ 9 e (he.trans (by norm_num)), fastPow_eq _ 70 _ (by norm_num)]
theorem slot_constants : SlotConstants := by
  constructor
  · rw [keyRowCofactor, Finset.sum_congr rfl fun i _ => by rw [pairRoot_fast _ (Nat.mod_lt _ (by norm_num))]]
    decide +kernel
  · rw [pairDelta, Finset.sum_congr rfl fun i _ => by rw [pairRoot_fast _ (Nat.mod_lt _ (by norm_num))]]
    decide +kernel

theorem high_bits : HighBits := by unfold HighBits; decide +kernel

theorem layout : Layout := by
  intro D i h
  have := i.2
  unfold lockColumns; rw [dif_pos h]; unfold lockInRows lockPosition
  refine (dif_pos ?_).trans (congrArg D (Fin.ext ?_))
  · dsimp only; omega
  · dsimp only; omega

/-- The parts with the coefficient 1 at the first place and 0 elsewhere. -/
def unitParts : Parts := Pi.single 0 (Pi.single 0 1)
theorem element_unitParts :
    (RingSk.element unitParts : ℂ) = unitRoot 5 * (unitRoot 7 * unitRoot 11) := by
  rw [RingSk.element, partsValue, Fintype.sum_eq_single 0 fun a ha => by simp [unitParts, ha],
    Fintype.sum_eq_single 0 fun k hk => by simp [unitParts, hk]]
  simp [unitParts, RingSk.zeta5, RingSk.ofOk, RingOk.X, RingOk.zeta7, RingOk.zeta11]
theorem unitRoot_ne (m : ℕ) : unitRoot m ≠ 0 := Complex.exp_ne_zero _
theorem key_rows : KeyRows := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, 0, 0, [0], (0, 0), (unitParts, 0), (0, 0), 0, 0, fun h => ?_⟩
  have e := congrArg (fun y : RingSk => (y : ℂ)) h
  simp only [Row.limb, Row.gadget, Row.specials, List.mem_singleton, if_true, List.take_zero, List.prod_nil] at e
  have z : RingSk.element 0 = 0 := by simp [RingSk.element, partsValue]
  rw [z] at e
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero, element_unitParts] at e
  push_cast at e
  have ne : (unitRoot 5 * (unitRoot 7 * unitRoot 11)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (unitRoot_ne 5) (mul_ne_zero (unitRoot_ne 7) (unitRoot_ne 11)))
  rw [mul_one, mul_one, zero_pow two_ne_zero] at e
  exact ne e.symm
end Graupel.Model
