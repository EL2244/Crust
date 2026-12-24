import Faest.QProof.IcmSanity
import Faest.QProof.IcmCipher
/-! A uniform transposition. -/
namespace Faest.QI
open Prog hiding pure bind
variable {κ n : Nat}

theorem avg_pt (a : BitVec n) : avg (fun z => ind (z = a)) = 1 / 2 ^ n := by
  rw [avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl

theorem moves (x a t : BitVec n) :
    ind (swap a t x ≠ x) = ind (a = x) + ind (t = x) - 2 * (ind (a = x) * ind (t = x)) := by
  unfold swap
  by_cases e : a = x <;> by_cases e' : t = x <;> simp [e, e', ind_true, ind_false, Ne.symm] <;> grind

theorem swapInSane : SwapInSane := fun κ n => by
  refine ⟨fun ⟨k, x, t⟩ => ?_, fun E => ⟨fun k x t => ⟨?_, ?_, fun j z h => ?_⟩, fun hE => ⟨fun T k x => ?_, fun k x => ?_⟩⟩⟩
  · simp only [prob_eq, expect_bind, expect_pure, expect_bits, beq_iff_eq, Prod.mk.injEq, ind_and, avg_mul_left,
      avg_mul_right, avg_pt]
    simp only [Rat.div_def, Rat.inv_mul_rev]; grind
  · simp [Cipher.swapIn, swap]
  · simp only [Cipher.swapIn, swap, ite_true]; split <;> simp [*]
  · rcases h with h | h <;> simp [Cipher.swapIn, swap, h]
  · simp only [Cipher.swapIn, hE]; split <;> simp only [swap_swap]
  · have inj a b : E.enc k a = E.enc k b ↔ a = b := ⟨fun e => by rw [← hE k a, e, hE], fun e => by rw [e]⟩
    have e (j a t) : ind (((E.swapIn (j, a, t)).enc k x != E.enc k x) = true) = ind (j = k) * ind (swap a t x ≠ x) := by
      by_cases h : j = k
      · subst h; simp [Cipher.swapIn, inj, ind_true]
      · simp [Cipher.swapIn, Ne.symm h, h, ind_false]
    simp only [prob_eq, expect_bind, expect_pure, expect_bits, e, moves, avg_mul_left, avg_mul_right, avg_pt,
      Ideal.Guess.avg_sub, avg_add, avg_const]
    simp only [Rat.div_def, Rat.inv_mul_rev]; grind

end Faest.QI
