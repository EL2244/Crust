import RerandomisableKeys.SecondMomentRetry
import Mathlib
/-! ML-DSA's ring as 256 slots, and the collision probability col(N, S) of Lemma 3. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset
abbrev q : ℕ := 8380417
instance : Fact q.Prime := ⟨by norm_num⟩
abbrev Fq := ZMod q
/-- the roots of X ^ 256 + 1: the odd powers of 1753 -/
def ω (s : Fin 256) : Fq := 1753 ^ (2 * s.val + 1)
/-- the value of the polynomial with coefficients a in slot s -/
def slotOf (a : Fin 256 → ℤ) (s : Fin 256) : Fq := ∑ i, a i * ω s ^ i.val
/-- two polynomials with coefficients uniform on an interval of width N agree on the slots S -/
noncomputable def col (N : ℕ) (S : Finset (Fin 256)) : ℝ :=
  Pr fun p : (Fin 256 → Fin N) × (Fin 256 → Fin N) => ∀ s ∈ S, slotOf (fun i => (p.1 i : ℕ)) s = slotOf (fun i => (p.2 i : ℕ)) s
theorem root_256 : (1753 : Fq) ^ 256 = -1 := by decide +kernel
theorem ω_256 (s) : ω s ^ 256 = -1 := by rw [ω, ← pow_mul, mul_comm, pow_mul, root_256, Odd.neg_one_pow ⟨_, rfl⟩]
theorem root_prim : IsPrimitiveRoot (1753 : Fq) 512 := by
  have := orderOf_eq_prime_pow (x := (1753 : Fq)) (p := 2) (n := 8) (by rw [show 2 ^ 8 = 256 by norm_num, root_256]; decide +kernel)
    (by rw [show 2 ^ (8 + 1) = 256 * 2 by norm_num, pow_mul, root_256]; norm_num)
  exact (show 2 ^ (8 + 1) = 512 by norm_num) ▸ this ▸ IsPrimitiveRoot.orderOf _
theorem ω_inj : Function.Injective ω := fun s t e => Fin.ext (by have := root_prim.pow_inj (by omega) (by omega) e; omega)
theorem slotOf_add (a b s) : slotOf (a + b) s = slotOf a s + slotOf b s := by simp [slotOf, add_mul, sum_add_distrib]
theorem slotOf_sub (a b s) : slotOf (a - b) s = slotOf a s - slotOf b s := by simp [slotOf, sub_mul, sum_sub_distrib]
end EitherOrderSigning.ManyMessageSet.Slots
