import Sylvanite.Proof.Impl.RingMul
import Sylvanite.Proof.Impl.Ntt
import Sylvanite.Proof.Impl.ZqNew
/-! `Ring::new` establishes the invariant that the other functions of ring.rs assume. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

theorem Ring.new_spec (q psi : U64) (logn : Usize) (hq : QOk q.val) (hp : q.val.Prime)
    (hl : logn.val ≤ 15) (hpsi : psi.val < q.val) (h : (psi.val : ZMod q.val) ^ 2 ^ logn.val = -1) :
    ring.Ring.new q psi logn ⦃ r => Ring.WF r q.val (2 ^ logn.val) logn.val psi.val ⦄ := by
  unfold ring.Ring.new
  step with Impl.new_spec as ⟨z, hz⟩
  step with Ntt.new_spec hz hp as ⟨t, ht⟩
  step with one_shl_spec as ⟨n, hn⟩
  exact ⟨hp, hz, rfl, hn, h, ht⟩

/-- The hypotheses hold for q = 4095 * 2^18 + 1, degree 256. -/
example : QOk 1073479681 ∧ Nat.Prime 1073479681 ∧ (932272714 : ZMod 1073479681) ^ 256 + 1 = 0 := by
  refine ⟨by decide, lucas_primality _ (11 : ZMod 1073479681) (by reduce_mod_char) fun p hp hd => ?_,
    by reduce_mod_char⟩
  have : p ∈ Nat.primeFactors (2 ^ 18 * 4095) := Nat.mem_primeFactors.2 ⟨hp, hd, by norm_num⟩
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_prime_pow (by norm_num)
    Nat.prime_two, show Nat.primeFactors 4095 = {3, 5, 7, 13} by simp [Nat.primeFactors]] at this
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

end Sylvanite.Impl
