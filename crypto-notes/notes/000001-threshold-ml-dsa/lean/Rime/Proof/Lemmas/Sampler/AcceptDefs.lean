import Mathlib

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Rime

def trialsP0 (Z : ℕ) : ℤ :=
  ((List.range' 1 8).foldl (fun (pu : ℤ × ℤ) (i : ℕ) =>
    (pu.1 + Int.fdiv (-pu.2) ((Z : ℤ) * i), Int.fdiv (-pu.2) ((Z : ℤ) * i))) (2 ^ 256, 2 ^ 256)).1 - 32

def trials (Z : ℕ) : List ℤ :=
  ((List.range 64).foldl (fun (st : ℤ × List ℤ) _ =>
    (Int.fdiv (st.1 * st.1) (2 ^ 256), Int.fdiv st.1 (2 ^ 192) :: st.2)) (trialsP0 Z, [])).2.reverse

def accept (T : List ℤ) (E : ℤ) (u : ℕ → ℕ) : Bool :=
  decide (E ≤ 0) || (List.range 64).all fun j => !(E.toNat.testBit j) || decide ((u j : ℤ) < T.getD j 0)

noncomputable def accProb (T : List ℤ) (E : ℤ) : ℝ :=
  ((Finset.univ.filter fun u : Fin 64 → Fin (2 ^ 64) =>
      accept T E (fun j => if h : j < 64 then (u ⟨j, h⟩ : ℕ) else 0) = true).card : ℝ) / 2 ^ (64 * 64)

def AcceptClaim (Z : ℕ) : Prop :=
  ∀ E : ℤ, E < 2 ^ 58 →
    accProb (trials Z) E ≤ min 1 (Real.exp (-(E : ℝ) / Z)) ∧
      min 1 (Real.exp (-(E : ℝ) / Z)) - 2 ^ (-58 : ℤ) ≤ accProb (trials Z) E

end Rime.Lemmas.Sampler.Rime
