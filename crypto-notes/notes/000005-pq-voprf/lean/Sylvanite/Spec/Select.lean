import Sylvanite.Spec.Protocol
/-! How check slots are assigned to main slots, and what it means for a wrong reply to be caught. -/
open scoped ENNReal
namespace Sylvanite

/-- Each of `n` check slots repeats main slot `i` or is a dummy, by a uniform bit. -/
noncomputable def selBits {ι : Type} (n : ℕ) (i : ι) : PMF (Fin n → Option ι) :=
  (PMF.uniformOfFintype (Fin n → Bool)).map fun b j => if b j then some i else none

/-- The list `0` (`reps` times), `1` (`reps` times), …, then dummies. -/
def batchList (nMain reps n : ℕ) (j : Fin n) : Option (Fin nMain) :=
  if h : j.val < nMain * reps then some ⟨j.val / reps, Nat.div_lt_of_lt_mul (mul_comm nMain reps ▸ h)⟩
  else none

/-- That list in a uniform order. -/
noncomputable def selBatch (nMain reps n : ℕ) : PMF (Fin n → Option (Fin nMain)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ j => batchList nMain reps n (σ j)

/-- A reply whose main values are off by factors `δ ≠ 1` shifts the expected check values by
an amount that cannot be predicted with probability above `ε`. -/
def SelSound (P : Params) (Dsel : PMF (Fin P.nChk → Option (Fin P.nMain))) (ε : ℝ≥0∞) : Prop :=
  ∀ δ : Fin P.nMain → P.F, (∀ i, δ i ^ P.l = 1) → δ ≠ 1 → ∀ v,
    Pr Dsel (fun sel => P.fold (fun j => ((sel j).map δ).getD 1) = v) ≤ ε

end Sylvanite
