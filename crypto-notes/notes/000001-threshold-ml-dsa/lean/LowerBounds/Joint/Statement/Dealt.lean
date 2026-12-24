import LowerBounds.Joint.Statement.Nonce

/-!
# Dealt nonces cost stored entropy

Statement only; `LowerBounds.Joint.Main` proves the claim.

The other claims give the whole key to the coalition, so a nonce that the key fixes hides nothing there. Here the coalition
sees less, and what it lacks of the key must pay for what the nonces hide beyond local pieces.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- **Stored secrets.** In a protocol of messages alone, let `g h` be what a real coalition against `h` sees: with the whole key
it gives the view of all but `h`. For nonces with `n` coordinates in all, each a short sum of pieces, the entropy of the nonces
given `g h`, less the entropy of the key given `g h`, obeys both bounds on calls with no call. -/
def ClaimDealt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M T : Type}
    [DecidableEq M] (π : Protocol ι X K M Unit Unit) (n : ℕ) (q W : ℤ) (Y : (K × ∀ i, X i) → Fin n → ℤ)
    (g : ι → (K × ∀ i, X i) → T), 0 < n → π.ShortSum q W Y → 2 * W < q →
    (∀ h z z', g h z = g h z' → z.1 = z'.1 → π.others h z = π.others h z') →
    ∑ h, (2 : ℝ) ^ ((condEnt π.wt (g h) Y - condEnt π.wt (g h) Prod.fst) / n) ≤ W + Fintype.card ι ∧
    ∑ h, (2 : ℝ) ^ (2 * (condEnt π.wt (g h) Y - condEnt π.wt (g h) Prod.fst) / n) / (2 * Real.pi * Real.exp 1) ≤
      (∑ k, π.var fun z => Y z k) / n + Fintype.card ι / 12

end LowerBounds.Joint
