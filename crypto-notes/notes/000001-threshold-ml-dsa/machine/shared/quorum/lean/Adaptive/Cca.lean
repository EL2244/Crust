import Adaptive.Stmt
/-! The game with openings, against IND-CCA. -/
namespace Threshold.Moulin
open Skel E2E.RO E2E.AK

/-- With failures of chance δ: one advantage for each of k keys and r ciphertexts, for c calls and q tests; each adversary decapsulates c times at most. -/
def Opened (cca : (k r : Nat) → KemA → Nat → Nat → Bytes → Bytes → Ky → Prog Bytes Ky Bool) : Prop :=
  ∀ (δ γ : Rat), mlkem.toKem.Good δ γ → ∀ k r c q (D : KemA), D.Budget OQ.isUse c → D.Budget OQ.isTest q →
    advOpen mlkem k r D ≤ lsum (List.range k) (fun u => lsum (List.range r) fun t => advCCA mlkem.toKem (cca k r D u t)) +
      k * r * (δ + 2 * c * γ + q / 2 ^ 256) ∧ ∀ u t e x y, (cca k r D u t e x y).Budget (fun _ => 1) c
end Threshold.Moulin
