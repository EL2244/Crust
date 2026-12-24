import Adaptive.Seed
/-! The game with openings of seeds, from IND-CCA of ML-KEM. -/
namespace Threshold.Moulin
open Skel E2E.RO
open E2E.AK (OQ OA Ky advOpen)

/-- As Opened, where an opening reveals the seed. -/
def OpenedS (cca : (k r : Nat) → Prog (OQ mlkemS) (OA mlkemS) Unit → Nat → Nat → Bytes → Bytes → Ky → Prog Bytes Ky Bool) : Prop :=
  ∀ (δ γ : Rat), mlkem.toKem.Good δ γ → ∀ (k r c q : Nat) (D : Prog (OQ mlkemS) (OA mlkemS) Unit), D.Budget OQ.isUse c → D.Budget OQ.isTest q →
    advOpen mlkemS k r D ≤ lsum (List.range k) (fun u => lsum (List.range r) fun t => advCCA mlkem.toKem (cca k r D u t)) +
      k * r * (δ + 2 * c * γ + q / 2 ^ 256) ∧ ∀ u t e x y, (cca k r D u t e x y).Budget (fun _ => 1) c
end Threshold.Moulin
