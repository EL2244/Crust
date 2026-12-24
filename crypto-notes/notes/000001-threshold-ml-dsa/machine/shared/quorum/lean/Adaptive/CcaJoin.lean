import Adaptive.End
import Moulin.CcaJoin
/-! The bounds with openings, joined to IND-CCA. -/
namespace Threshold.Moulin
open Skel
open E2E.RO (advCCA)
open E2E.AK (Ky advOpen)

/-- As Below, with one advantage against IND-CCA for each of k keys and r ciphertexts in the place of the game with openings. Each of these
adversaries decapsulates at most 2^9 (n + e) times. -/
def BelowCca (cca : (k r : Nat) → KemA → Nat → Nat → Bytes → Bytes → Ky → Prog Bytes Ky Bool) (x y : Rat) (D : KemA) (z : Size) (e : Nat)
    (γ δ : Rat) : Prop :=
  x ≤ 21 / 20 * (y + (lsum (List.range z.k) (fun u => lsum (List.range z.r) fun t => advCCA mlkem.toKem (cca z.k z.r D u t)) +
      z.k * z.r * (δ + 2 * (2 ^ 9 * (z.n + e) : Nat) * γ + (z.all e : Nat) / 2 ^ 256)) + deltaA γ (z.all e) (z.n + e) (z.k * z.r)) ∧
    ∀ u t a b c, (cca z.k z.r D u t a b c).Budget (fun _ => 1) (2 ^ 9 * (z.n + e))
/-- **Each bound of the shape Below is a bound on IND-CCA.** -/
theorem Below.cca {x y γ δ : Rat} {D : KemA} {z : Size} {e : Nat} (h : Below x y D z e γ) (s : Spread γ) (f : Fails δ) :
    BelowCca Adaptive.reductionK x y D z e γ δ := by
  obtain ⟨a, b⟩ := Adaptive.opened δ γ (good_of s f) z.k z.r _ _ D h.2.1 h.2.2
  refine ⟨Rat.le_trans h.1 ?_, b⟩
  generalize advOpen mlkem z.k z.r D = v at a
  generalize deltaA γ (z.all e) (z.n + e) (z.k * z.r) = w
  generalize lsum (List.range z.k) _ + _ = t at a
  grind
end Threshold.Moulin
