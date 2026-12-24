import Model.Lighter.Part
import Model.Lighter.PaT
/-! The density of a part is the limit of its Hermite series, and the coefficients fall geometrically. -/
namespace Lighter.Part
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {p : Part} {L : Rat}
theorem trunc (h : p.Ok L) {ε : ℝ} (hε : 0 < ε) : ∃ M0, ∀ M, M0 ≤ M →
    NormEv (p.gr L) p.n 1 (fun N y => p.LL L N y - LM p.n p.U (p.ct L M) M y) ε := Pa.trunc h hε
/-- From Bessel's inequality at the variance t. X bounds the squares of entries of variance 1. -/
theorem tail_le (h : p.Ok L) {t X C : ℝ} (h1 : p.r2 ≤ t) (h2 : t < 1) (hX : ∀ e : Int, e.natAbs ≤ p.zb → p.xi L e * p.xi L e ≤ p.r2 * X)
    (hC : 0 ≤ C) (hb : exp (2 * (X * t / (1 + t))) ≤ C * C * (1 - t * t)) (D T : Nat) :
    sumTo T (fun i => e2 (p.cf L) (D + i)) * t ^ D ≤ C * p.r2 ^ D := Pa.tail_le h h1 h2 hX hC hb D T
end Lighter.Part
