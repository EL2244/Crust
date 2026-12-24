import Graupel.Adaptive.Keygen.Statement.ManyRuns
import Graupel.Adaptive.Keygen.Statement.Whole
/-! # Many key generations with keys from a KEM: the cap on sessions plays no part

The adversary that SessionsKeyed names reads tags of honest pairs only under keys of the coordinator, and it gives such keys only
for fallen peers. So the claim of ManyRuns holds for it. For each cap Q from n on, the bound of Whole holds with the terms after the
engine at Q = n, plus two guesses of a tag for each last echo. At Q = N n no session is dropped (by reading). So there are T n such
terms, as in Theorem B of proofs/adaptive-graupel.md, and the sizes are those of Whole at Q = n plus 2 ^ (-191) at 2 ^ 64 messages, 0.8 to 7.0 bits under those at
Q = N n (computed; no claim ties these figures to this bound).

*Limits.* The solvers against the KEM and the hash play the game with the cap Q. On the specified digest two calls put the term for
collisions at 1. The cap n on starts stays, and the figures end at n = 2 ^ 20. All other differences and limits of Whole hold here
too, but for its lines on the cap Q. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Uncapped
open Common Graupel.Falls
open Entire (kemTerms unmade)
/-- **The joined bound with a guess among n**, for a bound b after the ideal key generation. -/
def Holds (b : Net.Bound) : Prop := Entire.Always fun T N J loads E F c n Q _ _ _ κ A qH q qF qK M m' => ∀ ε, n ≤ Q → 2 ≤ T → T ≤ N →
  0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := unmade T J F n κ A
  Entire.forge T J loads F c n Q κ A ≤ kemTerms T J loads F n Q κ A qK + SessionsKeyed.keyTerms T J (2 * n) loads F c n Q X qF + 2 * M / 2 ^ 256 +
    SessionsKeyed.total T (RoundsKeyed.joint J (2 * n)) loads F c n n b ε (SessionsKeyed.unkeyed T J _ F X) qH q M m'
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
end Graupel.Adaptive.Keygen.Uncapped
