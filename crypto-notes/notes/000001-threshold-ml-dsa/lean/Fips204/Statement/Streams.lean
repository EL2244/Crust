import Common.Hops.Statement.ExpandA
import Fips204.Statement.Model
/-! # The model of ExpandA on streams agrees with the standard's algorithm

The games of `Common.Hops.Statement.ExpandA` compute `A` from streams of 1,344 bytes. Here these streams are the outputs of the
function `G` at the standard's inputs. This is a check on values, and no game on bytes with a random `G` is stated. Code
with no bound on the loop, which Appendix C recommends, reads on where a stream runs out and may return another matrix.
Nothing is claimed there, and for an honest seed the case has a chance under `30 / 2^1400` (`ExpandA.Facts`). -/
namespace Fips204.Streams
open Common ExpandA
/-- The input `ρ ‖ column ‖ row` of Algorithm 32. -/
def input (p : Spot) : Bytes := List.ofFn p.1 ++ integerToBytes p.2.2 1 ++ integerToBytes p.2.1 1
/-- The first 1,344 bytes of `G` at that input. -/
def stream (X : Xof) (p : Spot) : ExpandA.Stream := fun i => X.G (input p) i
/-- Different points have different inputs. If no stream of `ρ` runs out, then Algorithm 32 at ML-DSA-65, with a bound of 448
turns or more, returns the transform of the model's matrix. If one runs out, it gives an error at 448 turns. -/
def Agrees : Prop := Function.Injective input ∧ ∀ (X : Xof) (rho : Rho) (b : Bound),
  ((∀ r s, 256 ≤ (taken (stream X (rho, r, s))).length) → 448 ≤ b.ntt → ∃ M ∈ Fips204.expandA ml65 X b (List.ofFn rho),
    (ExpandA.expandA (fun p => pure (stream X p)) rho : Closed Mat) = pure fun r s k => (Fips204.intt M[r][s])[k]) ∧
  ((∃ r s, (taken (stream X (rho, r, s))).length < 256) → b.ntt = 448 → Fips204.expandA ml65 X b (List.ofFn rho) = none)
/-- With a bound of at most 448 turns, such as Appendix C's least one, Algorithm 32 either gives an error or returns the
model's matrix, as the games read it, and then no stream has run out. -/
def Bounded : Prop := ∀ (X : Xof) (rho : Rho) (b : Bound), b.ntt ≤ 448 → ∀ M ∈ Fips204.expandA ml65 X b (List.ofFn rho),
  (∀ r s, 256 ≤ (taken (stream X (rho, r, s))).length) ∧
  (ExpandA.expandA shake rho : Prog (Spot ⊕ Empty) (With Nothing) Mat).via
    (fun | .inl p => (pure (stream X p) : Closed _) | .inr e => e.elim) = pure (toMat M)
end Fips204.Streams
