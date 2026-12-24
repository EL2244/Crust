import Rime.BoundSessions.Statement.Reductions
import Rime.Proof.ClosedClaims
/-! # Bound sessions: the classical bound with numbers

The bound of Rime.Proof.ClosedClaims, with the same right side, for the game with bound sessions and its reductions.
The values and limits in Rime/Statement.lean hold for it: at 5 of 5 with Q_h = 2^128, Q_m = 2^93 and all advantages 0
it is near 2^-116 at Q_g = 1 and Q_run = 5, it passes 1 near Q_g = Q_run = 2^62, within the caps, and at the four
Gaussian rows with T = N the factor 1/p_pass has no bound. Here the identity keys enter by the game with named rnd,
the distinguisher of ML-KEM draws its seeds first, and the end is forgery under a uniform key. -/
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Output Wired claim counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Closed
export Rime.Model.Closed (Advantages Capped eps expo endFactor side size)
end Rime.BoundSessions.Model.Closed
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Closed
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions
open Rime.Bound (Fit)
variable {ρ : Row} {W : World ρ.n}
export Rime.Model.Closed (expo size eps Capped endFactor Advantages side)
/-- The numbers cover the advantages of the reductions. last covers the power of SelfTargetMSIS, or that of key-only
forgery under a uniform key with ε added. -/
structure Covers (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : Inner ρ W) (ε : ℝ) (a : Advantages) : Prop where
  identity : ∑ i, euf W.identity (identityForger i B) + ∑ i, euf W.identity (identityForgerHeads i B) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (kemDistinguisher weak C' ld r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger 480 C' ld r B) ^ expo + ε ≤ a.last r
/-- The adversary as an adversary of the inner game, in its own world. -/
def direct {w : Encoding.Wire (setting ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) : Inner ρ W :=
  (Wide.toWide (code w)).run ((toBoth (code w)).run ((down ρ W _).run A))
/-- The first part bounds the runs of some honest party, and the second those of the party h. -/
def Claim : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ (x : Tests) (k : Counts) weak q N w (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)), x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) C' ld weak (inner h A) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, side ρ W weak ε (a h)) ∧
    ∀ a, Covers C' ld weak (direct A) ε a → chance x _ k False weak A ≤ side ρ W weak ε a
end Rime.BoundSessions.Model.Closed
