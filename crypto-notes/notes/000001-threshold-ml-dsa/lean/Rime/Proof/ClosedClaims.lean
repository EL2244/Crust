import Rime.Statement.Reductions
/-! # Rime: the bound with numbers, over the proof's own problems

Numbers of Rime.Statement follows from this claim by the bridges to Common.Hardness. It holds for static corruption,
classical adversaries and the face on both functions with cut streams. Guesses of run secrets and IND-CCA stand inside
the sum over runs, where proofs/rime.md pays them once. At Q_h = 2^128, 2^93 moves and Q_run = Q_g = 2^24 the rest
for one party is under 2^-77 against 2^-101, and IND-CCA counts Q_g N² Q_run times against Q_run (N - 1). The reading
with some honest party sums over the honest parties. -/
noncomputable section
namespace Rime.Model.Closed
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime
variable {ρ : Row} {W : World ρ.n}
def expo : ℝ := (1 - 1 / 4096) * ((1 - 1 / 16384) * (1 - 1 / 2 ^ 18))
def size (ρ : Row) (q N : ℕ) : ℕ := (ρ.t + 1) * q + 2 ^ 35 * (N + 1) + 2 ^ 86
def eps (Q : ℕ) : ℝ := Q / 2 ^ 256
def Capped (W : World ρ.n) : Prop := W.qRun ≤ 2 ^ 64 ∧ W.qOff ≤ 2 ^ 94 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
def endFactor (ρ : Row) (weak : Bool) : ℝ := if weak then 151 / 100 else if ρ.dist = .uniform then 41 / 10 else 53 / 10
structure Advantages where (identity : ℝ) (kem prf mlwe last : ℕ → ℝ)
structure Covers (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : Inner ρ W) (ε : ℝ) (a : Advantages) : Prop where
  identity : ∑ i, euf W.identity (identityForger i B) + ∑ i, euf W.identity (identityForgerHeads i B) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (kemDistinguisher weak C' ld r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger 480 C' ld r B) ^ expo + ε ≤ a.last r
def side (ρ : Row) (W : World ρ.n) (weak : Bool) (ε : ℝ) (a : Advantages) : ℝ :=
  (85 + W.qRun / 2 ^ 15) * ε + a.identity + ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + 10) * ε + a.kem r + a.prf r +
    1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r + ε))
def direct {w : Encoding.Wire (setting ρ W)} (A : Player (both (code w)) (Output ρ W)) : Inner ρ W :=
  (Wide.toWide (code w)).run ((toBoth (code w)).run ((down ρ W _).run A))
def Claim : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ (x : Tests) (k : Counts) weak q N w (A : Player (both (code w)) (Output ρ W)), x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) C' ld weak (inner h A) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, side ρ W weak ε (a h)) ∧
    ∀ a, Covers C' ld weak (direct A) ε a → chance x _ k False weak A ≤ side ρ W weak ε a
def Figures : Prop := (9996 / 10000 ≤ expo ∧ expo ≤ 1) ∧
  ∀ (ρ : Row) (W : World ρ.n), ρ.dist = .uniform ∨ ρ.t < ρ.n → Core.passRate (setting ρ W) = 1
end Rime.Model.Closed
