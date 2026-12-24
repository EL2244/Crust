import Rime.Mldsa87.Statement.Reductions
/-! # Rime at ML-DSA-87: the bound with numbers, over bounds on the advantages

The adversary makes at most q calls of the two hashes and at most N moves. size joins these counts with the calls that
honest code and the steps of the proof make on the two hashes and with overhead, which follows the world's counts of
runs, sessions and offers, and eps is its share of 2^256. It does not bound the calls of the named reductions. The
right side takes numbers that cover the advantages of these reductions. The claim holds for static corruption and
classical adversaries, at the 48 rows with their own K or fewer attempts, within the caps Capped. The identity keys
stand in the game where the forger names rnd, and the distinguisher of ML-KEM-1024 in Covers draws up to 2^64 seeds at
its start. Rime.Mldsa87.Statement.Numbers puts the advantages themselves into the bound, and its header gives the
model, the scale and the limits. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Closed
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm
variable {ρ : Row} {W : World ρ.n}
/-- The order of the Rényi step to ideal rejection. -/
def order (ρ : Row) : ℕ := if ρ.dist = .uniform then 4096 else 128
/-- The exponent p that the three steps by Rényi divergence leave. -/
def expo (ρ : Row) : ℝ := (1 - 1 / order ρ) * ((1 - 1 / 16384) * (1 - 1 / 2 ^ 18))
/-- The calls that one move stands for. -/
def moves (ρ : Row) : ℕ := if ρ.n ≤ 5 then 2 ^ 35 else 2 ^ 42
/-- The calls that the counts of runs, sessions and offers stand for. Within the caps they are at most 2^86. -/
def overhead (W : World ρ.n) : ℕ := 2 ^ 22 * max W.qRun (max W.qS (W.qOff / 2 ^ 30))
/-- The count of calls behind ε. -/
def size (ρ : Row) (W : World ρ.n) (whole : Bool) (q N : ℕ) : ℕ :=
  Wide.weight whole (ρ.t + 1) * q + moves ρ * (N + 1) + overhead W
/-- The unit ε of the terms that count hash calls. -/
def eps (Q : ℕ) : ℝ := Q / 2 ^ 256
/-- The caps on the world's counts: 2^64 runs, 2^94 offers (so fewer than 2^93 offers in the win), and 2^68 commitments
and 2^64 sessions under a key. -/
def Capped (W : World ρ.n) : Prop := W.qRun ≤ 2 ^ 64 ∧ W.qOff ≤ 2 ^ 94 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
/-- The factor b on MLWE. -/
def mlweFactor (ρ : Row) : ℝ := if ρ.dist = .uniform then 3 / 2 else 36 / 10
/-- The factor c on the end problem. For the released win it holds M/(M - 1), the cost of an accept bit that was never
shown. -/
def endFactor (ρ : Row) (weak : Bool) : ℝ := if weak then mlweFactor ρ else if ρ.dist = .uniform then 52 / 10 else 20
/-- Numbers for one honest party: for the identity keys, and for each run for ML-KEM-1024, F, MLWE and the end. -/
structure Advantages where (identity : ℝ) (kem prf mlwe last : ℕ → ℝ)
/-- The numbers cover the advantages of the reductions. last covers the power of SelfTargetMSIS, or that of key-only
forgery under a uniform key with ε added. -/
structure Covers (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : Inner ρ W) (ε : ℝ) (a : Advantages) : Prop where
  identity : ∑ i, euf W.identity (identityForger i B) + ∑ i, euf W.identity (identityForgerHeads i B) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (kemDistinguisher weak C' ld r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ρ ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger 480 C' ld r B) ^ expo ρ + ε ≤ a.last r
/-- The bound for one honest party. -/
def side (ρ : Row) (W : World ρ.n) (weak : Bool) (ε : ℝ) (a : Advantages) : ℝ :=
  (75 + 2 * ρ.n + W.qRun / 2 ^ 15) * ε + a.identity + ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * ε + a.kem r +
    a.prf r + 1 / Core.passRate (setting ρ W) * (mlweFactor ρ * a.mlwe r ^ expo ρ + endFactor ρ weak * a.last r + ε))
/-- The adversary as an adversary of the proof's inner game, in its own world. -/
def direct {w : Encoding.Wire (setting ρ W)} {whole : Bool} (A : Player (both (code w) whole) (Output ρ W)) : Inner ρ W :=
  (Wide.toWide (code w) whole).run ((toBoth (code w) whole).run ((down ρ W _).run A))
/-- The first bound is the sum over the honest parties. The second counts the runs of the fixed honest party h. -/
def Claim : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ (x : Tests) (k : Counts) weak q N w whole (A : Player (both (code w) whole) (Output ρ W)), x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (size ρ W whole q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) C' ld weak (inner h A) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, side ρ W weak ε (a h)) ∧
    ∀ a, Covers C' ld weak (direct A) ε a → chance x _ k False weak A ≤ side ρ W weak ε a
/-- The range of p. The rate at which a piece is kept is 1 at the rows with stock pieces and if T < N. -/
def Figures : Prop := (∀ ρ : Row, (9921 / 10000 ≤ expo ρ ∧ expo ρ ≤ 1) ∧ (ρ.dist = .uniform → 9996 / 10000 ≤ expo ρ)) ∧
  ∀ (ρ : Row) (W : World ρ.n), ρ.dist = .uniform ∨ ρ.t < ρ.n → Core.passRate (setting ρ W) = 1
end Rime.Mldsa87.MaskedForm.Model.Closed
