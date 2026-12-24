import Rime.Estimates.Repair.Statement.Bytes
import Rime.Estimates.Repair.Statement.Reductions
import Rime.Proof.ClosedClaims
/-! # Keys from seeds and repair: the bound with numbers, for classical adversaries

The game has the specification's checks and both hashes on bytes. Let ε = ((T + 1) Q_h + 2^e (Q_m + 4) + 2^87) / 2^256
for Q_h hash calls of the adversary and Q_m moves, where e is 37 for N ≤ 5, and 40, 46 and 49 for N = 7, 9 and 10.
Within the caps below,

  Pr ≤ (59 + Q_run / 2^15 + 2.001 N_n + 1.001 N_g) ε + ID + REP + Σ_r Run_r, where

  Run_r = (1.001 κ Q_run + 16) ε + Σ CCA + Σ PRF + a MLWE^p + c End + MSIS.

The sum is over the Q_g runs of the honest party h. N_n counts new seeds and N_g the messages of helpers. ID is two
terms of forgery for each honest identity key, in the game whose forger names the signer's randomness. REP is one term
of IND-CCA and one term slip for each key of repair and each message under it. The number κ is 1 if T - 1 parties are
corrupt, and N (N + 1) / 2 + 1 otherwise. The exponent p (expo) is above 0.9996. The factor a is 1.2 at stock rows and
1.49 at rows with estimates. The factor c is a for the weak win, and 2.94 or 3.8 for the released and the strong win.
End is the smaller of ST^p and the p-th power of key-only forgery under a uniform key plus ε. MSIS counts for the
strong win alone. An attempt counts as released once all honest signers have flagged it, even if no response was sent.
Collisions of the hash are inside the multiples of ε.

The bound passes 1 once ε does, so Q_h and Q_m need no cap. It grows with Q_g Q_run, since guesses of run secrets and
IND-CCA (N² Q_run terms) stand inside the sum over runs. At Q_m = 2^93 the calls of honest code and of the reductions
add 2^130 to the count for N ≤ 5, and 2^142 at 7 of 10, beside (T + 1) Q_h. The rows of Statement.SolverRows give a
lattice solver 2^(e + 9) calls a move, 2^46 to 2^58, far above the counts by kinds of moves, which stand on typed
oracles alone (Proof.Costs). Witness.Idle.Spec gives values of the hash terms. This form is for static corruption,
classical adversaries and a fixed party h, and the game refuses calls past its caps. -/
open Rime.Estimates.Repair.Reductions
noncomputable section
namespace Rime.Estimates.Repair.Closed
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Reductions
open Rime.Estimates.Bound (Fit)
open Rime.Model.Closed (expo eps)
variable [M : Caps] {ρ : Row} {W : World ρ.n}
/-- The exponent e. The proof charges each move with 2^e hash calls of honest code and of the reductions. -/
def honestCalls (ρ : Row) : ℕ := if ρ.n ≤ 5 then 37 else if ρ.n ≤ 7 then 40 else if ρ.n ≤ 9 then 46 else 49
/-- The count of hash calls that the terms read. The function eps divides it by 2^256. -/
def size (ρ : Row) (q N : ℕ) : ℕ := (ρ.t + 1) * q + 2 ^ honestCalls ρ * (N + 4) + 2 ^ 87
/-- The caps: 2^64 runs, 2^94 offers, 2^68 commitments and 2^64 sessions under a key, and 2^64 new seeds, messages of
helpers and restores. The numbers of keys of repair and of messages under one key need no cap. -/
def Capped (W : World ρ.n) : Prop :=
  (W.qRun ≤ 2 ^ 64 ∧ W.qOff ≤ 2 ^ 94 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64) ∧ M.devices ≤ 2 ^ 64 ∧ M.messages ≤ 2 ^ 64 ∧ M.restores ≤ 2 ^ 64
/-- The factor a on MLWE. It joins three steps by Rényi divergence, at the orders 2^12, 2^14 and 2^18, and the map from
the grid. -/
def mlweFactor (ρ : Row) : ℝ := if ρ.dist = .uniform then 120 / 100 else 149 / 100
/-- The factor c on the end. A signer accepts an attempt with probability near 1/M. For the released and the strong win c
holds M/(M - 1), the cost of an accept bit that was never shown. -/
def endFactor (ρ : Row) (c : Win) : ℝ := if c = .weak then mlweFactor ρ else if ρ.dist = .uniform then 294 / 100 else 380 / 100
/-- The number κ. It bounds the seeds that the proof hides in a run, so that each pair of honest parties shares a hidden
one. -/
def hiddenSeeds (ρ : Row) (W : World ρ.n) : ℕ := if #W.C + 1 = ρ.t then 1 else ρ.n * (ρ.n + 1) / 2 + 1
/-- Numbers for the advantages: identity keys, repair, and for each run ML-KEM-1024, F, MLWE, the end and MSIS. -/
structure Advantages where (identity repair : ℝ) (kem prf mlwe last msis : ℕ → ℝ)
/-- The numbers lie above the advantages of the named reductions. The simulator makes at most 512 tries for one attempt.
The number last covers the power of SelfTargetMSIS, or that of key-only forgery with ε added. -/
structure Covers (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (c : Win) (B : Reductions.Inner ρ W) (ε : ℝ) (a : Advantages) : Prop where
  identity : ∑ i, euf W.identity (Reductions.identityForger i B) + ∑ i, euf W.identity (Reductions.identityForgerHeads i B) ≤ a.identity
  repair : ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey, (cca W.kem (repairDistinguisher c i j B) + slip W.kem (repairLister c i j B)) ≤ a.repair
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (Reductions.kemDistinguisher c U dl r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (Reductions.prfDistinguisher c U dl r i B) ≤ a.prf r
  mlwe : ∀ r, Piece.problem ρ.dist ρ.family (Reductions.mlweDistinguisher 512 c U dl r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (Reductions.selfTargetSolver 512 U dl r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (Reductions.keyOnlyForger 512 U dl r B) ^ expo + ε ≤ a.last r
  msis : ∀ r, Strong.msis (msisSolver U dl r B) ≤ a.msis r
/-- The right side of the bound. -/
def side (ρ : Row) (W : World ρ.n) (c : Win) (ε : ℝ) (a : Advantages) : ℝ :=
  (59 + W.qRun / 2 ^ 15 + 2001 / 1000 * M.devices + 1001 / 1000 * M.messages) * ε + a.identity + a.repair +
    ∑ r ∈ range W.qG, ((1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * ε + a.kem r + a.prf r +
      mlweFactor ρ * a.mlwe r ^ expo + endFactor ρ c * a.last r + if c = .strong then a.msis r else 0)
/-- **Unforgeability with numbers.** It holds at all 13 rows, for the weak, the released and the strong win, and for each
ε at or above the share of size. Fit says that h is honest, that U holds the corrupt parties, that dl deals the piece
that U misses, and that a returned identity signature verifies. -/
def Claim : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Capped W →
  ∀ c q N w (A : Outer w) ε a, Whole.Wired w "rime/flags-65/" → (∀ i, Law.Calls (Wide.Ask.isOra Whole.Ask.isOra) (A i) q) →
    Sends (Wide.Ask.isOra Whole.Ask.isOra) A N → eps (size ρ q N) ≤ ε → Covers U dl c (direct A) ε a →
    (Plain.both (Whole.codeFlags w) c).chance A ≤ side ρ W c ε a
/-- The range of p, and the problem behind the MLWE term at each kind of row. -/
def Figures : Prop := (9996 / 10000 ≤ expo ∧ expo ≤ 1) ∧
  (∀ l D, Piece.problem .uniform l D = mlweAt stockKey fun x => D (x.1, 0, x.2)) ∧
  ∀ v₁ v₂ l D, Piece.problem (.gauss v₁ v₂) l D = Grid.gm (Grid.widths v₁ v₂ l) D
end Rime.Estimates.Repair.Closed
