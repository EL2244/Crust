import Rime.Estimates.Repair.Model.Hedged
import Rime.Estimates.Repair.Statement.IdentityTerms
import Rime.Estimates.Repair.Statement.Numbers
import Rime.Proof.IdentityClaims
/-! # Keys from seeds and repair: the bound with numbers, with hedged identity keys

For a classical Hedged adversary with Q_m moves, the bound with numbers holds with ID read as two hedged advantages
for each honest identity key, plus 2 N ((2 Q_m + 8) δ + (1 + Q_run / 2^22) ε). -/
open Rime.Estimates.Repair.Reductions
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Reductions
open Rime.Estimates.Repair.Closed (size Capped Advantages side)
open Rime.Identity (hedged)
open Rime.Model.Identity (Rarely)
open Rime.Model.Closed (expo eps)
variable [M : Caps] {ρ : Row} {W : World ρ.n}
/-- The hedged forger of party i's identity key, from key generation and repair. -/
def hedgedForger (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Reductions.Inner ρ W) := forger (signer ρ W) i d (Reductions.keyStage B)
/-- The hedged forger of party i's identity key, from the check of recovery data against the heads. -/
def hedgedForgerHeads (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Reductions.Inner ρ W) := forgerHeads (signer ρ W) i d (Reductions.keyStage B)
/-- The numbers lie above the advantages of the named reductions, with the hedged advantages for the identity keys. -/
structure Covers (d : W.identity.Sig) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (c : Win) (B : Reductions.Inner ρ W) (ε : ℝ) (a : Advantages) : Prop where
  identity : ∑ i, hedged W.identity (hedgedForger i d B) + ∑ i, hedged W.identity (hedgedForgerHeads i d B) ≤ a.identity
  repair : ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey, (cca W.kem (repairDistinguisher c i j B) + slip W.kem (repairLister c i j B)) ≤ a.repair
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (Reductions.kemDistinguisher c U dl r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (Reductions.prfDistinguisher c U dl r i B) ≤ a.prf r
  mlwe : ∀ r, Piece.problem ρ.dist ρ.family (Reductions.mlweDistinguisher 512 c U dl r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (Reductions.selfTargetSolver 512 U dl r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (Reductions.keyOnlyForger 512 U dl r B) ^ expo + ε ≤ a.last r
  msis : ∀ r, Strong.msis (msisSolver U dl r B) ≤ a.msis r
omit M in
/-- What the step to the hedged notion adds, for two forgers of each key. -/
def added (ρ : Row) (W : World ρ.n) (N : ℕ) (δ ε : ℝ) : ℝ := 2 * ρ.n * ((2 * N + 8) * δ + (1 + W.qRun / 2 ^ 22) * ε)
/-- **Unforgeability with numbers, from EUF-CMA of the hedged signer.** It holds at all 13 rows, for the three wins, on
both hashes, and for each ε at or above the share of size. -/
def Closed : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Capped W →
  ∀ δ d c q N w (A : Outer w) ε a, Rarely W.identity δ → Whole.Wired w "rime/flags-65/" →
    (∀ i, Law.Calls (Wide.Ask.isOra Whole.Ask.isOra) (A i) q) → Sends (Wide.Ask.isOra Whole.Ask.isOra) A N → HedgedBoth A →
    eps (Closed.size ρ q N) ≤ ε → Covers d U dl c (direct A) ε a →
    (Plain.both (Whole.codeFlags w) c).chance A ≤ side ρ W c ε a + added ρ W N δ ε
end Rime.Estimates.Repair.Identity
