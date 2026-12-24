import Rime.Mldsa87.Statement.Closed
import Rime.Mldsa87.Statement.Flags
import Rime.Mldsa87.Statement.IdentityClaims
/-! # Rime at ML-DSA-87: the bound with numbers and hedged identity keys

The claim of Rime.Mldsa87.Statement.Closed, where the number for the identity keys covers the hedged advantages of two
forgers for each honest key. Each party's side gains 2 n ((2 N + 4) δ + (1 + qRun / 2^22) ε), for n parties and N
moves. No claim bounds δ for ML-DSA-87. FlagsClosed is the same claim with accept bits first. There a forgery on an
attempt that each honest signer flagged is no released win, also if no response was sent. The header of
Rime.Mldsa87.Statement.Numbers gives the model and the limits. -/
open Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Model.Closed
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.Identity
open Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
open Rime.Identity (hedged)
variable {ρ : Row} {W : World ρ.n}
/-- The hedged forger of party i's identity key, from key generation. -/
def hedgedForger (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : MaskedForm.Inner ρ W) := forger (signer ρ W) i d (keyStage B)
/-- The hedged forger of party i's identity key, from the check of recovery data against the heads. -/
def hedgedForgerHeads (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : MaskedForm.Inner ρ W) :=
  forger (signer ρ W) i d ((Whole.toRec (signer ρ W)).run (keyStage B))
structure Covers (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : MaskedForm.Inner ρ W) (ε : ℝ)
    (a : Advantages) : Prop where
  identity : ∑ i, hedged W.identity (hedgedForger i d B) + ∑ i, hedged W.identity (hedgedForgerHeads i d B) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (kemDistinguisher weak C' ld r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ρ ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger 480 C' ld r B) ^ expo ρ + ε ≤ a.last r
/-- What the step to the hedged notion adds, for two forgers of each key. -/
def added (ρ : Row) (W : World ρ.n) (N : ℕ) (δ ε : ℝ) : ℝ := 2 * ρ.n * ((2 * N + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε)
def Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) weak q N w whole (A : Player (both (code w) whole) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld weak (inner h A) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld weak (direct A) ε a → chance x _ k False weak A ≤ Closed.side ρ W weak ε a + added ρ W N δ ε
def FlagsClosed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) weak q N w whole (A : Flags.Player (both (code w) whole) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W →
    Flags.Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld weak (inner h (Flags.lifted A)) ε (a h)) →
      Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld weak (direct (Flags.lifted A)) ε a → Flags.chance x _ k False weak A ≤ Closed.side ρ W weak ε a + added ρ W N δ ε
end Rime.Mldsa87.MaskedForm.Model.Identity
