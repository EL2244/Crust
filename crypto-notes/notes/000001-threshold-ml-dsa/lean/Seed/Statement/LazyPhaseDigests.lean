import Seed.Statement.LazyPhaseKem
import Seed.Statement.PhaseDigests
/-! # The phase's translation from digests to objects is local

The translation of Seed.Statement.PhaseDigests equals, as a program, a host that keeps the digests of the inputs hashed
so far (keeper in Seed.Proof.LazyPhaseDigests), and this host is local. A round reads 40 (|F| + 1)^2 cells at most, and
any other call two. It makes one round for one and one call at most for one, so the reduction to IND-CCA security over
it asks for N decapsulations a round. Both together read 152 (|F| + 1)^2 n + 4 q + 4 cells in n rounds and q calls
(Seed.Witness.LazyPhase), near 2^70.7 at 2^40 rounds. The bound counts all points of F and is not tight.

Computation is not counted. Its main part is the search through the kept digests, which an index does in about 2^72
lookups at 2^40 rounds, and a scan in about q^2 steps. Among colliding inputs the search picks by choice, where a
machine picks some other, which matters only at the event Collide. The places and labels of the Code are fixed advice,
and a Code exists from 33 columns on at 48 bytes. The simulated world has no lazy form here. Adversaries are
classical. -/
noncomputable section
namespace Seed.Phase.Real
open Classical Common Cells
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type) [Fintype Hs] [Nonempty Hs]
/-- One cell for each input of the digest and of the translation's own oracles. -/
def hashCells : Cells (Hashes w.toCore Hs) := (table (In w.toCore Hs) (one Hs)).prod <|
  (table Hs (table Bool (table F (table F (table K (one (Point F w.τ))))))).prod
    (table Hs (table Bool (table F (table (F → Option Hs) (one G)))))
variable {w Hs}
/-- The translation is local, and it keeps the counts of rounds and calls. -/
def DigestsLazy (kem : Kem Sd Cn EK DK Ct K) (c : Code w.toCore Hs) : Prop := ∀ α : Type,
  Local (hashCells w Hs) (whole (Hashes w.toCore Hs))
    (cost (· matches .act (.round ..)) (40 * (Fintype.card F + 1) ^ 2) 2) 2
    (fun 𝒜 : DAdversary w.toCore Hs Sd Cn α => toObjects c 𝒜) ∧
  ∀ (𝒜 : DAdversary w.toCore Hs Sd Cn α) n q, 𝒜.Calls (· matches .act (.round ..)) n → 𝒜.Calls (fun _ => true) q →
    (toObjects c 𝒜).Calls (· matches .act (.round ..)) n ∧ (toObjects c 𝒜).Calls (fun _ => true) q ∧
    ∀ l ek y, (toCca (w := w) kem l (toObjects c 𝒜) ek y).Calls (fun _ => true) (w.base.committee.card * n)
end Seed.Phase.Real
