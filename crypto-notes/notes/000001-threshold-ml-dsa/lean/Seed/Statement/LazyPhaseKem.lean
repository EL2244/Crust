import Seed.Statement.Lazy
import Seed.Statement.PhaseKem
/-! # The phase's reduction to IND-CCA security is local

The reduction of Seed.Statement.PhaseKem keeps the game's state. A round reads 112 (|F| + 1)^2 cells at most, and any
other call two, fewer than 2^31 a round at |F| = 3,329. The bound counts all points of F and is not tight. Computation
is not counted, and adversaries are classical. -/
noncomputable section
namespace Seed.Phase.Real
open Classical Common Cells
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f)
variable (Sd Cn) in
/-- One cell for each batch seed and each input of an oracle. -/
def kemCells : Cells (Secrets F Bs Sd Cn EK f × Oracles w.toCore) :=
  ((table (Name F f) (table F (one Bs))).prod <|
    (table (KeyAt F Bs f) (one Sd)).prod (table (CoinAt F Bs EK f) (one Cn))).prod <|
  ((table w.τ.Run (table F (table Bs (one (I → F))))).prod
    (table w.τ.Run (table F (table Bs (one (Fin k → F)))))).prod <|
  (table w.τ.Run (table Bool (table F (table F (table K (one (Point F w.τ))))))).prod
    (table w.τ.Run (table Bool (table F (table (F → w.τ.PartD) (one G)))))
/-- The reduction is local, and asks for N decapsulations a round at most. -/
def PhaseLazy (kem : Kem Sd Cn EK DK Ct K) : Prop := ∀ (α : Type) (c : Link F f) ek y,
  Local (kemCells Sd Cn w) (whole (Secrets F Bs Sd Cn EK f × Oracles w.toCore))
    (cost (· matches .act (.round ..)) (112 * (Fintype.card F + 1) ^ 2) 2) 0
    (fun 𝒜 : KAdversary w.toCore Sd Cn α => toCca kem c 𝒜 ek y) ∧
  ∀ (𝒜 : KAdversary w.toCore Sd Cn α) n, 𝒜.Calls (· matches .act (.round ..)) n →
    (toCca kem c 𝒜 ek y).Calls (fun _ => true) (w.base.committee.card * n)
end Seed.Phase.Real
