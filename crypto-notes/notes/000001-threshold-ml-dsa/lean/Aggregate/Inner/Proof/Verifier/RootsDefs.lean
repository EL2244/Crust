import Aggregate.Inner.Statement.Link

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Inner.Trees

section
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

noncomputable def rootTab (P : Parts K E) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) : ℕ → ℕ → E :=
  fun i p => planeRoot P.β P.n P.lr0 (P.g₁.logMsg - 1) G Gk a b ⟨p / 32 % 2, Nat.mod_lt _ two_pos⟩
    (i / 64 + 16 * (p % 32)) (i % 64)

def TailTrue (P : Parts K E) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) (t : Tail E) : Prop :=
  t.link0.Holds P.β P.n P.lr0 10 a ∧ t.onC2.Holds P.β P.g₁ b ∧
    extHalves (P.n + 2) t.gPt t.half G = t.gVal ∧ extHalves P.n t.gkPt t.half Gk = t.gkVal

end

def RootsStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (κ : ℚ), Sizes P.n P.g₁ → 4 / (Fintype.card E : ℚ) ≤ κ →
    ∀ (G Gk : Fin 2 → ℕ → E) (a b : Tab K), On P.g₁ (P.ids₂ ∪ P.ids₃) b →
    ∀ (u pp : ℕ → E) (y v : E), v ≠ ext2 10 6 (rootTab P G Gk a b) (cat 6 u (cat 9 pp fun _ => y)) →
    Doomed (ENNReal.ofReal κ) (TailTrue P G Gk a b) (roots P.n P.g₁ u pp y v)

def RootsLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (δ : ℚ), Sizes P.n P.g₁ → 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) →
    ∀ (G Gk : Fin 2 → ℕ → E) (a b : Tab K), On P.g₁ (P.ids₂ ∪ P.ids₃) b →
    ∀ (u pp : ℕ → E) (y v : E), v = ext2 10 6 (rootTab P G Gk a b) (cat 6 u (cat 9 pp fun _ => y)) →
    ¬ Doomed (ENNReal.ofReal δ) (TailTrue P G Gk a b) (roots P.n P.g₁ u pp y v)

end Aggregate.Iop.Inner.XLink
