import Aggregate.Unregistered.Statement.Inner.Link
/-! # Steps 6 to 8 of the link for unregistered keys

This module states what steps 6 to 8 of the link with four sides achieve, as in section 5 of specs/unregistered-keys.md. It arranges the plane roots as the
table on which step 6 starts. It then states soundness of these
steps for false incoming claims, and a control for true incoming claims. The incoming claims are the claim on the
plane roots and the claim `om` on the table omega. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Inner.XLink (cat)

/-- The plane roots for the bases `G`, `Gk`, `Ga` and the committed tables `a`, `b`, arranged as the table on which step 6
of the link starts. Row `i` = l + 64 (pi mod 16) and position `p` = seg + 16 side + 64 half, with seg = pi div 16,
hold the plane root of that half and side at l + 64 pi. The entry is `planeRoot` at half (p div 64) mod 2, plane
number i div 64 + 16 (p mod 64) and l = i mod 64. -/
noncomputable def rootTab {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] (P : Parts K E)
    (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K) : ℕ → ℕ → E :=
  fun i p => planeRoot P.β P.n P.lr0 (P.g₁.logMsg - 1) G Gk Ga a b ⟨p / 64 % 2, Nat.mod_lt _ two_pos⟩
    (i / 64 + 16 * (p % 64)) (i % 64)

/-- Soundness of steps 6 to 8 of the link. Let `E` be a finite field of characteristic 2, let `Sizes P.n P.g₁` hold, and
let `κ` be at least 4 / |E|. The incoming claims are that `v` is the extension of `rootTab` at the point made of 6
coordinates of `u`, 10 coordinates of `pp` and then `y`, and that `om` holds on `P.data`. If at least one of the two
claims is false, the steps `roots` are `Doomed` at error `κ` for the target `P.LinkOutTrue G Gk Ga a b`. This holds
for all bases `G`, `Gk`, `Ga` and all tables `a`, `b`. -/
def RootsStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (κ : ℚ), Sizes P.n P.g₁ → 4 / (Fintype.card E : ℚ) ≤ κ →
    ∀ (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K) (u pp : ℕ → E) (y v : E) (om : Leaving E),
    ¬ (v = ext2 10 7 (rootTab P G Gk Ga a b) (cat 6 u (cat 10 pp fun _ => y)) ∧ om.Holds P.data) →
    Doomed (ENNReal.ofReal κ) (P.LinkOutTrue G Gk Ga a b) (roots P.n P.g₁ u pp y v om)

/-- The control for `RootsStmt`: true claims are not doomed. Let `E` be a finite field of characteristic 2, let `Sizes P.n
P.g₁` hold, and let 0 ≤ `δ` < 1 - 1 / |E|. Suppose that `v` is the extension of `rootTab` at the point made of 6
coordinates of `u`, 10 coordinates of `pp` and then `y`, and that `om` holds on `P.data`. Then the steps `roots` are
not `Doomed` at error `δ` for the target `P.LinkOutTrue G Gk Ga a b`. -/
def RootsLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (δ : ℚ), Sizes P.n P.g₁ → 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) →
    ∀ (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K) (u pp : ℕ → E) (y v : E) (om : Leaving E),
    v = ext2 10 7 (rootTab P G Gk Ga a b) (cat 6 u (cat 10 pp fun _ => y)) → om.Holds P.data →
    ¬ Doomed (ENNReal.ofReal δ) (P.LinkOutTrue G Gk Ga a b) (roots P.n P.g₁ u pp y v om)

end Aggregate.Iop.Inner.Any.XLink
