import Gyre.Party.Many.Statement.Rules
/-! # Seeds under a cap for each process

A member counts its calls in 64 bits, and the hedge of its signatures hashes this count. The step to drawn secrets needs only that no count wraps. So the cap
of `2 ^ 64` lies on the deliveries to each process, and the count `a` of all moves beside the hash is free. The games and the terms are those of `Drawn` and `Rules`. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup)

/-- The move is a delivery to process `n`. -/
def Move.feeds {p : Setup} (n : ℕ) : Move p → Bool | .deliver m _ => decide (m = n) | _ => false
/-- Each process gets fewer than `2 ^ 64` deliveries. -/
def Spread {p : Setup} (𝒜 : Adversary p) : Prop := ∀ k n, (𝒜 k).Calls (Move.feeds n) (2 ^ 64 - 1)
namespace Drawn
/-- `Seeds` under this cap. -/
def SeedsEach : Prop := ∀ (p : Setup) κ K H E Ends dec wide NG N (𝒜 : Adversary p) (Q a : ℕ), p.T ≤ #p.C → Spread 𝒜 →
  (∀ k, (𝒜 k).Calls (· matches .hash _) Q ∧ (𝒜 k).Calls (fun x => !(x matches .hash _)) a) →
  Many.game p κ K (fun g => machine (Party.oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤ game p κ K H E Ends dec wide NG N 𝒜 + guessed p K Q a
/-- `SeedsBy` under this cap. -/
def SeedsByEach : Prop := ∀ (p : Setup) κ K H E Ends dec wide NG N (𝒜 : Adversary p) (a : ℕ) (x e : Fin 3 → ℝ), p.T ≤ #p.C →
  (∀ k n, Law.Calls (Move.feeds n) (𝒜 k) (2 ^ 64 - 1)) → (∀ i, 0 ≤ x i ∧ 0 ≤ e i) → Hides K 𝒜 a x e →
  Near (Many.game p κ K (fun g => machine (Party.oracles κ g) H E Ends dec) wide H E NG N 𝒜) (game p κ K H E Ends dec wide NG N 𝒜)
    (x 0 + x 1 + x 2) (e 0 + e 1 + e 2 + guessed p K 0 a)
end Drawn
end Gyre.Party.Many
