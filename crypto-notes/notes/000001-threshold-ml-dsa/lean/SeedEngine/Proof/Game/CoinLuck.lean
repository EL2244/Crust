import SeedEngine.Proof.Game.ClashEarly
import SeedEngine.Proof.Game.ClashCoin
/-! Opened coins. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

theorem earlyCoin (ok : G.Ok) (hX : X.Ok M) {α : Type} (p : Plays G α) :
    mean (runInner X M true p) (fun r => ind (r.2.1.early ∧ ¬ r.2.1.foul)) ≤
      mean (runInner X M true p) fun r => r.2.2.coins * (1 / Fintype.card G.K.Λ) := earlyCoin' p

theorem coinLuck (ok : G.Ok) (hX : X.Ok M) {α : Type} (p : Plays G α) (B : ℕ) :
    mean (runInner X M true p) (fun r => ind (¬ r.2.1.foul ∧ ¬ r.2.1.early ∧ (CoinLucky r.2 false ∨ CoinLucky r.2 true) ∧
      #{rid | (r.2.1.F.records rid).isSome} ≤ B)) ≤ B * .ofReal G.perLink := coinLuck' ok hX p B

theorem linked_of_coin {α : Type} (p : Plays G α) : ∀ r ∈ (runInner X M true p).support, ¬ r.2.1.foul →
    r.2.1.early ∨ CoinLucky r.2 false ∨ CoinLucky r.2 true → ∃ x y, X.parse x = some y ∧ y.prog.Linked := linked_of_coin' p

end SeedEngine.Proof.Game
