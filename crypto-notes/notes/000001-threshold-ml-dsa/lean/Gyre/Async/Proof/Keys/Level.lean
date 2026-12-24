import Gyre.Async.Proof.Keys.LevelCount
import Gyre.Async.Proof.Keys.LevelHide
import Gyre.Async.Proof.Keys.LevelRoute
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Base Classical
variable (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat)

theorem hide_chain (𝒮 : User) (test : Test) (n : ℕ) (h : ∀ u, (𝒮 u).Calls (· matches .commit ..) n) :
    PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex 𝒮 test B) ≤
      PrH H (do world (fun _ => none) Ex 𝒮 test (← Coin.unif Com)) +
        ∑ j ∈ Finset.range n, hides H (toHide Ex 𝒮 test j) :=
  Level.hide_chain H Ex 𝒮 test n h

theorem route_view (𝒮 : User) (D : Forgery → Bool) (i : ℕ) :
    PrH H (do world (fun _ => none) Ex 𝒮 (fun _ _ f => pure (D f)) (← Coin.unif Com)) =
      PrH H (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex 𝒮 i)) :=
  Level.route_view H Ex 𝒮 D i

theorem route_forged (𝒮 : User) (n : ℕ) (h : ∀ u, (𝒮 u).Calls (· matches .omega _) n) :
    PrH H (do world (fun _ => none) Ex 𝒮 forged (← Coin.unif Com)) ≤
      ∑ i ∈ Finset.range n, PrH H (keyed wins Ex (routed Ex 𝒮 i)) :=
  Level.route_forged H Ex 𝒮 n h

theorem routed_calls (𝒮 : User) (q n a i : ℕ) (hq : ∀ u, (𝒮 u).Calls (· matches .hash _) q)
    (hn : ∀ u, (𝒮 u).Calls (· matches .message ..) n) (ha : ∀ u, (𝒮 u).Calls (· matches .step ..) a) (rho A t ws) :
    (routed Ex 𝒮 i rho A t ws).Calls (· matches .hash _) (q + 2 * n + 2 * a) ∧
      (routed Ex 𝒮 i rho A t ws).Calls (· matches .message ..) n ∧ (routed Ex 𝒮 i rho A t ws).Calls (· matches .step _) a :=
  Level.routed_calls Ex 𝒮 q n a i hq hn ha rho A t ws
end Gyre.Async.Game
