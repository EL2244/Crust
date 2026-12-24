import ExactSeeds.Robust.Proof.ProgressSureJoin
/-! Progress: given pairs are outputs of the stock signer, and audits pass on refused nonces only. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open scoped ENNReal

variable {X : Setup}
theorem Stocked.accepts (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) {p} (h : Stocked X p) : Accepts X p.1 p.2 := stocked_accepts k₁ k₂ h
theorem Stocked.own {msg w1 ct n} (h : Stocked X (msg, assemble X.A X.t w1 ct (sampleInBall (X.H ct))
    (modq n + scale (sampleInBall (X.H ct)) (modq X.s.1)))) : stock X msg n = pure (some (assemble X.A X.t w1 ct (sampleInBall (X.H ct))
    (modq n + scale (sampleInBall (X.H ct)) (modq X.s.1)))) := stocked_own h
theorem sure_rare (acc : HopAccounts) (box : HopBox) (step : Proof.Steps) (X : Setup) (E : Rho → Mat) {α : Type} (B : Planner X α) (n : Counts)
    (hn : n.Bound (W := .plain X.H E) (traced X B)) (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) :
    mean ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s (traced X B))) (fun y => ind (¬ y.1.2.Sure y.2.2.1 y.2.2.2)) ≤
      .ofReal (X.G.bound n) := sure_le k₁ k₂ acc box step E B n hn
end ExactSeeds.Robust.Proof.Progress
