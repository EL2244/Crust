import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortTop
import Glaze.Game.Quantum.Proof.Wire.ShortEnd
/-! # The solvers at the end, with short answers for commitments: the claims -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (eight_le)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Networked Short byBorn hardnessBy holding' lowered plain player realizer solver)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Pool.Clerked
export Glaze.Game.Quantum.Pool.Clerked (realizer)
end Glaze.Game.At228.Quantum.Pool.Clerked
namespace Glaze.Game.At228.Quantum.Sessions.Paid
end Glaze.Game.At228.Quantum.Sessions.Paid
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (AllCounts AllPlayed allTotal points)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Quantum.Tossing.Raising
export Glaze.Game.Quantum.Tossing.Raising (Short)
end Glaze.Game.At228.Quantum.Tossing.Raising
namespace Glaze.Game.At228.Quantum.Tossing.Short
export Glaze.Game.Quantum.Tossing.Short (hardness_same named_of solver_same solvers_routed twice_points)
end Glaze.Game.At228.Quantum.Tossing.Short
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest _root_.Quantum OnEngine Raising
open MoulinUnaided.EngineWire (Suite)
open Sess (Costs row_sizes)
open Sessions.Paid Pool.Clerked
open JointTest.Quantum (lastPair lastCheck lastTarget firstKnown firstMoved)
open Short

theorem shortSame : ShortSame := by
  intro Γ D oneKey k C R n Qr Φ r Z V ν 𝒜
  refine ⟨plays_same r 𝒜 ν, fun U j M => ?_⟩
  intro B B'
  obtain ⟨-, -, forms⟩ := JointTest.Quantum.solvers (Γ.test U n.Z) n.counts
  have e (o a) : Prog.Same (B o a) (B' o a) := Prog.Same.trans ((forms _).1 o a)
    (Prog.Same.trans (solver_same n Qr C U j M (plays_same r 𝒜 ν) _ _ _) (Prog.Same.symm ((forms _).1 o a)))
  exact ⟨e, hardness_same e⟩
attribute [local irreducible] stacked strippedShort in
theorem shortSolvers_at {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey k C R n Qr} {Φ : Suite (setup Γ C R)} (r U j) {Z : Type} {V : Z → Type} (ν)
    (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) {q d h l} (u : AllCounts 𝒜 q d h l) (row : Γ.ρ ∈ rows) {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public))
    (last : Bytes × Sig → Public → P β) (e : ℕ) (he : ∀ r k, Law.Calls (fun _ => true) (last r k) e) :
    let ℬ := stacked n Qr C (strippedShort r 𝒜 ν); let μ := stackedLaw (strippedShortLaw (Φ := Φ) r ν)
    let L := (holding' μ).comp ((plain (realizer n Qr C)).comp (solver (lowered n (2 * l)) C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
    L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player (lowered n (2 * l)) C U j (realize C n.Qa n.Qs Qr (ℬ.plays μ))) ∧
    (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d
      (2 * (h + 520 * l) + 2 ^ 33 * (2 * l + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
    ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i)) := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have := solvers_routed n Qr C j (U := U) (τ := road (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (V := V) r (points Φ.plan))
    twice_points.wider.own.wider.wider.wider (stackedLaw (strippedShortLaw (Φ := Φ) r ν)) row
    (Argument.Reduce.measuring_counts C n.Qa n.Qs Qr hN hK (At228.Argument.eight_le row) (free_counts r 𝒜 ν u)) pre last e he
  rw [stacked_short]
  unfold stacked
  exact this
theorem shortSolvers : ShortSolvers := fun _ _ _ _ _ _ _ _ _ r U j _ _ _ ν 𝒜 _ _ _ _ _ _ u _ fit _ _ pre last e he =>
  shortSolvers_at r U j ν 𝒜 u fit.row pre last e he
theorem shortNamed : ShortNamed := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m _ u _ fit B run
  refine named_of n fun pre last e he i => Prog.Same.trans (Prog.Same.symm (solver_same n Qr C U j _ (plays_same r 𝒜 ν) pre last i)) ?_
  obtain ⟨eq, -, same⟩ := shortSolvers_at r U j ν 𝒜 u fit.row pre last e he
  exact eq ▸ same i
attribute [local irreducible] allTotal OnWire.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger byBorn in
theorem shortAssembled_of (hS : AllSecure) (hN : ShortNamed) (hP : AllPlayed) : ShortAssembled := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets L run T Bound
  obtain ⟨s₁, s₂, -⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets
  obtain ⟨n₁, n₂⟩ := hN Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b fit
  have w := (hP Γ _ _ C R Φ r Z V ν 𝒜 q d h l u).2.2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
end Glaze.Game.At228.Quantum.Tossing
