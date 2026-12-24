import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.VerifierAux
import Aggregate.Circuit.Proof.Fidelity.WalkPlays

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Class} {Z : Statement}

theorem oracleOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : OracleOk X φ σ p Z := by
  intro o ho n
  have H := (rows_force K R X σ).1
  have hk : 1 ≤ Z.pins.g₁.kappa := by
    have := F.2.1.sizes; have := F.2.2.2.2.2.2.1; omega
  obtain ⟨-, hm, hκ, -⟩ := A.oracles
  refine monoT (bindT (H.readDigests n) fun cap => bindT (t_chals H _) fun pt =>
    bindT (t_readE H) fun v => pureT _) ?_
  rintro h1 m _ _ ⟨cap, _, ⟨hl, hw, rfl⟩, pt, m₂, ⟨hp, hd⟩, v, m₃, hr, rfl, rfl⟩
  rw [hm, hκ] at hp ⊢
  set g := Z.pins.g₁
  have hp' : pt.length = g.logMsg + 6 + (g.kappa - 1) := by omega
  have ho' : val φ σ (const X.O o) = (o : E4) := by
    rw [val, ev_const h1, φ.commutes]
    interval_cases o
    · rw [T.word 0 (by norm_num)]; simp [Fields.word]
    · rw [X.one]; simp
  refine ⟨hl, hw, _, runs_sampled g o hd hp' hr, ⟨_, ⟨by simp; omega, fun i hi => ?_⟩, fun _ _ => rfl⟩,
    ⟨_, ⟨by simp; omega, fun i hi => ?_⟩, fun _ _ => rfl⟩, ⟨by simp; omega, fun i hi => ?_⟩, rfl⟩
  · split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simp; omega)]
      simp [pv, ofList, List.getD_eq_getElem?_getD]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← ho']
      simp [show i - (pt.length - (g.logMsg + 6)) = 0 by omega]
  · simp [pv, ofList, List.getD_eq_getElem?_getD, hi]
  · simp [sample, pv, ofList, List.getD_eq_getElem?_getD, hi]

end Aggregate.Iop.Fidelity.Top
