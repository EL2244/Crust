import Gyre.Async.Witness.Keys.SignRun
import Gyre.Async.Witness.Keys.Trace
open Common
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Game Gyre.Async.Game.Wit Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Classical
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Wit48

theorem reaches_holds : Reaches := by
  let _ := Pick.zero
  obtain ⟨τ, h, z, pub, y, hs, hu, hm, hy, hl, hr, hk, ht⟩ := calm_signs
  have h1 := steps_asCorrupt (p := 3) (g := 4) ctx_cor (by decide) hs
  generalize hσ : Corrupt.asCorrupt 3 4 τ = σ at h1
  obtain ⟨n, g, k, -, hc⟩ : ∃ a b c, (kgSetup.Capped σ ↔ a ≤ kgSetup.N ∧ b ≤ kgSetup.NG ∧ c ≤ kgSetup.NC) ∧
      ((capped a b c).Capped σ ↔ a ≤ a ∧ b ≤ b ∧ c ≤ c) := ⟨_, _, _, Iff.rfl, Iff.rfl⟩
  replace hc := hc.2 ⟨le_rfl, le_rfl, le_rfl⟩
  obtain ⟨acts, ha⟩ := acts_of_steps h1 hc
  rw [← Kg.game_eq n g k] at ha
  obtain ⟨x, hx, hu⟩ : σ.Had (.used h .pub 1 pub) := hσ ▸ hu.asCorrupt
  obtain ⟨x', hx', hm'⟩ : σ.Had (.held (.msg z 1 0)) := hσ ▸ hm.asCorrupt
  refine ⟨capped n g k, pubAt, ones, 0, 0, 0, Pick.H, acts, σ, capped_ok .., ones_lies.fixed, zero_lies.fixed,
    fun _ => by norm_num, ha, z, 1, 0, y, ⟨x', hx', hm'⟩, hσ ▸ hy.asCorrupt, hl,
    by rw [hr]; rfl, _, List.mem_filterMap.2 ⟨(h, .pub, pub), List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, hu, rfl⟩⟩, rfl⟩,
    And.symm ((and_iff_left_of_imp fun e => List.mem_flatMap.2 ⟨x', hx', List.mem_filterMap.2 ⟨_, hm', if_pos e⟩⟩).2 ?_)⟩
  have e1 : (capped n g k).keyAt pubAt z = picked := hk
  have e2 : ((capped n g k).game pubAt Pick.H ones 0 0).stepVals .none h pub .pub
      (((capped n g k).game pubAt Pick.H ones 0 0).truePt h 0) = lifted (List.ofFn picked.t) := by
    rw [Kg.game_eq, ← ht]
    simp only [Corrupt.stepVals_cor, Corrupt.truePt_cor]
  dsimp only
  rw [e1, e2]
  refine ⟨rfl, funext fun i => ?_⟩
  dsimp only [Public.key]
  rw [scalars_lifted]
  exact (congrFun (Forms.getD_ofFn picked.t) i).symm
end Gyre.Async.Coupling
