import LargeTables.Statement.Sampled
import MoulinTables.Proof.Sampled.Chains

/-! # The chains and the rounding, with both parts on the grid 2^17 -/
noncomputable section
namespace LargeTables.Signer
open Common Common.Gauss Moulin.Sampler Real Classical
open MoulinCores (width Picked bits)
open MoulinTables (Row)
open MoulinTables.Sampled (place total_le)

theorem noise : Noise := by
  intro d fit w1 w2 a
  have right : roundings.bind (exactNoise (devs d) a) = indep₂
      (fun i => (interval (-2 ^ 16) (2 ^ (16 + 1) - 1)).bind fun u => (a.1 i).elim (pure 0) fun a =>
        gauss (width d.first / 2 ^ (16 + 1)) (q * a / 2 ^ (16 + 1) + -(u : ℝ) / 2 ^ (16 + 1)))
      fun i => (interval (-2 ^ 16) (2 ^ (16 + 1) - 1)).bind fun u => (a.2 i).elim (pure 0) fun a =>
        gauss (width d.second / 2 ^ (16 + 1)) (q * a / 2 ^ (16 + 1) + -(u : ℝ) / 2 ^ (16 + 1)) := by
    refine ext_mean fun φ => ?_
    simp only [roundings, exactNoise, devs, indep₂, Ladder.boxInt_eq, mean_bind, mean_bind', mean_pure', Ladder.each_bind]
    exact mean_congr _ fun u _ => mean_comm _ _ _
  rw [right]
  exact (ratioLe_indep₂ (fun i => place fit.1.1 fit.1.2.1 fit.1.2.2 w1 _) fun i => place fit.2.1 fit.2.2.1 fit.2.2.2 w2 _).mono total_le

theorem chainsExist : ChainsExist := by
  intro h₁ h₂ a1 a2 b1 b2
  obtain ⟨d, fd, pd, -⟩ := MoulinTables.chainsExist .three h₁ h₂ a1 a2 b1 b2
  obtain ⟨e, fe, -, pe⟩ := MoulinTables.chainsExist .two h₁ h₂ a1 a2 b1 b2
  have s : Row.two.smooth₂ = Row.three.smooth₂ := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n]
  rw [s] at pe
  exact ⟨⟨d.first, e.second⟩, ⟨fd.1, fe.2⟩, pd, pe⟩

end LargeTables.Signer
