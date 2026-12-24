import Common.Hops.Proof.LawVia
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Bytes.Spec
import MoulinMajority.Witness.Runs.Easy
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Witness (small small_ok mem_small_C)
open Common.Hop (fixed_bind fixed_pure fixed_map)

abbrev G₁ : Setup := small 1
theorem ok₁ : G₁.Ok := small_ok le_rfl (by norm_num)
def j₁ : Party G₁ := ⟨1, by simp [small]⟩
theorem j₁_honest : j₁ ∉ G₁.corrupt := by simp [j₁, mem_small_C]
def key₁ : KeyInfo := ⟨0, 0, 0, 0, 0⟩
def rep₁ : Report := ⟨[], [], 0, 0, []⟩
def rec₁ : Party G₁ × KeyInfo × Vals := (j₁, key₁, 0)
def st₁ : State G₁ := ⟨[], [], [rec₁], [], [], 0⟩
def held₁ : Hosts G₁ := { pk := fun _ => [], committees := [(0, [])], disk := [(j₁, rep₁)] }
def out (aim : Aim) (acc : Option (ByteBlame.Account G₁)) (u : Bool × Win) (d : Hosts G₁) : LayerOutput G₁ (End G₁) :=
  ((aim, acc, false), u, d)

theorem broken_nil {G : Setup} (g : Oracles) (s : State G) (h : s.reports = []) : fixed g (inconsistent () s) = PMF.pure false := by
  simp only [inconsistent, h, List.mapM_nil]
  rw [fixed_bind, fixed_pure, PMF.pure_bind, fixed_pure]
  simp
theorem ungranted_nil {G : Setup} (d : Hosts G) (s : State G) (h : s.runs = []) : ¬ RunUnapproved d s := by
  simp [RunUnapproved, h]
theorem filed₁ (s : State G₁) (h : s.stored = [rec₁]) : ¬ SharesMisfiled held₁ s := by
  simp only [SharesMisfiled, h, not_not]
  refine ⟨by simp, rfl, fun e he => ⟨0, ?_⟩⟩
  simp only [held₁, List.mem_singleton] at he
  subst he
  exact ⟨by simp [held₁], by simp [held₁, rep₁]; rfl, rec₁, by simp [h], rfl, rfl, rfl, rfl⟩
end MoulinMajority.OnBytes.Witness
