import MoulinMajority.Witness.PackedOnBytes.PassValLucky
import MoulinMajority.Witness.PackedOnBytes.PassValOk
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit)

theorem packValues : PackValues := by
  intro g key rid home
  have ht := ok_tP key home
  obtain ⟨T, hdiag, hsupp, hun⟩ := luckyP ht (rA (tP key)) (dithP (tP key))
  have hP : R5.Plain T := ⟨fun j => funext fun u => hdiag j u, fun i j n k => by rw [hsupp i j (.opening n) fun b h => by cases h]; rfl⟩
  have hr3 : #((rA (tP key)) 3).audited = (tP key).audits ∧ ((rA (tP key)) 3).audited ⊆ range (tP key).candidates :=
    ⟨card_range _, fun x hx => by simp only [rA, mem_range] at hx ⊢; unfold Task.candidates; omega⟩
  have L : Lane key T := ⟨ht, Wit.true_all ht causal trueRun (sizes _ _ ht) hr3 hun,
    Wit.goes_all ht causal trueRun (sizes _ _ ht) hr3 hun⟩
  exact ⟨T, hP, fun ν f => ⟨scriptOf key T ν f rid g, rfl, rfl, rfl, rfl, rfl, rfl, ok_of g L hun hP⟩⟩
end MoulinMajority.ByteMove.PkWit.Pass.Val
