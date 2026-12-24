import Refine.GlazeProof.Witness.Verifier
import Refine.GlazeProof.Proof.GameLists
import Refine.GlazeProof.Proof.Setup
/-! # A typed statement with an accepted proof -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

theorem typed : Typed := by
  intro Γ hρ
  obtain ⟨k1, k2, k3⟩ := row_small hρ
  obtain ⟨B, a, q, h⟩ := text false
  let K : Naming Γ := ⟨fun _ => [], fun _ => [], fun l _ => l⟩
  let b : Name Γ := (0, ⟨0, k1⟩, 0)
  refine ⟨plain, K, b, 0, 0, 0, [], B, h.verdict _ ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, fun c hc => ?_, k3, k2⟩
    · simp only [inputOf, listed, List.length_map, leafPlaces_inside.1]
    · simp only [inputOf, flat_length]
    · exact ZMod.val_lt (0 : ZMod 32)
    · exact ZMod.val_lt (0 : ZMod 32)
    · simp only [inputOf] at hc
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc
      exact ⟨show (-1 : ℤ) ≤ 0 by decide, show (0 : ℤ) ≤ 1 by decide⟩
  · show List.ofFn (0 : Seed) ++ [] = _
    decide

end Refine.Glaze.Argument
