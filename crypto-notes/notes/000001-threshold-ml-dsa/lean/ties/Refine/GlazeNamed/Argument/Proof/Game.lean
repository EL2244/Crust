import Refine.GlazeNamed.Argument.Proof.GameValues
import Refine.GlazeNamed.Argument.Proof.GamePaths
import Refine.GlazeProof.Proof.Top
/-! # Small facts on statements and tables -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

theorem fixed_ora {β : Type} (g : (z : Ora₃ Γ) → z.Ans) (z : Ora₃ Γ) (f : z.Ans → Code₃ Γ β) :
    fixed g (ora₃ z >>= f) = fixed g (f (g z)) := rfl
theorem digest_48 (H : Hash) (l : String) (x : Bytes) : (digest H level192 l x).length = 48 := by simp [digest, Mldsa.read, level192]
theorem same_statement (s : Input) (d : Common.Seed) (more : Bytes) (h : s.block = .ofFn d) :
    statement level192 { s with block := .ofFn d ++ more } = statement level192 s := by
  have : (List.ofFn d ++ more).take level192.hash = s.block.take level192.hash := by
    rw [h, List.take_append_of_le_length (by simp [level192])]
  simp only [statement, this]

theorem challenge_of (K : Naming Γ) (b s d x) : (inputOf K b s d x).challenge = List.ofFn s.2.2.1 := by
  obtain ⟨n, ct, c, O, δ, δ', lam, o, ℓ, sz⟩ := s
  simp only [inputOf]
theorem checks_block (s : Input) (y : Bytes) (m γ e) : Checks level192 { s with block := y } m γ e ↔ Checks level192 s m γ e := by
  simp only [Checks, Relations, globals]

end Refine.Glaze.Argument
