import Witness.Claims.Convention
/-! # Further clauses of the calling convention -/
namespace PQ.Join.Controls
open Isa hiding Val
open Isa.Core Isa.X86

theorem whole_word : (place []).word (.int (2 ^ 40)) = 2 ^ 40 := by decide

theorem called_by_name : bare (.call "f" [.int 1]) = .call "f" [] := by decide

/-- `Framed` covers six arguments and the largest alignment. -/
theorem framing {asm text p} (h : Build.Framed ⟨false, asm, text⟩) (k : p ∈ asm) :
    ∃ (ρ : Frame) (s : State), ρ.Calls false p #[⟨#[], true, 2 ^ 32, none, 0⟩] 0 (.replicate 6 (.int 0)) s :=
  h p k _ _ _ (by simp) (by decide) (by simp)

end PQ.Join.Controls
