import NistP.Small.Rust.Adds
import NistP.Small.Text.Parts
/-! # The sum of nine words as modulus.rs makes it -/
namespace NistP.Small.Rust.Sum
open Isa
set_option exponentiation.threshold 700

def lane (id : ℕ) : ℕ × ℕ × List Lane := (id, 9, [⟨"add", [.data 0 (List.range 9), .data 0 (List.range' 9 9)], [.data 0 (List.range 9) 0], []⟩])

theorem means [Routines] {C : Curve} {X : Format C.p} {R : C.S} {F : Calls} {id} (h : ∀ x, F.fn id x = code.sum.eval F x) : Small.Means X (ideal C R) (F.fn (lane id).1) (lane id).2.1 (lane id).2.2 := by
  intro x L hL
  obtain rfl := List.mem_singleton.1 hL
  rw [show (lane id).1 = id from rfl, show (lane id).2.1 = 9 from rfl, funext h]
  exact add_lane (sum.refines F) rfl (fun a b => by obtain ⟨_, rfl, e⟩ := sum.steps a b; exact e) rfl rfl rfl (by decide +kernel) (by decide +kernel)

end NistP.Small.Rust.Sum
