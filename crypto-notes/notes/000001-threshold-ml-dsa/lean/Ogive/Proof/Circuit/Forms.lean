import Ogive.Proof.Circuit.CheckRows
import Ogive.Proof.Circuit.CheckWider
/-! # Counts and forms of the four circuits -/
namespace Ogive.Wires
open Ints.Kit

theorem Shaped.cases {ρ : Row} (h : Shaped ρ) : (ρ.g = 3 ∧ ρ.bits = 6 ∧ ρ.a = 2) ∨ (ρ.g = 4 ∧ ρ.bits = 7 ∧ ρ.a = 2) ∨ (ρ.g = 3 ∧ ρ.bits = 7 ∧ ρ.a = 2) ∨
    (ρ.g = 3 ∧ ρ.bits = 7 ∧ ρ.a = 3) := by
  simpa only [Shaped, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] using h
theorem Shaped.good {ρ : Row} (h : Shaped ρ) : ∃ N n depth products t, good ρ.g ρ.bits ρ.a (made ρ) N n depth products t ∧ t + 1 = early ρ ∧
    [ρ.g + 80 + ρ.links + ρ.bits, n, depth, products] =
      if ρ.bits = 6 then [95, 199, 26, 341] else if ρ.g = 4 then [97, 289, 27, 495] else if ρ.a = 2 then [104, 288, 27, 494] else [103, 287, 27, 493] := by
  unfold made early Row.links
  rcases h.cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp only [a, b, c, table_three.1, table_three.2, table_four.1, table_four.2]
  exacts [⟨_, _, _, _, _, good_one, early_one, rfl⟩, ⟨_, _, _, _, _, good_two, early_two, rfl⟩, ⟨_, _, _, _, _, good_three, early_three, rfl⟩,
    ⟨_, _, _, _, _, good_four, early_four, rfl⟩]
theorem shapes : Shapes := by unfold Shapes Shaped; decide +kernel
theorem forms : Forms := fun _ h => let ⟨_, _, _, _, _, a, b, _⟩ := h.good; (good_spec a b).1
theorem counts : Counts := fun _ h => by
  obtain ⟨_, _, _, _, _, a, a', b⟩ := h.good
  obtain ⟨f, o, has, c, d, e⟩ := good_spec a a'
  exact ⟨o, has, by rw [f.rands, c, d, e, b]⟩
end Ogive.Wires
