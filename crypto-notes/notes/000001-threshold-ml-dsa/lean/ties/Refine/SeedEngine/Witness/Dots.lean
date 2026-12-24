import Refine.SeedEngine.Statement.CheckShort
import Refine.SeedEngine.Witness.Words
import Refine.SeedEngine.Proof.Plan.Planes
/-! # The premises on dots and groups can be met -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine Check
open seed_engine.program hiding Ring Unit

/-- An open dot of a wire of one lane with itself. -/
def square : Dot := ⟨⟨u 0, 0#isize, 1#isize, 1#isize⟩, ⟨u 0, 0#isize, 1#isize, 1#isize⟩, u 1, u 1, u 1, u 1⟩
def squareLine (ring : Ring) : Line := ⟨ring, u 1, ⟨v [], none, none⟩, none, some (u 0), some (u 0), w 0, some square, v [], u 0⟩
def shorts : store.Store := ⟨v [.Residues (v [s 5])], v [], v [.Residues (v [s 25])], v [], v []⟩
def bits : store.Store := ⟨v [.Words (v [0#u64, 0#u64])], v [], v [.Words (v [0#u64])], v [], v []⟩

theorem dotted {S : Type} (g : ℕ) (hg : 1 ≤ g) (has : Wire → List S → Prop) (ring : Ring) (a : S) (h : has (u 0) [a]) :
    Dotted g has (squareLine ring) square fun _ => [a] where
  dot := rfl
  sizes := ⟨⟨by simp [ViewOk, square], by simp [ViewOk, square], by unfold Size; decide, by decide⟩, hg, rfl⟩
  room := by decide
  sides b hb := by
    obtain rfl : b = u 0 := by simpa [square] using hb
    exact ⟨h, one_dvd _⟩
  less := .inl rfl
theorem hasShort : HasShort shorts (u 0) [5] := ⟨by decide, v [s 5], rfl, by unfold RedS; decide, rfl⟩
theorem short_dot : Dotted 26 (HasShort shorts) (squareLine .Short) square (fun _ => [5]) ∧
    Linear (HasShort shorts) (ShowsShort shorts) (squareLine .Short) (fun _ => [5]) [25] :=
  ⟨dotted _ (by decide) _ _ _ hasShort, nofun, fun p hp => by
    obtain rfl := Option.some.inj hp
    exact ⟨⟨v [s 25], rfl, by unfold RedS; decide, rfl⟩, rfl⟩⟩
theorem bit_dot : Dotted 256 (HasBits 2 bits) (squareLine .Bit) square (fun _ => [0]) ∧
    Linear (HasBits 2 bits) (ShowsBits 2 bits) (squareLine .Bit) (fun _ => [0]) [0] :=
  ⟨dotted _ (by decide) _ _ _ ⟨by decide, _, rfl, Planes.zero 2 2 1⟩, nofun, fun p hp => by
    obtain rfl := Option.some.inj hp
    exact ⟨⟨_, rfl, Planes.zero 2 1 1⟩, rfl⟩⟩
theorem groups : GroupsP shorts ⟨v [⟨u 0, u 0, u 0, u 0⟩], v [.repeat 26#usize 0#u32], u 1⟩ fun _ => [5] where
  weights := by unfold RedPs RedS; decide
  size := ⟨rfl, by decide, nofun⟩
  entries e he := by
    obtain rfl := List.mem_singleton.1 he
    refine ⟨by decide, fun a ha => ?_⟩
    obtain rfl : a = u 0 := by simpa using ha
    exact ⟨hasShort, by decide⟩

end Refine.SeedEngine.Batch.Witness
