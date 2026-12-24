import Refine.SeedEngine.Statement.Grown
import Refine.SeedEngine.Witness.Runs
import Refine.SeedEngine.Witness.Words
/-! # A state of a party in a run, and a run that grows twice -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness.States
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

def t0 : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 1#usize⟩
def nd (ring : Ring) : Node := ⟨ring, u 1, u 0, s 0, false, u 0, false, .Given⟩
def P0 (ring : Ring) : Plan :=
  ⟨t0, ⟨s 15, s 0, s 15, s 15, false⟩, v [nd ring], v [], v [], v [], v [], v [], v [], v [], u 0, u 0, none, u 0, v [], true, v [], false, v [], none, none⟩
def z64 : Array U8 64#usize := Array.repeat 64#usize 0#u8
def r0 (ring : Ring) : run.Run := ⟨P0 ring, u 0, z64, ⟨u 4, 3#u8⟩, z64, z64, .Ready, u 0, ⟨v [.None], v [.None], v [], v [], v []⟩, none, v [], none,
  v [], v [], v [v []], v [v []], v [u 0], v [], v [], v [], v [], w 0, none, none, none, ⟨Array.repeat 32#usize 0#u8⟩⟩
def x0 (ring : Ring) : Online := ⟨⟨P0 ring, 0, bytes z64.val, bytes z64.val, bytes z64.val, .Ready, 0,
  ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, none, [], none, [], [], [[]], none, List.replicate 32 0⟩, [], []⟩
theorem dg (ring : Ring) : deg (P0 ring) = 4 := by simp [deg, degreeOf, P0, t0, degree]
theorem drives (ring : Ring) : Drives (r0 ring) (x0 ring) where
  fixed := ⟨rfl, rfl, rfl, rfl, by show IsSmall _ (deg (P0 ring)); rw [dg]; exact ⟨by simp [Degree], rfl, rfl⟩⟩
  view := ⟨rfl, rfl, rfl, rfl, rfl⟩
  store := ⟨⟨rfl, fun w h => by
      have : w = 0 := by have : w < 1 := h; omega
      subst this; cases ring <;> trivial⟩, ⟨rfl, fun w h => by
      have : w = 0 := by have : w < 1 := h; omega
      subst this; cases ring <;> trivial⟩, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, .nil,
    fun _ _ _ _ h => by cases h⟩
  coins := .none
  waiting := ⟨rfl, by cases ring <;> exact Nat.zero_lt_one, by show 1 ≤ cap; decide, fun l hl => by
    have : l = [] := by simpa [x0] using hl
    subst this; simp⟩
  tables := ⟨rfl, by
    have h : (P0 ring).nodes.val = [nd ring] := rfl
    show [0] = givens (P0 ring)
    simp [givens, node, h, nd]⟩
  panels := ⟨List.nodup_nil, fun _ h => by cases h⟩
  bounds := ⟨by show 0 ∈ listed (preparers (P0 .Bit)); decide, Nat.zero_le _⟩
  unused := ⟨rfl, rfl, rfl, rfl, rfl⟩
  names := rfl
  pending := ⟨⟨List.Pairwise.nil, .nil⟩, by show 0 < cap; decide⟩
  seals := ⟨rfl, rfl, rfl⟩
/-- A state of a party with one wire that the caller may give. -/
theorem gives (ring : Ring) : ∃ r x, Drives r x ∧ x.MayGive 0 ring 1 :=
  ⟨_, _, drives ring, ⟨Nat.zero_lt_one, rfl, rfl⟩, rfl, .inl rfl, le_rfl⟩

open Full Full.Witness in
/-- The empty run grows, and grows again. -/
theorem since : ∃ P c n, Since P c n ∧ n + 1 < 2 ^ 31 ∧ (grow c).1.isSome := by
  have b0 := Built.run terms 15#u32 false false 0 valid (by norm_num)
  have r0 : (tested (Full.place (settle c0))).refused = false := by
    simp [tested, Full.place, settle, later, e0, Build.need, Build.vec_val, lastRound, Build.most]
  have g0 : (grow c0).1.isSome := by simp [grow, r0]
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 g0
  refine ⟨P, _, 1, Since.start b0 (by norm_num) hP, by norm_num, ?_⟩
  have r1 : (tested (Full.place (settle (grow c0).2))).refused = false := by
    simp only [grow, r0]
    simp [tested, Full.place, settle, later, e0, Build.need, Build.vec_val, lastRound, Build.most, Build.word_val]
  show (grow (grow c0).2).1.isSome
  generalize (grow c0).2 = c at r1
  simp [grow, r1]

end Refine.SeedEngine.Batch.Witness.States
