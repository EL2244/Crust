import Refine.PingoHelped.Proof.Plans.Small
/-! # The first set for a key check -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

/-- The member of G in the first set of party i. -/
def pick (i G : ℕ) : ℕ := if G.testBit i then i else (members G)[0]!
def Plan.first (x : Plan) (i : ℕ) : ℕ := setOf (x.lists.map (pick i))
theorem pick_bit {i G : ℕ} (h : 0 < size G) : G.testBit (pick i G) := by
  unfold pick; split
  · assumption
  · rw [getElem!_pos (members G) 0 h]; exact (mem_members.1 (List.getElem_mem h)).2
namespace Plan
variable {x : Plan} (h : x.Valid) (i : ℕ)
include h
theorem Valid.pos {G} (hG : G ∈ x.lists) : 0 < size G := size_pos (h.lt64 (h.parted.lt hG)) (h.parted.2.1 G hG)
theorem Valid.same {G H q} (hG : G ∈ x.lists) (hH : H ∈ x.lists) (a : G.testBit q) (b : H.testBit q) : G = H := by
  by_contra ne
  haveI : Std.Symm fun a b : ℕ => a &&& b = 0 := ⟨fun _ _ e => (Nat.and_comm ..).trans e⟩
  have := h.parted.2.2.1.forall hG hH ne
  rw [apart this a] at b; cases b
theorem first_bit {G q} (hG : G ∈ x.lists) (t : G.testBit q) : (x.first i).testBit q ↔ q = pick i G := by
  rw [first, setOf_bit, List.mem_map]
  exact ⟨fun ⟨H, hH, e⟩ => by rw [h.same hG hH t (e ▸ pick_bit (h.pos hH)), e], fun e => ⟨G, hG, e.symm⟩⟩
theorem first_lt : x.first i < 2 ^ x.row.N := Nat.lt_pow_two_of_testBit _ fun q hq => by
  rw [Bool.eq_false_iff, Ne, first, setOf_bit, List.mem_map]
  rintro ⟨G, hG, rfl⟩
  have := lt_of_bit (h.parted.lt hG) (pick_bit (i := i) (h.pos hG)); omega
/-- The two corners that the first set lacks. -/
theorem corners {l t a b c} (e : x.lists = l ++ [t]) (m : members t = [a, b, c]) (ab : a < b) (bc : b < c) :
    ∃ u w, (members t).filter (¬ (x.first i).testBit ·) = [u, w] ∧ u ≠ w ∧ u ≠ pick i t ∧ w ≠ pick i t ∧
      ∀ q, t.testBit q ↔ q = pick i t ∨ q = u ∨ q = w := by
  have ht : t ∈ x.lists := by simp [e]
  have bits (q) : t.testBit q ↔ q = a ∨ q = b ∨ q = c := by rw [bit_mem (h.lt64 (h.parted.lt ht)), m]; simp
  have f : (members t).filter (¬ (x.first i).testBit ·) = [a, b, c].filter (· ≠ pick i t) := by
    rw [← m]; exact List.filter_congr fun q hq => by simp only [first_bit h i ht (mem_members.1 hq).2]
  rw [f]
  simp only [bits]
  rcases (bits _).1 (pick_bit (i := i) (h.pos ht)) with o | o | o <;> rw [o]
  · exact ⟨b, c, by simp [ab.ne', (ab.trans bc).ne'], by omega, by omega, by omega, fun q => by omega⟩
  · exact ⟨a, c, by simp [ab.ne, bc.ne'], by omega, by omega, by omega, fun q => by omega⟩
  · exact ⟨a, b, by simp [bc.ne, (ab.trans bc).ne], by omega, by omega, by omega, fun q => by omega⟩
end Plan

end Refine.PingoHelped
