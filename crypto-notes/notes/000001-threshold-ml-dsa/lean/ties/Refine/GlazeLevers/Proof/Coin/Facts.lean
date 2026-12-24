import Refine.GlazeLevers.Proof.Coin.Rounds
import Refine.GlazeLevers.Proof.Layout.Calls
/-! # Facts on the text of program and crosses -/
noncomputable section
namespace Refine.GlazeLevers
open Glaze (F)
open GlazeLasting.Coin (joinRound joinRound_le products products_length high low)
open Classical

namespace Coin
/-- The crosses, with a test that computes. -/
def unitList (n d : ℕ) (tree : Bool) : List (ℕ × ℕ) := (n + 3, d - 3) :: (n, 3) :: ((List.range' 1 (n - 1)).filter fun i =>
  let j := if i < (n + 1) / 2 then i else i - (n + 1) / 2; j == 1 || (tree && j % 2 == 1)).map fun i => (i - 1, 2)
def crossList (n d : ℕ) (tree : Bool) : List (ℕ × ℕ × ℕ) := (unitList n d tree).zipIdx.flatMap fun ((first, size), u) => (List.range size).flatMap fun a =>
  (List.range' (a + 1) (size - (a + 1))).map fun b => (first + a, first + b, if u = 0 then 31 + (2 ^ a + 2 ^ b) else if u = 1 then 23 + (2 ^ a + 2 ^ b) else first + b)
theorem cross_all : ∀ n < 24, 4 ≤ n → ∀ d ∈ [6, 7], ∀ tree, (crossList n d tree).length ≤ 31 ∧ ((crossList n d tree).map fun x => (x.1, x.2.1)).Nodup ∧
    ∀ x ∈ crossList n d tree, x.1 < x.2.1 ∧ x.2.1 < n + d ∧ x.2.2 < 55 := by decide +kernel
end Coin

namespace Layout
variable {L : Layout}
theorem crosses_eq (L : Layout) : L.crosses = Coin.crossList L.chain L.index L.tree := by
  have : L.units = Coin.unitList L.chain L.index L.tree := by
    unfold units Coin.unitList
    congr 3
    exact List.filter_congr fun i _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [Ends]
  rw [crosses, this]; rfl
theorem cross_joined {x} (h : x ∈ L.crosses) : L.Joined x.1 x.2.1 := by
  simp only [crosses, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1] at h
  obtain ⟨⟨⟨first, size⟩, u⟩, m, a, ha, b, hb, rfl⟩ := h
  exact ⟨(first, size), List.fst_mem_of_mem_zipIdx m, by dsimp only at *; omega⟩
/-- The layout keeps the caps, on the masks of the program. -/
def Good (L : Layout) : Prop := L.Fits ∧ L.Real
theorem served_zero : L.served 0 = 0 := by simp [served]
theorem served_succ {r} (h : r < L.rounds) : L.served (r + 1) = L.served r + L.asked[r]! := by
  unfold rounds at h
  unfold served
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem h, getElem!_pos L.asked r h]; simp
theorem served_of_le {r} (h : L.rounds ≤ r) : L.served r = L.masks := by simp [served, masks, List.take_of_length_le h]
theorem served_le (r) : L.served r ≤ L.masks := by
  unfold served masks
  conv_rhs => rw [← List.take_append_drop r L.asked, List.sum_append]
  omega
theorem served_each {r} (h : r ≤ L.rounds) : L.served r + L.each r ≤ L.masks + 1 := by
  unfold each
  split
  · rename_i h'; have := served_le (L := L) (r + 1); rw [served_succ h'] at this; omega
  · have := served_le (L := L) r; omega
theorem block_lt {k} (hk : k < L.coins) : k / L.per < L.blocks := Nat.div_lt_of_lt_mul hk
theorem coin_lt {b w} (hb : b < L.blocks) (hw : w < L.per) : b * L.per + w < L.coins := by
  have := Nat.mul_le_mul_right L.per (Nat.succ_le_of_lt hb)
  unfold coins; rw [Nat.succ_mul] at this; rw [Nat.mul_comm L.per]; omega
theorem value_lt {k i} (hk : k < L.coins) (hi : i ≤ L.squares) : L.value k i < L.values := by
  have := Lay.value_lt (L := L) (k := k) (by omega) hi; omega
namespace Good
variable (h : L.Good)
include h
theorem asked_eq (far) : (Coin.rounds L.chain L.index L.tree far).map List.length = L.asked := by
  rw [h.2, Coin.asked, Coin.rounds_eq, Coin.rounds_eq]
  simp only [List.map_map]
  exact List.map_congr_left fun r _ => products_length ..
theorem length_rounds (far) : (Coin.rounds L.chain L.index L.tree far).length = L.rounds := by rw [rounds, ← h.asked_eq far, List.length_map]
theorem length_round (far) {r} (hr : r < L.rounds) : ((Coin.rounds L.chain L.index L.tree far).getD r []).length = L.asked[r]! := by
  rw [← h.length_rounds far] at hr
  rw [← h.asked_eq far]
  simp [hr]
theorem rounds_le : L.rounds ≤ 12 := by
  have := joinRound_le L.tree h.1.2.2.2.2.1 h.1.2.2.2.2.2.1
  rw [← h.length_rounds 0, Coin.rounds_eq]; simp; omega
theorem sources_le : 10 ≤ L.sources ∧ L.sources ≤ 30 := by obtain ⟨⟨-, -, -, -, a, b, c, -⟩, -⟩ := h; unfold sources; omega
theorem masks_le : L.masks ≤ 61 := (Lay.sizes h.1).2.1
theorem squares_le : L.squares ≤ 91 := (Lay.sizes h.1).2.2.1
theorem per_le : L.per ≤ 65536 := (Lay.sizes h.1).2.2.2.2.2.2.2.2
theorem coins_le : L.coins ≤ 65536 := (Lay.sizes h.1).2.2.2.2.1
theorem crosses : L.crosses.length ≤ 31 ∧ (L.crosses.map fun x => (x.1, x.2.1)).Nodup ∧ ∀ x ∈ L.crosses, x.1 < x.2.1 ∧ x.2.1 < L.sources ∧ x.2.2 < 55 := by
  obtain ⟨⟨-, -, -, -, a, b, c, -⟩, -⟩ := h
  rw [crosses_eq]; exact Coin.cross_all _ (by omega) a _ (by simpa using c) _
theorem atoms_le : L.atoms ≤ 185 := by have := h.squares_le; have := h.masks_le; have := h.crosses.1; unfold atoms crossed one; omega
theorem each_le (r) : L.each r ≤ 62 := by
  unfold each
  split
  · rename_i h'; have := served_le (L := L) (r + 1); rw [served_succ h'] at this; have := h.masks_le; omega
  · omega
theorem source_lt {k i} (hk : k < L.coins) (hi : i ≤ L.squares) : L.source k i < 256 * L.samples := Lay.slot_lt h.1 _ (value_lt hk hi)
theorem spare_lt {g l i} (hg : g < L.groups) (hl : l < 5) (hi : i ≤ L.squares) : L.spare g l i < 256 * L.samples := by
  refine Lay.slot_lt h.1 _ ?_
  have := Lay.value_lt (L := L) (k := L.coins + 5 * g + l) (by omega) hi
  unfold value at *; omega
theorem cross_lt {k x} (hk : k < L.coins) (hx : x ∈ L.crosses) : L.cross k x.1 x.2.1 < 256 * L.products.length := by
  have := List.idxOf_lt_length_of_mem ((Lay.apart L h.1).2.2.2.2 k hk _ _ (cross_joined hx)).2
  have := Nat.mod_lt (L.source k x.1) (show 0 < 256 by omega)
  unfold cross; omega
end Good
theorem samples_le (L : Layout) : L.samples ≤ L.products.length := by simp [products]
end Layout
theorem LayoutIs.good {l L} (h : LayoutIs l L) : L.Good := ⟨h.fits.1, h.real⟩
theorem LayoutIs.fields {l L} (h : LayoutIs l L) : l.per_block.val = L.per ∧ l.blocks.val = L.blocks ∧ l.groups.val = L.groups ∧ l.chain.val = L.chain ∧
    l.index.val = L.index ∧ l.tree = L.tree := by rw [h.shape]; simp

end Refine.GlazeLevers
