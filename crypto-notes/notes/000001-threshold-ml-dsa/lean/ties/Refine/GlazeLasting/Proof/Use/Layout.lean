import Refine.GlazeLasting.Statement.Lanes
/-! # Facts on the text of layout, program and lanes -/
noncomputable section
namespace Refine.GlazeLasting
open Glaze (F)

namespace Coin
theorem products_length (n d tree far far' r) : (products n d tree far r).length = (products n d tree far' r).length := by
  unfold products; split <;> simp
theorem rounds_length (n d tree far) : (rounds n d tree far).length = max (joinRound n tree) 3 := by simp [rounds]
theorem rounds_getD (n d tree far) {r} (h : r < max (joinRound n tree) 3) : (rounds n d tree far).getD r [] = products n d tree far (r + 1) := by
  simp [rounds, List.getD_eq_getElem?_getD, List.getElem?_range', h, Nat.add_comm]
theorem joinRound_le {n} (tree) (h : 4 ≤ n) (h' : n ≤ 23) : 2 ≤ joinRound n tree ∧ joinRound n tree ≤ 12 := by
  unfold joinRound half
  cases tree
  · simp; omega
  · have : ((n + 1) / 2 - 1).log2 < 4 := (Nat.log2_lt (by omega)).2 (by omega)
    simp; omega
end Coin

namespace Layout
variable {L : Layout}
theorem asked_eq (L : Layout) (far) : (Coin.rounds L.chain L.index L.tree far).map List.length = L.asked := by
  unfold asked Coin.rounds
  simp only [List.map_map]
  exact List.map_congr_left fun r _ => Coin.products_length ..
theorem rounds_eq (L : Layout) : L.rounds = max (Coin.joinRound L.chain L.tree) 3 := by simp [rounds, asked, Coin.rounds_length]
theorem length_rounds (L : Layout) (far) : (Coin.rounds L.chain L.index L.tree far).length = L.rounds := by
  rw [Coin.rounds_length, rounds_eq]
theorem length_round (L : Layout) (far) {r} (h : r < L.rounds) : ((Coin.rounds L.chain L.index L.tree far).getD r []).length = L.asked[r]! := by
  rw [← L.asked_eq far, ← L.length_rounds far] at *
  simp [h]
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
theorem used_eq (L : Layout) : L.used = L.coins * (L.squares + 1) + 4 * L.blocks + 5 * L.groups * (L.squares + 1) := by
  simp only [used, spare, mu, source]; ring
namespace Fits
variable (h : L.Fits)
include h
theorem rounds_le : 3 ≤ L.rounds ∧ L.rounds ≤ 12 := by
  have := Coin.joinRound_le L.tree h.2.2.2.2.1 h.2.2.2.2.2.1
  rw [rounds_eq]; omega
theorem used_le : L.used ≤ 16384 := h.2.2.2.2.2.2.2.1
theorem coins_pos : 1 ≤ L.coins := Nat.mul_pos h.1 h.2.1
theorem sources_le : 10 ≤ L.sources ∧ L.sources ≤ 30 := by obtain ⟨-, -, -, -, a, b, c, -⟩ := h; unfold sources; omega
theorem masks_le : L.masks ≤ 61 := by have := h.sources_le; have := h.2.2.2.2.2.2.2.2; omega
theorem squares_le : L.squares ≤ 91 := by have := h.sources_le; have := h.masks_le; unfold squares; omega
theorem atoms_le : L.atoms ≤ 154 := by have := h.squares_le; have := h.masks_le; unfold atoms one; omega
theorem coins_le : L.coins * (L.squares + 1) ≤ 16384 := by have := h.used_le; rw [used_eq] at this; omega
theorem coins_le' : L.coins ≤ 16384 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h.coins_le
theorem blocks_le : L.blocks ≤ 4096 := by have := h.used_le; rw [used_eq] at this; omega
theorem per_le : L.per ≤ 16384 := le_trans (Nat.le_mul_of_pos_right _ h.2.1) h.coins_le'
theorem each_le (r) : L.each r ≤ 62 := by
  unfold each
  split
  · rename_i h'; have := served_le (L := L) (r + 1); rw [served_succ h'] at this; have := h.masks_le; omega
  · omega
theorem openings_le (r) : L.openings r ≤ 2 ^ 20 := by
  have := Nat.mul_le_mul h.coins_le' (h.each_le r)
  have := h.2.2.2.1
  unfold openings; split <;> omega
theorem opened_length : 0 < L.opened.length ∧ 256 ∣ L.opened.length ∧ L.used ≤ L.opened.length ∧ L.opened.length ≤ 16384 := by
  have := h.used_le; have := h.2.1; have e := used_eq L
  simp only [opened, List.length_map, List.length_range]
  omega
end Fits
theorem source_lt {k i} (hk : k < L.coins) (hi : i ≤ L.squares) : L.source k i < L.coins * (L.squares + 1) := by
  have := Nat.mul_le_mul_right (L.squares + 1) (Nat.succ_le_of_lt hk)
  unfold source; rw [Nat.succ_mul] at this; omega
theorem source_lt_used {k i} (hk : k < L.coins) (hi : i ≤ L.squares) : L.source k i < L.used := by
  have := source_lt hk hi; rw [used_eq]; omega
theorem plain_lt {k} (hk : k < L.coins) : L.plain k < L.used := source_lt_used hk le_rfl
theorem mu_lt {b j} (hb : b < L.blocks) (hj : j < 4) : L.mu b j < L.used := by rw [used_eq]; unfold mu source; omega
theorem spare_lt {g l i} (hg : g < L.groups) (hl : l < 5) (hi : i ≤ L.squares) : L.spare g l i < L.used := by
  have := Nat.mul_le_mul_right (L.squares + 1) (show 5 * g + l + 1 ≤ 5 * L.groups by omega)
  rw [used_eq]; unfold spare mu source; rw [Nat.succ_mul] at this; omega
theorem spare_add (g l i) : L.spare g l 0 + i = L.spare g l i := by unfold spare mu source; omega
theorem source_add (k i) : L.source k 0 + i = L.source k i := by unfold source; omega
theorem block_lt {k} (hk : k < L.coins) : k / L.per < L.blocks := Nat.div_lt_of_lt_mul hk
theorem of_fits {per blocks groups chain comb tree} (h : of per blocks groups chain comb tree = some L) :
    L.Fits ∧ L = ⟨per, blocks, groups, chain, comb.log2, tree⟩ := by
  unfold of at h
  dsimp only at h
  split at h
  · cases h; exact ⟨by tauto, rfl⟩
  · cases h
end Layout

namespace Lanes
variable (y : Lanes) (L : Layout)
theorem shares_length (a) : (y.shares L a).length = 5 * L.squares := by simp [shares, List.length_flatMap]; omega
theorem claims_length (ρ df lam lk) : (y.claims L ρ df lam lk).length = 5 * L.squares + 9 := by simp [claims, List.length_flatMap]; omega
theorem claims_terms (ρ df lam lk) : ∀ c ∈ y.claims L ρ df lam lk, c.terms.length ≤ 2 * L.squares + 2 := by
  intro c hc
  simp only [claims, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_ofFn] at hc
  rcases hc with (⟨l, -, s, -, rfl⟩ | ⟨j, rfl⟩) | ⟨l, -, rfl⟩ <;> simp [equation] <;> omega
theorem claims_few (h : L.Fits) (ρ df lam lk) : Check.Few (y.claims L ρ df lam lk) := by
  have := h.squares_le
  exact ⟨by rw [claims_length]; omega, fun c hc => by have := y.claims_terms L ρ df lam lk c hc; omega⟩
end Lanes

theorem Program.take_round (p : Program) (x) : (p.take x).round = p.round + 1 ∧ (p.take x).L = p.L ∧ (p.take x).far = p.far := ⟨rfl, rfl, rfl⟩
theorem Program.next_none (p : Program) : p.next = none ↔ p.L.rounds < p.round := by unfold next; split <;> simp [*]
theorem Program.start_round {L far a b least x p} (h : Program.start L far a b least x = .ok p) : p.round = 0 ∧ p.L = L ∧ p.far = far := by
  unfold start need at h
  split at h <;> [split at h; skip] <;> cases h
  exact ⟨rfl, rfl, rfl⟩

end Refine.GlazeLasting
