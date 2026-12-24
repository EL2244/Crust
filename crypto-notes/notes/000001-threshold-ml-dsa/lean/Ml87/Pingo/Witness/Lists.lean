import Ml87.Pingo.Proof.Lists.Turns
/-! # Lists that pass, and controls -/
namespace Ml87.Pingo.Lists.Witness
open Finset

/-- Seven triples and two pairs among 25, nine pairs among 18 and nine triples among 27, by party number. -/
def mixed (u : Fin 9) : Finset (Fin 25) := {i | (if i.val < 21 then i.val / 3 else (i.val - 7) / 2) = u.val}
def couples (u : Fin 9) : Finset (Fin 18) := {i | i.val / 2 = u.val}
def triples (u : Fin 9) : Finset (Fin 27) := {i | i.val / 3 = u.val}
/-- The first `2 (f - 1)` parties in pairs, and the last three. -/
def pairsOf (f : ℕ) (u : Fin (f - 1)) : Finset (Fin (2 * f + 1)) := {i | i.val / 2 = u.val}
def triOf (f : ℕ) : Finset (Fin (2 * f + 1)) := {i | 2 * (f - 1) ≤ i.val}
/-- The lists of the six rows on teams and on pairs with a triangle pass their tests, at the `g` of each row, with `f ≤ N - g` on teams. -/
def ListsMet : Prop := (TeamsPass (f := 8) 9 mixed ∧ (∀ u, #(mixed u) = if u.val < 7 then 3 else 2) ∧ 8 ≤ 25 - 9) ∧
  (TeamsPass (f := 8) 10 couples ∧ 8 ≤ 18 - 10) ∧ (TeamsPass (f := 8) 9 triples ∧ (∀ u, #(triples u) = 3) ∧ 8 ≤ 27 - 9) ∧
  ∀ f ∈ [4, 6, 8], PairsPass (pairsOf f) (triOf f)
/-- Control: nine teams of at most nine that cover 25 parties, where two share a member. Eight parties meet them all. -/
def DisjointNeeded : Prop := ∃ team : Fin 9 → Finset (Fin 25), (∀ u, 1 ≤ #(team u) ∧ #(team u) ≤ 9) ∧ (∀ i, ∃ u, i ∈ team u) ∧
  ¬ Hides 8 (univ.image team)
/-- Control: among nine parties, three pairs that share a member, beside a triangle. Three parties meet all pieces. -/
def PairsApart : Prop := ¬ Hides 4 (sides (f := 4) (N := 9) ![{0, 1}, {0, 2}, {0, 3}] {4, 5, 6})
/-- Controls on `g` among 25 parties with eight corrupt. At `g = 8` the root behind a set seed, which belongs to nine signers, reads no seed. At `g = 9` the root of a team of ten reads none.
At `g = 18` each seed has a corrupt holder. -/
def SizesNeeded : Prop := (∀ G : Finset (Fin 25), #G = 9 → read 8 G = ∅) ∧ (∀ G : Finset (Fin 25), #G = 10 → read 9 G = ∅) ∧
  ∀ G C : Finset (Fin 25), #C = 8 → ∀ U ∈ read 18 G, ∃ i ∈ C, i ∉ U
/-- Control: on the Fano plane the order by party number of the set `{0, 1, 3, 4, 5}` has a window that is a line, so windows of places do not serve. -/
def OrderNeeded : Prop := ¬ ∀ t, windows (N := 7) ![0, 1, 3, 4, 5] t ∈ Rime.Turns.Covers.workers 2 Rime.Turns.Covers.fano (29 / 18)

theorem listsMet : ListsMet := by unfold ListsMet TeamsPass PairsPass; decide +kernel
theorem disjointNeeded : DisjointNeeded := ⟨fun u => if u = 1 then insert 0 (mixed u) else mixed u, by decide +kernel, by decide +kernel,
  fun h => absurd (h {0, 6, 9, 12, 15, 18, 21, 23} (by decide)) (by decide +kernel)⟩
theorem pairsApart : PairsApart := fun h => absurd (h {0, 4, 5} (by decide)) (by decide +kernel)
theorem sizesNeeded : SizesNeeded := ⟨fun G h => ((Proof.seeds 25 8 (by norm_num)).2.1 G).2 (by omega), fun G h => ((Proof.seeds 25 9 (by norm_num)).2.1 G).2 (by omega),
  fun _ _ h U hU => exists_mem_notMem_of_card_lt_card (by rw [h, mem_powersetCard_univ.1 (mem_filter.1 hU).1]; norm_num)⟩
theorem orderNeeded : OrderNeeded := by unfold OrderNeeded; decide +kernel
end Ml87.Pingo.Lists.Witness
