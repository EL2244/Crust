import Mathlib
/-! # Rime in turns: covers

The counts of Table 1 of proofs/rime-in-turns.md, and what Lemma 1 reads of a cover. No game stands on these keys in Lean. Left
out are the loads given under Table 1, and m, L and the worker sets on teams. -/
namespace Rime.Turns.Covers
open Finset
variable {n N : ℕ}
/-- Each set of f parties lies inside some block. -/
def Cover (f : ℕ) (B : Finset (Finset (Fin n))) : Prop := ∀ F ∈ powersetCard f (univ : Finset (Fin n)), ∃ U ∈ B, F ⊆ U
/-- The squared length m(W, i) of the share of worker i, in pieces. -/
def length (B : Finset (Finset (Fin n))) (W : Finset (Fin n)) (i : Fin n) : ℚ := ∑ U ∈ B with i ∉ U, 1 / (#(W \ U) : ℚ) ^ 2
/-- The worker sets: f + 1 parties, inside no block, whose shares all meet the bound m. -/
def workers (f : ℕ) (B : Finset (Finset (Fin n))) (m : ℚ) : Finset (Finset (Fin n)) :=
  (powersetCard (f + 1) univ).filter fun W => (∀ U ∈ B, ¬ W ⊆ U) ∧ ∀ i ∈ W, length B W i ≤ m
/-- L: the least common multiple of the counts of holders among the workers. -/
def common (f : ℕ) (B : Finset (Finset (Fin n))) (m : ℚ) : ℕ := (workers f B m ×ˢ B).lcm fun x => #(x.1 \ x.2)
/-- L times the even split of worker i, for pieces s. -/
def share {M : Type} [AddCommMonoid M] (B : Finset (Finset (Fin n))) (L : ℕ) (s : Finset (Fin n) → M) (W : Finset (Fin n)) (i : Fin n) : M :=
  ∑ U ∈ B with i ∉ U, (L / #(W \ U)) • s U
/-- **What Lemma 1 reads.** At most f corrupt parties lie inside a block U. Each worker set has holders of the piece of U, all
honest, and their number divides L. The shares of a worker set add up to L times the key. -/
def Reads : Prop := ∀ (n f : ℕ) (B : Finset (Finset (Fin n))) m, f ≤ n → Cover f B →
  (∀ C : Finset (Fin n), #C ≤ f → ∃ U ∈ B, C ⊆ U ∧ ∀ W ∈ workers f B m, (W \ U).Nonempty ∧ Disjoint (W \ U) C ∧ #(W \ U) ∣ common f B m) ∧
  ∀ (M : Type) [AddCommMonoid M] (s : Finset (Fin n) → M), ∀ W ∈ workers f B m,
    ∑ i ∈ W, share B (common f B m) s W i = common f B m • ∑ U ∈ B, s U
/-- The blocks for N parties, where party j is in the team on the point τ j. -/
def teams (τ : Fin N → Fin n) (B : Finset (Finset (Fin n))) : Finset (Finset (Fin N)) := B.image fun U => univ.filter (τ · ∈ U)
/-- **Teams.** A cover of the points gives a cover of the parties, and f + 1 parties inside no block are in different teams. -/
def Teams : Prop := ∀ (n N f : ℕ) (τ : Fin N → Fin n) (B : Finset (Finset (Fin n))), f ≤ n → Cover f B → Cover f (teams τ B) ∧
  ∀ W : Finset (Fin N), #W = f + 1 → (∀ U ∈ teams τ B, ¬ W ⊆ U) → Set.InjOn τ W
/-- A line of Table 1: the blocks form a cover with w worker sets and this L, a share has the length m, and each set of T points
holds a worker set. -/
def Line (f : ℕ) (B : Finset (Finset (Fin n))) (w L : ℕ) (m : ℚ) (T : ℕ) : Prop :=
  Cover f B ∧ #(workers f B m) = w ∧ common f B m = L ∧ (∃ W ∈ workers f B m, ∃ i ∈ W, length B W i = m) ∧
  ∀ S ∈ powersetCard T (univ : Finset (Fin n)), ∃ W ∈ workers f B m, W ⊆ S
def four : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {2, 3, 4}}
def fano : Finset (Finset (Fin 7)) := {{0, 1, 3}, {0, 2, 6}, {0, 4, 5}, {1, 2, 4}, {1, 5, 6}, {2, 3, 5}, {3, 4, 6}}
def affine : Finset (Finset (Fin 9)) := {{0, 1, 3}, {0, 2, 7}, {0, 4, 8}, {0, 5, 6}, {1, 2, 4}, {1, 5, 8}, {1, 6, 7}, {2, 3, 5},
  {2, 6, 8}, {3, 4, 6}, {3, 7, 8}, {4, 5, 7}}
def six : Finset (Finset (Fin 10)) := {{0, 1, 3, 4, 6}, {0, 2, 3, 5, 8}, {0, 4, 7, 8, 9}, {1, 2, 4, 5, 7}, {1, 5, 6, 8, 9}, {2, 3, 6, 7, 9}}
/-- The 14 planes of the space of three bits: the sets of four points whose xor is 0. -/
def planes : Finset (Finset (Fin 8)) := (powersetCard 4 univ).filter fun U => ∀ b : Fin 3, #{x ∈ U | x.val.testBit b} % 2 = 0
def points (n : ℕ) : Finset (Finset (Fin n)) := univ.image fun x => {x}
/-- **Table 1**, on points. For the two covers on teams, each set of five points holds a worker set. That 17 of 25 parties touch
five points is no clause. -/
def Table : Prop := Line 2 four 6 2 (5 / 4) 5 ∧ Line 2 fano 28 6 (29 / 18) 5 ∧ Line 2 affine 72 6 (7 / 3) 5 ∧ Line 2 six 30 2 (3 / 2) 7 ∧
  (#planes = 14 ∧ Line 3 planes 56 6 (25 / 12) 5) ∧ ∀ n ≥ 3, Line 1 (points n) (n.choose 2) 2 (1 + (n - 2) / 4) 2
/-- **A control.** Without the block 234 the four blocks are no cover for two corrupt parties. -/
def Short : Prop := ¬ Cover 2 (four.erase {2, 3, 4})
end Rime.Turns.Covers
