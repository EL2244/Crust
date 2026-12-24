import Rime.Turns.Statement.Covers
/-! # Teams, pairs with a triangle, seeds and turns

These are the facts on sets that section 1 of `proofs/pingo-87.md` reads for keys of stock pieces on lists. A piece has a set of holders, its *block* is the
complement, and a *worker set* has `f + 1` parties in no block
whose shares meet the bound of the family (`Rime/Turns/Statement/Covers`). Parties count from 0. No claim here speaks of streams, roots as hashes, key generation or a game. -/
namespace Ml87.Pingo.Lists
open Finset Rime.Turns.Covers
variable {N f : ℕ}

/-- The blocks of a family of holder sets. -/
def blocks (holders : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := holders.image compl
/-- Each set of at most `f` parties misses the holders of some piece. -/
def Hides (f : ℕ) (holders : Finset (Finset (Fin N))) : Prop := ∀ C : Finset (Fin N), #C ≤ f → ∃ u ∈ holders, Disjoint u C

/-! ## Teams -/
/-- The test of (V1) on teams: `f + 1` disjoint sets of 1 to `g` members that cover all parties. -/
def TeamsPass (g : ℕ) (team : Fin (f + 1) → Finset (Fin N)) : Prop :=
  (∀ u v, u ≠ v → Disjoint (team u) (team v)) ∧ (∀ u, 1 ≤ #(team u) ∧ #(team u) ≤ g) ∧ ∀ i, ∃ u, i ∈ team u
/-- **Teams.** A list that passes has a piece that `f` parties miss. The worker sets at the bound 1 are the sets with one member of each team, these are all sets of
`f + 1` parties in no block, and there is one. A set of `2 f + 1` signers that meets each team has a team with one member in it, who is active in each block. -/
def Teams : Prop := ∀ (N f g : ℕ) (team : Fin (f + 1) → Finset (Fin N)), TeamsPass g team → let H := univ.image team
  Hides f H ∧ (∀ W, W ∈ workers f (blocks H) 1 ↔ ∀ u, #(W ∩ team u) = 1) ∧
  (∀ W, #W = f + 1 → (∀ U ∈ blocks H, ¬ W ⊆ U) → W ∈ workers f (blocks H) 1) ∧ (workers f (blocks H) 1).Nonempty ∧
  ∀ S, #S = 2 * f + 1 → (∀ u, (S ∩ team u).Nonempty) → ∃ i, ∀ W ∈ workers f (blocks H) 1, W ⊆ S → i ∈ W
/-- The number of sets of `T` parties that meet each team. -/
def meeting (T : ℕ) (team : Fin (f + 1) → Finset (Fin N)) : ℕ := #{S ∈ powersetCard T univ | ∀ u, (S ∩ team u).Nonempty}
/-- **Two thirds of all sets of 17 meet each team**, for seven triples and two pairs among 25 (0.666) and for nine triples among 27 (0.656). -/
def Counts : Prop := (∀ g (team : Fin 9 → Finset (Fin 25)), TeamsPass g team → (∀ u, #(team u) = if u.val < 7 then 3 else 2) →
    meeting 17 team = 720711 ∧ (25).choose 17 = 1081575) ∧
  ∀ g (team : Fin 9 → Finset (Fin 27)), TeamsPass g team → (∀ u, #(team u) = 3) → meeting 17 team = 5535297 ∧ (27).choose 17 = 8436285

/-! ## Pairs and a triangle -/
/-- The test of (V1): `f - 1` sets of two and one of three, disjoint, that cover all parties. -/
def PairsPass (pair : Fin (f - 1) → Finset (Fin N)) (tri : Finset (Fin N)) : Prop :=
  (∀ u, #(pair u) = 2) ∧ #tri = 3 ∧ (∀ u v, u ≠ v → Disjoint (pair u) (pair v)) ∧ (∀ u, Disjoint (pair u) tri) ∧ ∀ i, i ∈ tri ∨ ∃ u, i ∈ pair u
/-- One piece for each pair and for each side of the triangle. -/
def sides (pair : Fin (f - 1) → Finset (Fin N)) (tri : Finset (Fin N)) : Finset (Finset (Fin N)) := univ.image pair ∪ powersetCard 2 tri
/-- The member of rank `k` by party number, counted from 0. -/
def ranked (s : Finset (Fin N)) (k : ℕ) : Finset (Fin N) := {x ∈ s | #{y ∈ s | y < x} = k}
/-- Turn `t`: the member of rank `t mod 2` in each pair, and the triangle without its member of rank `t mod 3`. -/
def turn (pair : Fin (f - 1) → Finset (Fin N)) (tri : Finset (Fin N)) (t : Fin 6) : Finset (Fin N) :=
  univ.biUnion (fun u => ranked (pair u) (t % 2)) ∪ tri \ ranked tri (t % 3)
/-- The list of turns has the load `ℓ`, and it is the least: no party is active in a larger share of the turns, and each choice of frequencies for the sets in `Ws` gives
some party this share or more. -/
def LeastLoad {m : ℕ} (Ws : Finset (Finset (Fin N))) (turns : Fin m → Finset (Fin N)) (ℓ : ℚ) : Prop :=
  (∀ t, turns t ∈ Ws) ∧ (∀ i, (#{t | i ∈ turns t} : ℚ) ≤ ℓ * m) ∧
  ∀ w : Finset (Fin N) → ℝ, (∀ W, 0 ≤ w W) → ∑ W ∈ Ws, w W = 1 → ∃ i, (ℓ : ℝ) ≤ ∑ W ∈ Ws with i ∈ W, w W
/-- **Pairs and a triangle.** A list that passes has `2 f + 1` parties and a piece that `f` parties miss. The worker sets at the bound 5/4 are the sets with one member of each pair and two of
the triangle, and these are all sets of `f + 1` parties in no block. The six turns have the least load, 2/3. -/
def Pairs : Prop := ∀ (N f : ℕ) (pair : Fin (f - 1) → Finset (Fin N)) (tri : Finset (Fin N)), 1 ≤ f → PairsPass pair tri →
  let H := sides pair tri; let Ws := workers f (blocks H) (5 / 4)
  N = 2 * f + 1 ∧ Hides f H ∧ (∀ W, W ∈ Ws ↔ (∀ u, #(W ∩ pair u) = 1) ∧ #(W ∩ tri) = 2) ∧
  (∀ W, #W = f + 1 → (∀ U ∈ blocks H, ¬ W ⊆ U) → W ∈ Ws) ∧ LeastLoad Ws (turn pair tri) (2 / 3)

/-! ## Seeds -/
/-- The seeds that the root of the group `G` reads: one for each set of `N - g` parties that misses `G`. The parties outside the set hold it. -/
def read (g : ℕ) (G : Finset (Fin N)) : Finset (Finset (Fin N)) := {U ∈ powersetCard (N - g) univ | Disjoint U G}
/-- **Seeds.** For a group of 1 to `g` members, the parties of `X` hold all seeds of its root exactly if they meet the group or number more than `N - g`. So a group that misses a set of
at most `f ≤ N - g` parties has a hidden seed (step 4 in the proof of Lemma K in `proofs/pingo-keys.md`), and at `g = f + 1` the key takes a store in each team
or `N - f` stores. A group of `g` members reads one seed,
and a larger one reads none. At `g = f + 1` a party holds as many seeds as at `g = N - f`, the value that section 1 of `proofs/pingo.md` gives for `T' = f + 1`. -/
def Seeds : Prop := ∀ (N g : ℕ), g ≤ N →
  (∀ G X : Finset (Fin N), 1 ≤ #G → #G ≤ g → ((∀ U ∈ read g G, ∃ i ∈ X, i ∉ U) ↔ (X ∩ G).Nonempty ∨ N - g < #X)) ∧
  (∀ G : Finset (Fin N), (#G = g → read g G = {Gᶜ}) ∧ (g < #G → read g G = ∅)) ∧
  ∀ i : Fin N, 1 ≤ g → #(read g {i}) = #(read (N - g + 1) {i})

/-! ## Turns on four sets and on the planes -/
/-- The six worker sets on four sets, in lexicographic order. -/
def fourTurns : Fin 6 → Finset (Fin 5) := ![{0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}]
/-- The five sets `{p_t, p_(t+1), p_(t+2)}` of an order, with indices modulo 5. -/
def windows (p : Fin 5 → Fin N) (t : Fin 5) : Finset (Fin N) := {p t, p (t + 1), p (t + 2)}
/-- Each set `S` of five has an order whose windows are worker sets, so it has a first one, and each such order has the least load, 3/5, among the worker sets in `S`. -/
def Plane (B : Finset (Finset (Fin N))) (m : ℚ) : Prop := ∀ S : Finset (Fin N), #S = 5 →
  (∃ p : Fin 5 → Fin N, univ.image p = S ∧ ∀ t, windows p t ∈ workers 2 B m) ∧
  ∀ p : Fin 5 → Fin N, univ.image p = S → (∀ t, windows p t ∈ workers 2 B m) → LeastLoad {W ∈ workers 2 B m | W ⊆ S} (windows p) (3 / 5)
/-- **Turns** on four sets, on the Fano plane and on the affine plane. -/
def Turns : Prop := (univ.image fourTurns = workers 2 four (5 / 4) ∧ LeastLoad (workers 2 four (5 / 4)) fourTurns (2 / 3)) ∧
  Plane fano (29 / 18) ∧ Plane affine (7 / 3)
end Ml87.Pingo.Lists
