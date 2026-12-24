import NistP.Small.Prep.Fields
import NistP.Kernel.All
/-! # From prepare_key and prepare_peer to the calls that take keys and peers -/
namespace NistP.Small.Prep
open Isa NistP.Small.Text
set_option maxRecDepth 100000

def shift (a : ℕ) : Given → Given
  | .data k l h => .data k (l.map (a + ·)) h
  | g => g
/-- Where the drivers of functions 4 and 5 lay the tables of the key and of the peer. -/
def start (D : Dump) (i : ℕ) : ℕ := if i = 0 then 72 + D.words 0 else 72
def handing (D : Dump) : Bool := [0, 3].all fun i => (tablesGiven D i).all (· matches .data ..) &&
  (givenOver D (4 + min i 1) 0).filter (fun g => (if i = 0 then 400 else 100) ≤ g.input) == (tablesGiven D i).map (shift (start D i))

theorem hands {p} {X : Format p} {D : Dump} (c : handing D) {i} (hi : i ∈ [0, 3]) {ι o w} (e : ∀ j, w.getD (start D i + j) 0 = o.getD j 0 ∨ ∀ g ∈ tablesGiven D i, g.below j)
    (h : ∀ g ∈ tablesGiven D i, g.Holds X ι o) : ∀ g ∈ givenOver D (4 + min i 1) 0, (if i = 0 then 400 else 100) ≤ g.input → g.Holds X ι w := fun g hg k => by
  have c := List.all_eq_true.1 c i hi
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at c
  obtain ⟨g', m, rfl⟩ := List.mem_map.1 (c.2 ▸ List.mem_filter.2 ⟨hg, decide_eq_true k⟩)
  have := c.1 _ m
  have h := h _ m
  cases g' <;> first | cases this | skip
  rename_i kind l n _
  simp only [shift, Given.Holds, words, List.map_map, Function.comp_def] at h ⊢
  rwa [List.map_congr_left (g := (o.getD · 0)) fun j hj => (e j).resolve_right fun b => by have := List.all_eq_true.1 (b _ m) j hj; simp at this]

/-- STATUS: words that begin, at the place of the driver, as the results of prepare do meet what functions 4 and 5 ask of the tables of keys and peers. -/
theorem handed : ∀ D ∈ dumps, ∀ {p} {X : Format p}, ∀ i ∈ [0, 3], ∀ {ι o w}, (∀ j < Seam.words D i, w.getD (start D i + j) 0 = o.getD j 0) →
    (∀ g ∈ tablesGiven D i, g.Holds X ι o) → ∀ g ∈ givenOver D (4 + min i 1) 0, (if i = 0 then 400 else 100) ≤ g.input → g.Holds X ι w := fun D hD _ _ i hi _ _ _ e => by
  have := List.all_eq_true.1 (show dumps.all (fun D => handing D && [0, 3].all fun i => (tablesGiven D i).all (·.below (Seam.words D i))) by kernel_decide) D hD
  simp only [Bool.and_eq_true] at this
  refine hands this.1 hi fun j => (Nat.lt_or_ge j (Seam.words D i)).imp (e j) fun le g hg => ?_
  have := List.all_eq_true.1 (List.all_eq_true.1 this.2 i hi) g hg
  cases g <;> simp only [Given.below, List.all_eq_true, decide_eq_true_eq] at this ⊢ <;> first | exact fun a b => (this a b).trans_le le | omega

end NistP.Small.Prep
