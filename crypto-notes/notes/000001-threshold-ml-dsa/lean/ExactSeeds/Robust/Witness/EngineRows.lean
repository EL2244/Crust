import ExactSeeds.Robust.Witness.Engine
import ExactSeeds.Robust.Witness.IdealProfiles
/-! # The robust form on points: engines among 4, 7, 13 and 25 holders

At the design's test slots a check on one attempt folds in three levels on bits and four modulo `p`, and an audit of five attempts in four and five.
One engine with these levels fits all corrupt sets, and honest statements lie within its caps for accounts. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine
open Shares (Rg Product)
open Shares.Witness (products_two products_short)

/-- The block counts at the design's test slots. -/
def blocks : Mode → Rg → List ℕ
  | .audit, .two => [6, 6, 5, 5]
  | .audit, .short => [6, 6, 6, 6, 6]
  | _, c => Shares.Witness.blocks c
/-- The rounds of levels. A run of one attempt sends its first level modulo `p` beside the last Mark. -/
def levels : Mode → ℕ | .one => 3 | .several => 4 | .audit => 5

variable {Γ : Profile}
/-- An engine in the shape of the design, with points of bits in a ring of `e` elements and the caps `cap` and `span` on rows and products of an
account. One engine fits all corrupt sets, and only its two sets of holders depend on the set. -/
structure Shaped (e cap span : ℕ) (G : Engine Γ) : Prop where
  sized : G.Sized ∧ G.most = 2 ^ 16 ∧ G.deep = 5
  points : Nat.card G.E = e ∧ 2 ^ G.wide = e
  layouts : ∀ L, G.admits L
  levels : ∀ T mode, G.blocks T mode = blocks mode ∧ G.levels T mode = levels mode
  /-- Slots form groups of `k` in their order, a bundle has the slots of one group, and each slot fills the bundles of its group from the first. -/
  bundles : ∀ c k D h, ∀ y ∈ D, (∀ s, s ∈ G.zone c k D h (G.pos c k D h y).1 ↔ s.val / k = (h y).val / k) ∧
    (G.pos c k D h y).1.val / (Γ.f + 1) * G.width c + (G.pos c k D h y).2 < #{y' ∈ D | h y' = h y}
  /-- Unpacked places fill their bundles from the first. -/
  lines : ∀ c D, ∀ y ∈ D, (G.line c D y).1.val * G.width c + (G.line c D y).2 < #D
  caps : G.cap = cap ∧ G.span = span
  /-- A party gives an account on each list of items with at most `cap` rows and `span` products in each ring. -/
  accounts : ∀ (ρ : Rule) A t (m : G.Mem ρ) j l,
    (∀ c, (m.claim A t j l c).all.length ≤ cap ∧ (m.claim A t j l c).products.length ≤ span) → Capped (m.claim A t j l)
  fits : ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ plus, Engine.Fits { G with corrupt := C, plus := plus }

/-- **An engine in the shape of the design** for each valid profile with the design's test slots, if holders and slots fit the field with `2 ^ m`
elements. -/
theorem shaped_met (V : Γ.Valid) (slots : Γ.σ = design) (m cap span : ℕ) (deg : m ∣ 8) (fit : Γ.N + (Γ.f + 1) ≤ 2 ^ m) :
    ∃ G : Engine Γ, Shaped (2 ^ m) cap span G := by
  let X : Recipe Γ := { m, deg, fit, most := 2 ^ 16, deep := 5, cap, span, blocks, levels }
  have good : X.Good := fun mode c hc => by
    rw [slots]
    dsimp only [X]
    cases c
    · rw [products_two]; cases mode <;> decide
    · rw [products_short]; cases mode <;> decide
    · exact absurd rfl hc
  obtain ⟨U, -⟩ := X.fits ∅ V good (by simp)
  exact ⟨X.engine ∅ U, ⟨X.sized _ _ le_rfl, rfl, rfl⟩, ⟨SlotRuns.Witness.card_bits deg, rfl⟩, fun _ => trivial, fun _ _ => ⟨rfl, rfl⟩,
    fun c k D h y hy => ⟨mem_zone _ k (SlotRuns.Witness.le_room X.most Γ.σ c) D h y, X.pos_lt _ _ c k D h y hy⟩,
    X.line_lt _ _, ⟨rfl, rfl⟩, fun _ => X.capped _ _,
    fun C h => X.fits C V good h⟩
/-- **Among 4, 7, 13 and 25 holders** at the design's test slots the profile is valid and has such an engine, with points of bits in a field of
16 elements among 4 and 7 holders and of 256 among 13 and 25. -/
theorem rows_met (cap span : ℕ) : ∀ y ∈ [(1, 4, 16), (2, 7, 16), (4, 13, 256), (8, 25, 256)],
    (holders y.1).Valid ∧ (holders y.1).N = y.2.1 ∧ (holders y.1).σ = design ∧ ∃ G : Engine (holders y.1), Shaped y.2.2 cap span G := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  exacts [⟨holders_valid (by decide), rfl, rfl, shaped_met (holders_valid (by decide)) rfl 4 cap span (by decide) (by decide)⟩,
    ⟨holders_valid (by decide), rfl, rfl, shaped_met (holders_valid (by decide)) rfl 4 cap span (by decide) (by decide)⟩,
    ⟨holders_valid (by decide), rfl, rfl, shaped_met (holders_valid (by decide)) rfl 8 cap span (by decide) (by decide)⟩,
    ⟨holders_valid (by decide), rfl, rfl, shaped_met (holders_valid (by decide)) rfl 8 cap span (by decide) (by decide)⟩]
end ExactSeeds.Robust.Witness
