import ExactSeeds.SlotRuns.Witness.EngineSpread
import ExactSeeds.Shares.Witness.Engine
/-! # Engines for the rows of Tables 3 and 4

The columns of Tables 3 and 4 of `proofs/exact-on-slots.md` have valid profiles, and engines with their slots, points of bits, keys for
covers, packed places, panels and levels. So the premises of the claims on runs can be met at these sizes. The schedule for several
attempts on a run of one attempt is not among them. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Shares.Witness (panel panel_subset card_panel by_panels_valid)

variable {Γ : Profile}
/-- An engine in the shape of the design, on `κ` slots and with points of bits in a ring of `e` elements. It has short or whole verdicts. It
admits all layouts, with four levels modulo `p` and three on bits, or the spread layouts only, with a level less in each ring and a round less.
Panels have `f + 1` members. One engine fits all corrupt sets, and only `C⁺` depends on the set. -/
structure Shaped (κ e : ℕ) (brief spread : Bool) (G : Engine Γ) : Prop where
  sized : G.Sized ∧ G.most = 2 ^ 16 ∧ G.deep = 4
  slots : G.kappa = κ
  points : Nat.card G.E = e ∧ 2 ^ G.wide = e
  verdicts : ∀ c, Fintype.card (G.Vd c) = c.size ^ kept brief c
  layouts : ∀ L, G.admits L ↔ (spread → Spread Γ.σ L)
  /-- Some layout has products of both rings in each slot. -/
  busy : κ ≤ 26 → ∃ L, G.admits L ∧ ∀ t c, c ≠ .long → L.Busy Γ.σ c t
  levels : ∀ one, (G.blocks one .short).length = (if spread then 3 else 4) ∧ (G.blocks one .two).length = (if spread then 2 else 3) ∧
    G.levels one + (if one then 1 else 0) = if spread then 3 else 4
  panels : ∀ O, #O = Γ.T → (∀ k, #(G.lows O k) = Γ.f + 1) ∧ (∀ D k, #(G.bands O D k) = Γ.f + 1) ∧ ∀ i, #(G.releases O i) = Γ.f + 1
  /-- Each slot fills its bundles from the first. -/
  bundles : ∀ c D h, ∀ y ∈ D, (G.pos c D h y).1.val * G.width c + (G.pos c D h y).2 < #{y' ∈ D | h y' = h y}
  fits : ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ U, ({ G with plus := U } : Engine Γ).Fits C (least brief)

/-- **An engine for each shape.** Let holders and slots fit the field with `2 ^ m` elements, and let spread layouts have four or more slots. With
`pack`, Fetch is packed, and so is Top after a round of approval, under the keys of `g` groups. With `lever` too, Low and Release are packed. -/
theorem shaped_met (V : Γ.Valid) (slots : Γ.σ = design) (κ m g : ℕ) (pack lever direct brief spread : Bool) (one : 0 < κ) (deg : m ∣ 8)
    (fit : Γ.N + κ ≤ 2 ^ m) (four : spread → 4 ≤ κ)
    (sizes : pack → Γ.T = Γ.M ∧ 2 * Γ.f + κ ≤ Γ.M ∧ κ ≤ Γ.f + 1 ∧ 0 < g ∧ Γ.f + g * (κ - 1) < Γ.M)
    (opens : Γ.late → ∀ O k, ∀ S ⊆ O, (if pack ∧ lever then Γ.M < #S + κ else panel (Γ.f + 1) O k.val ⊆ S) → Γ.Opens O k S) :
    ∃ G : Engine Γ, Shaped κ (2 ^ m) brief spread G ∧ G.family = groups Γ.N g κ ∧ G.direct = direct ∧
      ∀ c x, G.packs c x ↔ pack ∧ Packable Γ c x ∧ (c = .long → lever) := by
  have turn : spread → Spread Γ.σ (turns one) := fun h => spread_of_turns (four h) _ 0 0 (fun _ _ => rfl) fun _ _ => rfl
  let X : Recipe Γ :=
    { κ, m, one, deg, fit, brief, direct, w := Shares.Witness.byPairs _, admits := fun L => spread → Spread Γ.σ L
      laid := ⟨⟨turns one, turn⟩⟩, blocks := if spread then fewer else Shares.Witness.blocks
      levels := fun one => (if spread then 3 else 4) - if one then 1 else 0
      packs := fun c x => pack ∧ Packable Γ c x ∧ (c = .long → lever), family := groups Γ.N g κ
      lows := fun O k => panel (Γ.f + 1) O k }
  have online := V.online
  have size {O : Finset (Fin Γ.N)} (h : #O = Γ.T) (k) : #(panel (Γ.f + 1) O k) = Γ.f + 1 := card_panel (by omega) k
  have good : X.Good := by
    refine ⟨fun _ one c hc => ?_, fun _ c hc L t h => ?_, fun O k hO => ⟨⟨panel_subset _ _ _, (size hO k).ge⟩, fun late S sub h => ?_⟩,
      fun c x h => ⟨?_, h.2.1⟩⟩
    · cases spread <;> cases c <;> cases one <;> simp_all [X, Shares.Witness.blocks, fewer]
    · rw [slots]
      cases spread
      exacts [entries_le L t c hc, entries_fewer (slots ▸ h rfl) t c hc]
    · refine opens late O k S sub ?_
      simpa [X, Packable] using h
    · obtain ⟨a, b, c, d, e⟩ := sizes h.1
      exact ⟨⟨a, b, c⟩, groups_card, fun A hA => groups_anchor d A (by show g * (κ - 1) < _; omega)⟩
  obtain ⟨U, -⟩ := X.fits V good ∅ (by simp)
  refine ⟨X.engine U, ⟨⟨X.sized U, rfl, rfl⟩, X.kappa_eq U, ⟨card_bits deg, rfl⟩, X.card_Vd U, fun _ => Iff.rfl,
    fun few => ⟨turns one, turn, fun t c hc => slots ▸ turns_busy one few t c hc⟩, fun one => ?_,
    fun O h => ⟨fun _ => size h _, fun _ _ => size h _, fun _ => size h _⟩, X.pos_lt U, X.fits V good⟩, rfl, rfl, fun _ _ => Iff.rfl⟩
  cases spread <;> cases one <;> exact ⟨rfl, rfl, rfl⟩

/-! ## All preparers online -/

/-- All `M` holders are online, and `f + 1` approve in a round of their own. With the short schedule gates are marked late. A place of Low opens
once its panel of `f + 1` has sent. -/
def panelled (f M : ℕ) (fast : Bool) : Profile :=
  ⟨M, f, M, M, f + 1, design, true, true, fast, true, fast, fun O k S => panel (f + 1) O k.val ⊆ S⟩
theorem panelled_valid {f M : ℕ} {fast : Bool} (room : 2 * f + 1 ≤ M) (many : fast = true → 3 * f + 1 ≤ M) (small : M ≤ 255) :
    (panelled f M fast).Valid :=
  by_panels_valid (counted_valid (κ := 1) room (by omega) le_rfl many small)
/-- The columns of Table 3 with no fold: `f` corrupt among `M` holders, `κ` slots, and points of bits in the field with `2 ^ m` elements. -/
def rows : List (ℕ × ℕ × ℕ × ℕ) := [(1, 4, 2, 4), (2, 7, 3, 4), (3, 10, 4, 4), (4, 13, 5, 8), (8, 25, 9, 8)]
theorem rows_sizes {f M κ m : ℕ} (h : (f, M, κ, m) ∈ rows) :
    0 < κ ∧ m ∣ 8 ∧ M + κ ≤ 2 ^ m ∧ M = 3 * f + 1 ∧ κ = f + 1 ∧ M ≤ 25 := by
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
/-- **The rows with no lever.** In each column, Top and Fetch are packed under the keys of two groups, and panels of `f + 1` send Low, Band and
Release, with whole or short verdicts. -/
theorem rows_plain {f M κ m : ℕ} (h : (f, M, κ, m) ∈ rows) (brief : Bool) : (panelled f M true).Valid ∧
    ∃ G : Engine (panelled f M true), Shaped κ (2 ^ m) brief false G ∧ G.family = groups M 2 κ ∧ G.direct = false ∧
      ∀ c x, G.packs c x ↔ Packable _ c x ∧ c ≠ .long := by
  obtain ⟨a, b, c, d, e, s⟩ := rows_sizes h
  have V : (panelled f M true).Valid := panelled_valid (by omega) (by omega) (by omega)
  obtain ⟨G, x, y, z, p⟩ := shaped_met V rfl κ m 2 true false false brief false a b c nofun
    (fun _ => ⟨rfl, by show 2 * f + κ ≤ M; omega, e.le, two_pos, by show f + 2 * (κ - 1) < M; omega⟩)
    fun _ _ _ _ _ k => by rwa [if_neg (by simp)] at k
  exact ⟨V, G, x, y, z, fun c x => by simp [p]⟩
/-- **The rows with Low and Release packed.** In each column, Top, Fetch, Low and Release are packed under the keys of two groups, Low reads `x`
as a wire, and panels of `f + 1` send Band, with whole or short verdicts. -/
theorem rows_met {f M κ m : ℕ} (h : (f, M, κ, m) ∈ rows) (brief : Bool) : (counted f M κ true).Valid ∧
    ∃ G : Engine (counted f M κ true), Shaped κ (2 ^ m) brief false G ∧ G.family = groups M 2 κ ∧ G.direct = true ∧
      ∀ c x, G.packs c x ↔ Packable _ c x := by
  obtain ⟨a, b, c, d, e, s⟩ := rows_sizes h
  have V : (counted f M κ true).Valid := counted_valid (by omega) e.le a (by omega) (by omega)
  obtain ⟨G, x, y, z, p⟩ := shaped_met V rfl κ m 2 true true true brief false a b c nofun
    (fun _ => ⟨rfl, by show 2 * f + κ ≤ M; omega, e.le, two_pos, by show f + 2 * (κ - 1) < M; omega⟩)
    fun _ _ _ _ _ k => .inr (by rwa [if_pos (by simp)] at k)
  exact ⟨V, G, x, y, z, fun c x => by simp [p]⟩
/-- Eight corrupt among 21 holders, all online. Check 1 folds, and gates are marked at Verdict. -/
abbrev twentyOne : Profile := panelled 8 21 false
/-- **The column that folds.** On five slots, Top and Fetch are packed under the keys of three groups. With `lever`, so are Low and Release. With
spread layouts, three levels modulo `p` and two on bits serve. No valid profile with these numbers has the short schedule. -/
theorem folding_met (lever brief spread : Bool) : twentyOne.Valid ∧
    (∃ G : Engine twentyOne, Shaped 5 256 brief spread G ∧ G.family = groups 21 3 5 ∧ G.direct = lever ∧
      ∀ c x, G.packs c x ↔ Packable _ c x ∧ (c = .long → lever)) ∧
    ∀ Γ : Profile, Γ.Valid → Γ.f = 8 → Γ.T = 21 → Γ.fast = false := by
  have V : twentyOne.Valid := panelled_valid (by decide) nofun (by decide)
  refine ⟨V, ?_, fun Γ v a b => by_contra fun h => by have := v.fast (by simpa using h); omega⟩
  obtain ⟨G, x, y, z, p⟩ := shaped_met V rfl 5 8 3 true lever lever brief spread (by decide) dvd_rfl (by decide) (fun _ => by decide)
    (fun _ => by decide) nofun
  exact ⟨G, x, y, z, fun c x => by simp [p]⟩

/-! ## Any `2f + 1` online -/

/-- All `M` holders prepare, and any `2f + 1` of them are online, with no round of approval. Check 1 folds. -/
def anyOnline (f M : ℕ) : Profile := ⟨M, f, M, 2 * f + 1, f + 1, design, false, true, false, false, false, fun O _ S => O ⊆ S⟩
theorem anyOnline_valid {f M : ℕ} (room : 2 * f + 1 ≤ M) (few : M ≤ 3 * f + 1) (small : M ≤ 255) : (anyOnline f M).Valid :=
  ⟨⟨le_rfl, room, le_rfl⟩, ⟨le_rfl, by show f + 1 ≤ 2 * f + 1; omega⟩, .inr (by show M + f < 2 * (2 * f + 1); omega), nofun, nofun, nofun,
    fun _ _ => ⟨Subset.rfl, fun _ _ _ _ c a b => lt_of_lt_of_le (by rw [c]; show f < 2 * f + 1; omega) (card_le_card (subset_inter a b))⟩, small⟩
/-- **The columns of Table 4 with slots.** Nothing is packed, and panels of `f + 1` send Low, Band and Release. From four slots on, spread layouts
need a level less. -/
theorem online_met {f M κ m : ℕ} (h : (f, M, κ, m) ∈ (8, 21, 5, 8) :: rows) (brief spread : Bool) (four : spread → 4 ≤ κ) :
    (anyOnline f M).Valid ∧ ∃ G : Engine (anyOnline f M), Shaped κ (2 ^ m) brief spread G ∧ G.direct = false ∧ ∀ c x, ¬ G.packs c x := by
  have ⟨a, b, c, d, e, s⟩ : 0 < κ ∧ m ∣ 8 ∧ M + κ ≤ 2 ^ m ∧ 2 * f + 1 ≤ M ∧ M ≤ 3 * f + 1 ∧ M ≤ 25 := by
    rcases List.mem_cons.1 h with ⟨⟨⟩⟩ | h
    · decide
    · have := rows_sizes h
      exact ⟨this.1, this.2.1, by omega⟩
  have V : (anyOnline f M).Valid := anyOnline_valid d e (by omega)
  obtain ⟨G, x, -, y, z⟩ := shaped_met V rfl κ m 1 false false false brief spread a b c four nofun nofun
  exact ⟨V, G, x, y, fun c p => by simp [z]⟩
/-- Eight corrupt among 25 holders, and any 17 online. -/
abbrev seventeen : Profile := anyOnline 8 25
/-- **Seventeen of 25 online,** on nine slots with nothing packed. With spread layouts, three levels modulo `p` and two on bits serve. -/
theorem seventeen_met (brief spread : Bool) : seventeen.Valid ∧ seventeen.T = 17 ∧
    ∃ G : Engine seventeen, Shaped 9 256 brief spread G ∧ G.direct = false ∧ ∀ c x, ¬ G.packs c x :=
  let h := online_met (f := 8) (M := 25) (κ := 9) (m := 8) (by decide) brief spread fun _ => by decide
  ⟨h.1, rfl, h.2⟩
end ExactSeeds.SlotRuns.Witness
