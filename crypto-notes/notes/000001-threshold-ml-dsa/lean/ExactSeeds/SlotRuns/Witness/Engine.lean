import ExactSeeds.SlotRuns.Witness.EngineRings
import ExactSeeds.SlotRuns.Statement.Completes
/-! # Engines on slots at the sizes of the design

One engine is written out for all choices of slots, points of bits, verdicts, layouts, levels, packed places, keys for covers and senders
of Low. It meets the rules of the statement if these choices meet theirs, and it does not depend on the corrupt set but for `C⁺`. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Sets)
open SeedEngine.Witness
open Shares.Witness (K node exists_node card_K panel panel_subset card_panel Weighing)

/-- The choices that a profile leaves open: `κ` slots, points of bits in the field with `2 ^ m` elements, short or whole verdicts,
weights, the rule for layouts, block counts and rounds of levels, packed places, keys for covers, and the senders of Low. -/
structure Recipe (Γ : Profile) where
  (κ m : ℕ) (one : 0 < κ) (deg : m ∣ 8) (fit : Γ.N + κ ≤ 2 ^ m)
  (brief direct : Bool) (w : Weighing Γ.σ)
  (admits : Layout (Fin κ) → Prop) (laid : Nonempty (Subtype admits))
  (blocks : Rg → List ℕ) (levels : Bool → ℕ)
  (packs : ∀ c, Place Γ.σ c → Prop) (family : Finset (Finset (Fin Γ.N)))
  lows : Finset (Fin Γ.N) → Fin (6 * 256) → Finset (Fin Γ.N)

variable {Γ : Profile} (X : Recipe Γ) (plus : Sets (Fin Γ.N) Γ.f)
/-- The engine with these choices. Modulo a prime, holder `j` stands at `j + 1` and slot `s` at `-s`, counted from 0. Each slot fills
its vectors of check 1 and its bundles from the first position. After a round of approval, panels of `f + 1` send the places of Top that
are not packed. The panels of Band follow each other over the places in doubt. -/
def Recipe.engine : Engine Γ where
  plus := plus
  E := GaloisField 2 X.m
  bit := algebraMap _ _
  prE := coord X.m 0
  ptsE := (spotsE X.deg X.one X.fit).points
  ptsP := (primeSpots (Shares.Rg.size .short) _ _ ((fit_le X.deg X.fit).trans (by decide))).points
  ptsQ := (primeSpots (Shares.Rg.size .long) _ _ ((fit_le X.deg X.fit).trans (by decide))).points
  Sl := Fin X.κ
  base := ⟨0, X.one⟩
  slotsE := Spots.slots _
  slotsP := Spots.slots _
  slotsQ := Spots.slots _
  K := K
  embE := intoBits X.deg
  embP := algebraMap (Shares.Rg.V .short) _
  embQ := algebraMap (Shares.Rg.V .long) _
  node := node
  Vd c := Fin (kept X.brief c) → c.V
  cut := cut X.brief
  Dg := Fin 512 → ZMod 2
  Mac := Fin 256 → ZMod 2
  most := 2 ^ 16
  deep := 4
  room := room (2 ^ 16) Γ.σ
  Wt := X.w.Wt
  wt := X.w.wt
  wt' := X.w.wt'
  weight := X.w.weight
  left := X.w.left
  right := X.w.right
  admits := X.admits
  laid := X.laid
  direct := X.direct
  blocks _ := X.blocks
  levels := X.levels
  lay _ L c t := rank (entries Γ.σ L c t)
  tops O S k := if Γ.approval then panel (Γ.f + 1) O k else if Γ.fixed then S else O
  lows := X.lows
  bands O D k := panel (Γ.f + 1) O #{i ∈ D | i < k}
  releases O i := panel (Γ.f + 1) O i
  packs := X.packs
  family := X.family
  wide := X.m
  θ b := (powers X.m).gen ^ b
  coordE := coord X.m
  pos c := fill (if c = .two then X.m else 1) (le_room (2 ^ 16) Γ.σ c)

/-- What packed places ask of the profile and of the keys for covers. -/
structure Recipe.Spare : Prop where
  sizes : Γ.T = Γ.M ∧ 2 * Γ.f + X.κ ≤ Γ.M ∧ X.κ ≤ Γ.f + 1
  keys : ∀ B ∈ X.family, #B = X.κ + 1
  anchors : ∀ A : Finset (Fin Γ.N), Γ.M ≤ #A + Γ.f → ∃ O ⊆ A, #O = X.κ ∧ ∀ j ∉ O, insert j O ∈ X.family
/-- The rules on the choices. -/
structure Recipe.Good : Prop where
  blocks : Γ.fast = false → ∀ one c, c ≠ .long → X.blocks c ≠ [] ∧ (∀ b ∈ X.blocks c, 1 ≤ b ∧ b ≤ 8) ∧ (X.blocks c).length ≤ 4 ∧
    (X.blocks c).length ≤ X.levels one + (if one ∧ c = .short then 1 else 0)
  entries : Γ.fast = false → ∀ c, c ≠ .long → ∀ L t, X.admits L → #(entries Γ.σ L c t) ≤ (X.blocks c).prod
  lows : ∀ O k, #O = Γ.T → (X.lows O k ⊆ O ∧ Γ.f < #(X.lows O k)) ∧ (Γ.late = true → ∀ S ⊆ O,
    (if X.packs .long (.low k) then Γ.M < #S + X.κ else X.lows O k ⊆ S) → Γ.Opens O k S)
  packs : ∀ c x, X.packs c x → X.Spare ∧ Packable Γ c x

namespace Recipe
theorem kappa_eq : (X.engine plus).kappa = X.κ := Fintype.card_fin _
theorem width_eq (c : Rg) : (X.engine plus).width c = if c = .two then X.m else 1 := by cases c <;> rfl
theorem m_pos : 0 < X.m := Nat.pos_of_dvd_of_pos X.deg (by decide)
theorem spare (h : X.Spare) : (X.engine plus).Spare := by
  refine ⟨h.sizes.1, ?_, ?_, ?_, ?_⟩ <;> rw [kappa_eq]
  exacts [h.sizes.2.1, h.sizes.2.2, h.keys, h.anchors]
theorem panel_met (V : Γ.Valid) {O : Finset (Fin Γ.N)} (h : #O = Γ.T) (k : ℕ) : (X.engine plus).Panel O (panel (Γ.f + 1) O k) :=
  ⟨panel_subset _ _ _, (card_panel (by have := V.online; omega) k).ge⟩
/-- The engine meets the rules of the statement. -/
theorem valid (V : Γ.Valid) (h : X.Good) : (X.engine plus).Valid where
  bits v := (congrArg (coord X.m 0) (by rw [pow_zero, one_mul]; rfl)).trans (coord_pow X.deg X.m_pos X.m_pos v)
  nodes c := (exists_node c).choose_spec
  cut := cut_onto X.brief
  weights _ _ c d ne _ := by
    have e (v : c.V) : (X.engine plus).emb c ((X.engine plus).up c v) = algebraMap c.V (K c) v :=
      RingHom.congr_fun (RingHom.ext_zmod (((X.engine plus).emb c).comp _) _) v
    simp only [e]
    exact X.w.sound c d ne
  joined _ := X.w.joined
  folds slow one c hc :=
    let ⟨a, b, d, e⟩ := h.blocks slow one c hc
    ⟨a, b, d, e, fun L t => ⟨fun _ x _ y => rank_inj (mem_entries.2 x) (mem_entries.2 y),
      fun _ x => (rank_lt (mem_entries.2 x)).trans_le (h.entries slow c hc L.1 t L.2)⟩⟩
  tops O S k sub hO hS := by
    have := V.approvers
    have := V.online
    refine ⟨?_, fun no => by simp [engine, no]⟩
    change Engine.Panel _ O (if Γ.approval then _ else if Γ.fixed then S else O)
    split_ifs
    exacts [X.panel_met plus V hO k, ⟨sub, by omega⟩, ⟨Subset.rfl, by omega⟩]
  lows O k hO := by rw [kappa_eq]; exact h.lows O k hO
  bands _ _ _ hO := X.panel_met plus V hO _
  releases _ _ hO := X.panel_met plus V hO _
  packs c x hx := ⟨X.spare plus (h.packs c x hx).1, (h.packs c x hx).2⟩
  coords _ hb _ hb' := coord_pow X.deg hb hb'
  pos c D g y hy := by
    rw [width_eq]
    exact ⟨Nat.mod_lt _ (by have := X.m_pos; split_ifs <;> omega), fun _ hy' => fill_inj _ (le_room (2 ^ 16) Γ.σ c) D g hy hy'⟩
/-- It has the sizes of the design. -/
theorem sized : (X.engine plus).Sized where
  two := (card_K .two).ge
  short := card_K .short
  long := card_K .long
  digest := by change Fintype.card (Fin 512 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  mac := by change Fintype.card (Fin 256 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  most := le_rfl
theorem card_Vd (c : Rg) : Fintype.card ((X.engine plus).Vd c) = c.size ^ kept X.brief c := card_kept ..
/-- It fits each set of at most `f` corrupt holders, for a suitable `C⁺`. -/
theorem fits (V : Γ.Valid) (h : X.Good) (C : Finset (Fin Γ.N)) (few : #C ≤ Γ.f) : ∃ U, (X.engine U).Fits C (least X.brief) := by
  have := V.online
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq few (by rw [Fintype.card_fin]; omega)
  refine ⟨⟨U, card⟩, V, X.valid _ V h, sub, ?_, fun c => ?_⟩
  · cases X.brief <;> norm_num [least]
  · rw [card_Vd]; cases X.brief <;> cases c <;> norm_num [least, kept]
/-- Each slot fills its bundles from the first. -/
theorem pos_lt (c D g) : ∀ y ∈ D, ((X.engine plus).pos c D g y).1.val * (X.engine plus).width c + ((X.engine plus).pos c D g y).2 <
    #{y' ∈ D | g y' = g y} := fun y hy => by
  rw [width_eq]
  refine (fill_lt _ (le_room (2 ^ 16) Γ.σ c) D g hy).trans_eq (congrArg card ?_)
  exact filter_congr_decidable ..
end Recipe

/-! ## All layouts, and all sets of keys -/

/-- Three levels on bits and four modulo `p` hold all products of the design and `x₀`, so they serve each layout. -/
theorem entries_le {S : Type} (L : Layout S) (t : S) : ∀ c, c ≠ .long → #(entries design L c t) ≤ (Shares.Witness.blocks c).prod
  | .two, _ => (card_le_univ _).trans (by rw [Fintype.card_option, Shares.Witness.products_two]; decide)
  | .short, _ => (card_le_univ _).trans (by rw [Fintype.card_option, Shares.Witness.products_short]; decide)
  | .long, h => absurd rfl h
/-- The layout that reads all wires in one slot. -/
def Layout.flat {S : Type} (t : S) : Layout S :=
  ⟨fun _ _ => t, fun _ _ => t, fun _ _ => t, fun _ _ => t, fun _ _ => t, fun _ => t, fun _ => t, fun _ => t⟩
/-- If each set of `κ + 1` holders has a key, each set of `κ` holders is an anchor. -/
theorem spare_of_all (sizes : Γ.T = Γ.M ∧ 2 * Γ.f + X.κ ≤ Γ.M ∧ X.κ ≤ Γ.f + 1) (all : X.family = powersetCard (X.κ + 1) univ) : X.Spare := by
  refine ⟨sizes, fun B hB => (mem_powersetCard.1 (all ▸ hB)).2, fun A hA => ?_⟩
  obtain ⟨O, s, c⟩ := exists_subset_card_eq (s := A) (n := X.κ) (by omega)
  exact ⟨O, s, c, fun j n => all ▸ mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem n, c]⟩⟩

/-! ## Profiles in which a place of Low opens by count -/

/-- All `M` holders are online, and `f + 1` approve in a round of their own. With the short schedule gates are marked late. A place of Low opens on
`M - κ + 1` senders. -/
def counted (f M κ : ℕ) (fast : Bool) : Profile :=
  ⟨M, f, M, M, f + 1, design, true, true, fast, true, fast, fun O _ S => O ⊆ S ∨ M < #S + κ⟩
theorem counted_valid {f M κ : ℕ} {fast : Bool} (room : 2 * f + κ ≤ M) (few : κ ≤ f + 1) (one : 1 ≤ κ) (many : fast = true → 3 * f + 1 ≤ M)
    (small : M ≤ 255) : (counted f M κ fast).Valid := by
  refine ⟨⟨by show 2 * f + 1 ≤ M; omega, le_rfl, le_rfl⟩, ⟨le_rfl, by show f + 1 ≤ M; omega⟩, Or.inl rfl, many, fun _ => rfl,
    fun h => ⟨rfl, many h⟩, fun O k => ⟨Or.inl subset_rfl, fun P hP P' hP' hO a b => ?_⟩, small⟩
  have hO : #O = M := hO
  have u := card_union_add_card_inter P P'
  have l := card_le_card (union_subset hP hP')
  have a' : M < #P + κ := a.elim (fun h => by have := card_le_card h; omega) id
  have b' : M < #P' + κ := b.elim (fun h => by have := card_le_card h; omega) id
  show f < _
  omega
end ExactSeeds.SlotRuns.Witness
