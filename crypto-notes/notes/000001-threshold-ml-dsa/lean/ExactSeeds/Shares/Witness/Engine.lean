import ExactSeeds.Shares.Witness.EngineWeights
import ExactSeeds.Shares.Statement.Completes
/-! # Engines at the sizes of the design

Each valid profile with the design's slots has an engine that meets all rules and sizes, for each set `C⁺`. Three forms are given: weights by
pairs, weights by groups along a basis, and panels at Low under the late mark of gates. So the premises of the claims on shares can be met
together. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common
open SeedEngine (Sets)

variable {Γ : Profile} (V : Γ.Valid) (plus : Sets (Fin Γ.N) Γ.f) (w : Weighing Γ.σ)
  (lows : Finset (Fin Γ.N) → Fin (6 * 256) → Finset (Fin Γ.N))
/-- The engine with the weights `w` and the senders `lows` of Low. A run of one attempt has three rounds between its last Mark and Open, and
sends its first level modulo `p` beside this Mark. A run of several has four. After a round of approval, panels of `f + 1` send Top. The
panels of Band follow each other over the places in doubt. -/
def engine : Engine Γ where
  plus := plus
  E := E
  bit := algebraMap _ _
  prE := first
  ptsE := ptsE V.small
  ptsP := ptsZ Rg.short.size (V.small.trans_lt (by decide))
  ptsQ := ptsZ Rg.long.size (V.small.trans_lt (by decide))
  K := K
  embE := embE
  embP := algebraMap Rg.short.V _
  embQ := algebraMap Rg.long.V _
  node := node
  Dg := Fin 512 → ZMod 2
  Mac := Fin 256 → ZMod 2
  most := 2 ^ 16
  deep := 4
  Wt := w.Wt
  wt := w.wt
  wt' := w.wt'
  weight := w.weight
  left := w.left
  right := w.right
  blocks _ := blocks
  levels one := if one then 3 else 4
  lay _ := lay Γ.σ
  tops O S k := if Γ.approval then panel (Γ.f + 1) O k else if Γ.fixed then S else O
  lows := lows
  bands O D k := panel (Γ.f + 1) O #{i ∈ D | i < k}
  releases O i := panel (Γ.f + 1) O i

theorem panel_met {O : Finset (Fin Γ.N)} (h : #O = Γ.T) (k : ℕ) : (engine V plus w lows).Panel O (panel (Γ.f + 1) O k) :=
  ⟨panel_subset _ _ _, (card_panel (by have := V.online; omega) k).ge⟩
/-- The engine meets the rules, if the senders of Low meet theirs. -/
theorem engine_valid (slots : Γ.σ = design) (low : ∀ O k, #O = Γ.T → (lows O k ⊆ O ∧ Γ.f < #(lows O k)) ∧
    (Γ.late = true → ∀ S ⊆ O, lows O k ⊆ S → Γ.Opens O k S)) : (engine V plus w lows).Valid where
  bits := first_bit
  zero
    | .two => (exists_ptsE V.small).choose_spec
    | .short => ptsZ_slot Rg.short.size _
    | .long => ptsZ_slot Rg.long.size _
  nodes c := (exists_node c).choose_spec
  weights _ _ c d h _ := by
    have e (v : c.V) : (engine V plus w lows).emb c ((engine V plus w lows).up c v) = algebraMap c.V (K c) v :=
      RingHom.congr_fun (RingHom.ext_zmod (((engine V plus w lows).emb c).comp _) _) v
    simp only [e]
    exact w.sound c d h
  joined _ := w.joined
  folds _ one c h := by
    refine ⟨?_, ?_, ?_, ?_, lay_injective _ c, ?_⟩
    pick_goal 5
    · change ∀ t, lay Γ.σ c t < (blocks c).prod
      rw [slots]; exact lay_lt c h
    all_goals cases c <;> cases one <;> simp_all [engine, blocks]
  tops O S k sub hO hS := by
    have := V.approvers
    have := V.online
    refine ⟨?_, fun no => by simp [engine, no]⟩
    change Engine.Panel _ O (if Γ.approval then _ else if Γ.fixed then S else O)
    split_ifs
    exacts [panel_met V plus w lows hO k, ⟨sub, by omega⟩, ⟨Subset.rfl, by omega⟩]
  lows := low
  bands _ _ _ h := panel_met V plus w lows h _
  releases _ _ h := panel_met V plus w lows h _
/-- It has the sizes of the design. -/
theorem engine_sized : (engine V plus w lows).Sized where
  two := (card_K .two).ge
  short := card_K .short
  long := card_K .long
  digest := by change Fintype.card (Fin 512 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  mac := by change Fintype.card (Fin 256 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  most := le_rfl

/-! ## The three forms -/

/-- An engine in the shape of the design: the rules and sizes, points of bits in a ring of 256 elements, a check field of `2²⁵⁶` elements for
bits, four levels modulo `p` and three on bits, and panels of `f + 1` at Low, Band and Release. -/
structure Shaped (G : Engine Γ) : Prop where
  valid : G.Valid
  sized : G.Sized
  points : Nat.card G.E = 256 ∧ Fintype.card (G.K .two) = 2 ^ 256
  levels : ∀ one, (G.blocks one .short).length = 4 ∧ (G.blocks one .two).length = 3 ∧ G.levels one = if one then 3 else 4
  panels : ∀ O, #O = Γ.T →
    (∀ k, #(G.lows O k) = Γ.f + 1) ∧ (∀ D k, #(G.bands O D k) = Γ.f + 1) ∧ ∀ i, #(G.releases O i) = Γ.f + 1
/-- The engine with panels of `f + 1` at Low. -/
abbrev panelled : Engine Γ := engine V plus w fun O k => panel (Γ.f + 1) O k
theorem panelled_shaped (slots : Γ.σ = design) (opens : Γ.late = true → ∀ O k P, panel (Γ.f + 1) O k.val ⊆ P → Γ.Opens O k P) :
    Shaped (panelled V plus w) where
  valid := engine_valid V plus w _ slots fun O k h => ⟨panel_met V plus w (fun O _ => O) h k, fun l S _ => opens l O k S⟩
  sized := engine_sized ..
  points := ⟨(Nat.card_eq_fintype_card (α := E)).trans card_E, card_K .two⟩
  levels _ := ⟨rfl, rfl, rfl⟩
  panels O h :=
    have le : Γ.f + 1 ≤ #O := by have := V.online; omega
    ⟨fun _ => card_panel le _, fun _ _ => card_panel le _, fun _ => card_panel le _⟩

/-- **Weights by pairs.** With no late mark, the engine whose rows take pairs has the shape of the design. -/
theorem by_pairs (slots : Γ.σ = design) (early : Γ.late = false) : Shaped (panelled V plus (byPairs Γ.σ)) :=
  panelled_shaped V plus _ slots (by simp [early])
/-- **Weights by groups.** So has the engine whose rows join along a basis. -/
theorem by_groups (slots : Γ.σ = design) (early : Γ.late = false) :
    Shaped (panelled V plus (byGroups Γ.σ (slots ▸ design_count))) :=
  panelled_shaped V plus _ slots (by simp [early])
/-- **The late mark.** Let a place of Low open exactly once its panel has sent. The engine then has the shape of the design under either
weights, whether or not gates are marked late. -/
theorem late_mark (slots : Γ.σ = design) (opens : ∀ O k P, Γ.Opens O k P ↔ panel (Γ.f + 1) O k.val ⊆ P) :
    Shaped (panelled V plus w) :=
  panelled_shaped V plus w slots fun _ O k P => (opens O k P).2
include V in
/-- A valid profile stays valid if places of Low open by these panels. -/
theorem by_panels_valid : ({ Γ with Opens := fun O k P => panel (Γ.f + 1) O k.val ⊆ P } : Profile).Valid :=
  { V with
    opens := fun O k => ⟨panel_subset _ _ _, fun _ _ _ _ h a b => lt_of_lt_of_le
      (card_panel (n := Γ.f + 1) (by have := V.online; change #O = Γ.T at h; omega) k).ge (card_le_card (subset_inter a b))⟩ }
/-- Twenty-five online parties, eight of them corrupt, with the short schedule, a round of approval, the late mark of gates, and panels
of nine at Low. -/
def twentyFive : Profile := ⟨25, 8, 25, 25, 9, design, true, true, true, true, true, fun O k P => panel 9 O k.val ⊆ P⟩
theorem twentyFive_valid : twentyFive.Valid :=
  by_panels_valid (Γ := { twentyFive with Opens := fun O _ P => O ⊆ P })
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ => ⟨Subset.rfl, fun _ _ _ _ c a b =>
      lt_of_lt_of_le (by rw [c]; decide) (card_le_card (subset_inter a b))⟩, by decide⟩
/-- This profile has an engine in the shape of the design, for each set `C⁺`. -/
theorem twentyFive_shaped (plus : Sets (Fin 25) 8) : twentyFive.late = true ∧ Shaped (panelled twentyFive_valid plus (byPairs _)) :=
  ⟨rfl, late_mark twentyFive_valid plus _ rfl fun _ _ _ => Iff.rfl⟩

/-! ## The premises of the claims -/

include V in
/-- **The premises can be met** for each valid profile with the design's slots and each set of at most `f` corrupt holders, with `k = q¹¹`.
Here all online parties send Low, which serves under every rule for its opening. -/
theorem fits_met (slots : Γ.σ = design) (C : Finset (Fin Γ.N)) (few : #C ≤ Γ.f) : ∃ G : Engine Γ, G.Fits C (q ^ 11) ∧ G.Sized := by
  have := V.online
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq few (by rw [Fintype.card_fin]; omega)
  refine ⟨engine V ⟨U, card⟩ (byPairs _) fun O _ => O, ⟨V, engine_valid _ _ _ _ slots fun O k h => ⟨⟨Subset.rfl, by omega⟩, ?_⟩,
    sub, by norm_num, least_K⟩, engine_sized ..⟩
  exact fun _ S a b => Subset.antisymm a b ▸ (V.opens O k).1
end ExactSeeds.Shares.Witness
