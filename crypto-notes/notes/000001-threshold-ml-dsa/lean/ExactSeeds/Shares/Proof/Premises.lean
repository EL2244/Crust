import ExactSeeds.Shares.Statement.Completes
import SeedEngine.Witness.ProgramRings
import SeedEngine.Proof.CheckRing
/-! An engine at the design's sizes, with weights by pairs and the levels of Table 2. -/
noncomputable section
namespace ExactSeeds.Shares.Proof
open Classical Finset Function Common
open SeedEngine (Points Sets Nodes residues)
open SeedEngine.Witness

namespace Met
instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
theorem exists_pts (N : ℕ) (K : Type) [Field K] [Finite K] (h : N < Nat.card K) : ∃ π : Points (Fin N) K, π.Slot 0 := by
  have := Fintype.ofFinite K
  obtain ⟨e⟩ : Nonempty (Fin N ↪ Kˣ) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_units, ← Nat.card_eq_fintype_card]; omega)
  refine ⟨⟨fun j => e j, fun j l hne => ?_⟩, fun j => ?_⟩
  · exact IsUnit.mk0 _ (sub_ne_zero.2 fun h => hne (e.injective (Units.ext h)))
  · simp
@[reducible] def KK : Rg → Type | .two => FieldK | .short => GaloisField 1021 26 | .long => FieldF
instance : ∀ c, Field (KK c) | .two | .short | .long => inferInstance
instance : ∀ c, Finite (KK c) | .two | .short | .long => inferInstance
instance (c : Rg) : Fintype (KK c) := Fintype.ofFinite _
theorem card_two : Fintype.card (KK .two) = 2 ^ 256 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 256 (by norm_num))
theorem card_short : Fintype.card (KK .short) = 1021 ^ 26 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 1021 26 (by norm_num))
theorem card_long : Fintype.card (KK .long) = q ^ 11 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card q 11 (by norm_num))
theorem res (c : Rg) : residues (KK c) = Fintype.card (KK c) :=
  (residues_of_onto (.id _) surjective_id).trans Nat.card_eq_fintype_card
theorem least (c : Rg) : q ^ 11 ≤ Fintype.card (KK c) := by
  cases c
  · rw [card_two]; norm_num [q]
  · rw [card_short]; norm_num [q]
  · rw [card_long]
@[reducible] def AA (σ : Slots) : Rg → Type | .short => Seat σ | .two => Place σ .two | .long => Place σ .long
instance (σ : Slots) : ∀ c, Fintype (AA σ c) | .two | .short | .long => inferInstance
theorem height_le (P : Part) : P.height ≤ 24 := by cases P <;> decide
def pair (σ : Slots) : ∀ c, Place σ c ↪ AA σ c × Fin 25
  | .two => ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩
  | .long => ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩
  | .short => ⟨fun | .fetch s h => (s, ⟨h + 1, by have := height_le s.1; omega⟩) | .shift s => (s, 0), by
      rintro (⟨s, h⟩ | s) (⟨s', h'⟩ | s') e <;> simp only [Prod.mk.injEq, Fin.ext_iff] at e
      · obtain ⟨rfl, e⟩ := e
        congr 1; exact Fin.ext (by omega)
      · simp at e
      · simp at e
      · rw [e.1]⟩
theorem sum_part (g : Part → ℕ) : ∑ P, g P = g .low + g .kept + g .fresh := by
  show ∑ P ∈ ({.low, .kept, .fresh} : Finset Part), g P = _
  simp [add_assoc]
theorem counts : design.count .low = 26 ∧ design.count .kept = 17 ∧ design.count .fresh = 15 := ⟨rfl, rfl, rfl⟩
theorem card_two' : Fintype.card (Option (Product design .two)) = 175 := by
  rw [Fintype.card_option]
  show Fintype.card (Seat design × Fin 3) + 1 = _
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, sum_part, counts]
theorem card_short' : Fintype.card (Option (Product design .short)) = 1401 := by
  rw [Fintype.card_option]
  show Fintype.card (((P : Part) × Fin P.width) ⊕ ((s : Seat design) × Fin s.1.height)) + 1 = _
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, sum_const, card_univ, sum_part, counts, smul_eq_mul]
  rfl
end Met
open Met
theorem met (Γ : Profile) (C : Finset (Fin Γ.N)) (v : Γ.Valid) (hC : #C ≤ Γ.f) (hσ : Γ.σ = design) :
    ∃ G : Engine Γ, G.Fits C (q ^ 11) ∧ G.Sized ∧ G.most = 2 ^ 16 ∧ Nat.card G.E = 256 ∧ G.deep = 4 ∧ G.levels true = 3 ∧
      ∀ one, (G.blocks one .short).length = 4 ∧ (G.blocks one .two).length = 3 := by
  have hN := v.small
  have hT := v.online
  obtain ⟨U, hU, -, hf⟩ := exists_subsuperset_card_eq (subset_univ C) hC (n := Γ.f) (by simp; omega)
  obtain ⟨πE, zE⟩ := exists_pts Γ.N FieldE (by rw [GaloisField.card 2 8 (by norm_num)]; omega)
  obtain ⟨πP, zP⟩ := exists_pts Γ.N Fp (by rw [Nat.card_zmod]; omega)
  obtain ⟨πQ, zQ⟩ := exists_pts Γ.N Fq (by rw [Nat.card_zmod]; unfold q; omega)
  have nodes (c : Rg) := exists_nodes (KK c) (by rw [res]; exact le_trans (by norm_num [q]) (least c))
  let G : Engine Γ :=
    { plus := ⟨U, hf⟩, E := FieldE, bit := ZMod.castHom (dvd_refl 2) FieldE, prE := Sizes.prE, ptsE := πE, ptsP := πP, ptsQ := πQ
      K := KK, embE := intoK, embP := algebraMap _ _, embQ := algebraMap _ _, node := fun c => (nodes c).choose
      Dg := Fin 512 → Bool, Mac := Fin 256 → ZMod 2, most := 2 ^ 16, deep := 4
      Wt := fun c => (AA Γ.σ c → KK c) × (Fin 25 → KK c)
      weight := fun c w x => w.1 (pair Γ.σ c x).1 * w.2 (pair Γ.σ c x).2
      left := fun w s => w.1 s
      right := fun w P h => w.2 ⟨h + 1, by have := height_le P; omega⟩
      blocks := fun _ c => if c = .short then [8, 8, 8, 8] else [8, 8, 8]
      levels := fun one => if one then 3 else 4
      lay := fun _ c t => Fintype.equivFin _ t
      tops := fun O S _ => if Γ.fixed then S else O
      lows := fun O _ => O, bands := fun O _ _ => O, releases := fun O _ => O }
  have panel (O : Finset (Fin Γ.N)) (h : #O = Γ.T) : G.Panel O O := ⟨Subset.rfl, by omega⟩
  refine ⟨G, ⟨v, ⟨?_, ?_, fun c => (nodes c).choose_spec.1, ?_, fun _ _ _ _ => rfl, ?_, ?_, ?_, fun O _ _ h => panel O h, fun O _ h => panel O h⟩,
    hU, by norm_num [q], least⟩, ⟨card_two.ge, card_short, card_long, by simp [G], by simp [G], le_rfl⟩, rfl,
    GaloisField.card 2 8 (by norm_num), rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro x
    show Sizes.prE (ZMod.castHom (dvd_refl 2) FieldE x) = x
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl
    · rw [map_zero, map_zero]
    · rw [map_one, Sizes.prE_one]
  · intro c; cases c
    exacts [zE, zP, zQ]
  · intro _ _ c d hd _
    have inj : Injective fun y : c.V => G.emb c (G.up c y) := by
      cases c
      · exact ((G.emb .two).comp (G.up .two)).injective
      · exact ((G.emb .short).comp (G.up .short)).injective
      · exact ((G.emb .long).comp (G.up .long)).injective
    have := (SeedEngine.Proof.weights (KK c) (AA Γ.σ c) (Fin 25) (Place Γ.σ c) (fun x => G.emb c (G.up c (d x)))
      (fun h => hd (funext fun x => inj (by simpa using congrFun h x)))).1 (pair Γ.σ c)
    rw [res] at this
    convert this
  · intro _ one c hc
    refine ⟨?_, ?_, ?_, ?_, fun a b h => (Fintype.equivFin _).injective (Fin.ext h), fun t => ?_⟩
    · cases c <;> simp [G]
    · cases c <;> simp [G]
    · cases c <;> simp [G]
    · cases c <;> cases one <;> simp [G]
    · have := (Fintype.equivFin _ t).2
      have h2 := card_two'; have hs := card_short'
      rw [← hσ] at h2 hs
      cases c
      · exact lt_of_lt_of_le this (by rw [h2]; simp [G])
      · exact lt_of_lt_of_le this (by rw [hs]; simp [G])
      · exact absurd rfl hc
  · intro O S k hS hO hs
    have := v.approvers
    refine ⟨?_, fun _ => Subset.rfl⟩
    show G.Panel O (if Γ.fixed then S else O)
    split
    · exact ⟨hS, by omega⟩
    · exact panel O hO
  · intro O k hO
    exact ⟨panel O hO, fun _ S h h' => Subset.antisymm h' h ▸ (v.opens O k).1⟩
theorem valid_plus {Γ : Profile} (G : Engine Γ) (h : G.Valid) (U : Sets (Fin Γ.N) Γ.f) : ({ G with plus := U } : Engine Γ).Valid :=
  ⟨h.bits, fun c => by cases c; exacts [h.zero .two, h.zero .short, h.zero .long], h.nodes,
    fun s k c d hd hc => by cases c; exacts [h.weights s k .two d hd hc, h.weights s k .short d hd hc, h.weights s k .long d hd hc],
    h.joined, h.folds, h.tops, h.lows, h.bands, h.releases⟩
theorem premisesMet : PremisesMet := fun Γ v hσ => by
  obtain ⟨G, hF, hS, h₁, h₂, h₃, h₄, h₅⟩ := met Γ ∅ v (by simp) hσ
  refine ⟨G, hS, h₁, h₂, h₃, h₄, h₅, fun C hC => ?_⟩
  have hT := v.online
  obtain ⟨U, hU, -, hf⟩ := exists_subsuperset_card_eq (subset_univ C) hC (n := Γ.f) (by simp; omega)
  exact ⟨⟨U, hf⟩, v, valid_plus G hF.engine _, hU, hF.size⟩
theorem nodeFigure : NodeFigure := fun Γ G z d => by
  have h2 : (2 : ℝ) ^ 256 ≤ Fintype.card (G.K .two) := by exact_mod_cast z.two
  have hd : (G.deep : ℝ) ≤ 4 := by exact_mod_cast d
  unfold Engine.nodeChance
  rw [z.short]
  calc _ ≤ 4 * (15 / 2 ^ 256 + 15 / ((1021 ^ 26 : ℕ) : ℝ)) := by gcongr
    _ < _ := by norm_num
end ExactSeeds.Shares.Proof
