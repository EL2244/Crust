import Graupel.Generator.Blocks.Statement
import Graupel.Generator.Proof.Plant
/-! The maps agree with their arcs, the three changes of layout are one to one, and an output is an inner product. -/
noncomputable section
namespace Graupel.Generator.Blocks
open Common Classical Function Matrix

theorem arc_of (f : Steps 769 16 ℤ) (g : ZMod 769 → ℤ)
    (h : ∀ c, ∀ i : Fin (f.len c), g (f.first c + (i.val : ℕ)) = f.val c) (y : ZMod 769) : f.at y = g y := by
  obtain ⟨x, rfl⟩ := f.places.surjective y
  rw [Steps.at, f.arc_places, f.places_apply, h]
theorem arcs0_at : ∀ y, arcs0.at y = step0 y := arc_of _ _ (by decide +kernel)
theorem arcs1_at : ∀ y, arcs1.at y = step1 y := arc_of _ _ (by decide +kernel)
theorem arcsQuarter_at : ∀ y, arcsQuarter.at y = quarter y := arc_of _ _ (by decide +kernel)

/-- The maps of all outputs, in the layout of a block, are the maps on pairs. -/
theorem layout_at (u : Fin 8 → Fin 256 → Fin 60 → ZMod 769) :
    layout (fun i a r => (arcs i).at (u i a r)) = fun j t π => stepMaps π (layout u j t π) := by
  funext j t π
  fin_cases π <;> simp [layout, stepMaps, arcs, arcs0_at, arcs1_at, arcsQuarter_at]

/-- The coordinate that step g, seed row b, rotation d and part e meet, for the output at position a. -/
def place (a : Fin 256) (x : Fin 8 × Fin 3 × Fin 16 × Fin 2) : Fin 768 :=
  ⟨256 * x.2.1 + 2 * ((a + (16 * x.1 + x.2.2.1)) % 128) + x.2.2.2, by omega⟩
theorem place_bijective (a : Fin 256) : Bijective (place a) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
  rintro ⟨g, b, d, e⟩ ⟨g', b', d', e'⟩ h
  have h := congrArg Fin.val h
  simp only [place] at h
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> dsimp only <;> omega

theorem streamsOf_apply (v : Fin 8 → Fin 256 → Fin 768 → ZMod 769) (i g : Fin 8) (b : Fin 3) (d : Fin 16) (a : Fin 256) :
    streamsOf v i g ⟨16 * b + d, by omega⟩ (rotate a (16 * g)) =
      (385 * v i a (place a (g, b, d, 0)), 55 * v i a (place a (g, b, d, 1))) := by
  have back : rotate (rotate a (16 * g)) (128 - 16 * g) = a := Fin.ext (by simp only [rotate]; omega)
  simp only [streamsOf, back]
  refine Prod.ext (congrArg (385 * v i a ·) (Fin.ext ?_)) (congrArg (55 * v i a ·) (Fin.ext ?_)) <;>
    simp only [place, rotate, Fin.val_zero, Fin.val_one] <;> omega

theorem streamsOf_injective : Injective streamsOf := fun v v' h => by
  funext i a c
  obtain ⟨⟨g, b, d, e⟩, rfl⟩ := (place_bijective a).2 c
  have := congrFun (congrFun (congrFun (congrFun h i) g) ⟨16 * b + d, by omega⟩) (rotate a (16 * g))
  rw [streamsOf_apply, streamsOf_apply] at this
  fin_cases e
  · exact mul_left_cancel₀ (by decide) (congrArg Prod.fst this)
  · exact mul_left_cancel₀ (by decide) (congrArg Prod.snd this)

theorem layout_injective {X : Type} : Injective (layout (X := X)) := fun u u' h => by
  funext i a r
  have := congrFun (congrFun (congrFun h (r, ⟨16 * (a / 128) + a % 16, by omega⟩)) ⟨a % 128 / 16, by omega⟩) ⟨i / 2, by omega⟩
  have pos : slotPosition ⟨16 * (a / 128) + a % 16, by omega⟩ ⟨a % 128 / 16, by omega⟩ = a :=
    Fin.ext (by simp only [slotPosition]; omega)
  simp only [layout, pos] at this
  obtain e | e : (⟨2 * (i / 2), by omega⟩ : Fin 8) = i ∨ (⟨2 * (i / 2) + 1, by omega⟩ : Fin 8) = i := by
    simp only [Fin.ext_iff]; omega
  · have := congrArg Prod.fst this; rwa [e] at this
  · have := congrArg Prod.snd this; rwa [e] at this

/-- The seed whose secret at row r and orbit o is k r o. -/
def seedOfSecrets (k : Secrets 769 767 60 2) : GeneratorSeed := fun b r a =>
  (k r ⟨a / 128, by omega⟩ ⟨256 * b + 2 * (a % 128), by omega⟩, k r ⟨a / 128, by omega⟩ ⟨256 * b + 2 * (a % 128) + 1, by omega⟩)
theorem seedOfSecrets_injective : Injective seedOfSecrets := fun k k' h => by
  funext r o c
  have := congrFun (congrFun (congrFun h ⟨c / 256, by omega⟩) r) ⟨128 * o + c % 256 / 2, by omega⟩
  have orbit : (⟨(128 * o + c % 256 / 2) / 128, by omega⟩ : Fin 2) = o := Fin.ext (by dsimp only; omega)
  simp only [seedOfSecrets, orbit] at this
  obtain e | e : (⟨256 * (c / 256) + 2 * ((128 * o + c % 256 / 2) % 128), by omega⟩ : Fin (767 + 1)) = c ∨
      (⟨256 * (c / 256) + 2 * ((128 * o + c % 256 / 2) % 128) + 1, by omega⟩ : Fin (767 + 1)) = c := by
    simp only [Fin.ext_iff]; omega
  · have := congrArg Prod.fst this; rwa [e] at this
  · have := congrArg Prod.snd this; rwa [e] at this

/-- An output is the inner product of its vector with the secret of its row and orbit. -/
theorem residue_eq (k : Secrets 769 767 60 2) (v : Fin 8 → Fin 256 → Fin 768 → ZMod 769) (i : Fin 8) (r : Fin 60)
    (a : Fin 256) : residue (seedOfSecrets k) (streamsOf v) i r a = v i a ⬝ᵥ k r ⟨a / 128, by omega⟩ := by
  have seed (g : Fin 8) (b : Fin 3) (d : Fin 16) : seedOfSecrets k b r (rotate a (16 * g + d)) =
      (k r ⟨a / 128, by omega⟩ (place a (g, b, d, 0)), k r ⟨a / 128, by omega⟩ (place a (g, b, d, 1))) := by
    refine Prod.ext (congrArg₂ (k r) (Fin.ext ?_) (Fin.ext ?_)) (congrArg₂ (k r) (Fin.ext ?_) (Fin.ext ?_)) <;>
      simp only [place, rotate, Fin.val_zero, Fin.val_one] <;> omega
  rw [dotProduct, ← (place_bijective a).sum_comp fun c => v i a c * k r ⟨a / 128, by omega⟩ c]
  simp only [residue, streamsOf_apply, seed, SlotField.times, Prod.fst_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  have two : (2 * 385 : ZMod 769) = 1 := by decide
  have fourteen : (2 * 7 * 55 : ZMod 769) = 1 := by decide
  linear_combination (v i a (place a (g, b, d, 0)) * k r ⟨a / 128, by omega⟩ (place a (g, b, d, 0))) * two +
    (v i a (place a (g, b, d, 1)) * k r ⟨a / 128, by omega⟩ (place a (g, b, d, 1))) * fourteen

theorem unif_map_injective {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (inj : Injective f)
    (card : Nat.card α = Nat.card β) : (unif α).map f = unif β :=
  unif_map_equiv (.ofBijective f (inj.bijective_of_nat_card_le card.ge))
theorem card_field : Nat.card (ZMod 769 × ZMod 769) = 769 ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]
theorem unif_streams : (unif (Fin 8 → Fin 256 → Fin 768 → ZMod 769)).map streamsOf = unif Streams :=
  unif_map_injective streamsOf_injective (by
    iterate 7 rw [Nat.card_fun]
    rw [card_field, Nat.card_zmod]
    iterate 6 rw [← pow_mul]
    congr 1; simp)
theorem unif_residues : (unif (Fin 8 → Fin 256 → Fin 60 → ZMod 769)).map layout = unif Residues :=
  unif_map_injective layout_injective (by
    iterate 6 rw [Nat.card_fun]
    rw [card_field, Nat.card_zmod]
    iterate 5 rw [← pow_mul]
    congr 1; simp)
theorem unif_seed : (unif (Secrets 769 767 60 2)).map seedOfSecrets = unif GeneratorSeed :=
  unif_map_injective seedOfSecrets_injective (by
    iterate 6 rw [Nat.card_fun]
    rw [card_field, Nat.card_zmod]
    iterate 5 rw [← pow_mul]
    congr 1; simp)
end Graupel.Generator.Blocks
