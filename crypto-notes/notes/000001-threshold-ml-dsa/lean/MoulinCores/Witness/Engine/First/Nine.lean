import MoulinCores.Witness.Engine.First.Row
import MoulinCores.Witness.Engine.Nine

/-! # Tags on nine slots -/
noncomputable section
namespace MoulinCores.Run.Witness.NineTags
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness
attribute [-instance] Slots.primeQ
abbrev Keys := (Fin 24 → Nine.Big) × (Fin 256 → GaloisField Common.q 11)
def topWeight (χ : Keys) (e : Place × Fin 4) : Nine.Big := ∑ g, χ.1 g * bitGroups 256 le_rfl g e
def lowWeight (χ : Keys) (i : Place) : GaloisField Common.q 11 := ∑ g, χ.2 g * Tagged.lowSum g i
@[reducible] def frame : Frame seventeen := { Nine.frame with
  carrier := nofun
  Weights := Keys
  weights := inferInstance
  weights' := inferInstance
  weighTop := topWeight
  weighLow := lowWeight
  tagged := true
  lowKeys := 256
  topKeys := 24
  keyLow := (·.2)
  keyTop := (·.1)
  sumLow := Tagged.lowSum
  sumTop := bitGroups 256 le_rfl
  pointsQ := ⟨fun _ => rfl, fun _ => rfl⟩ }
variable (t a : ℕ)
theorem frame_ok : (resize frame t a).Ok :=
  have h := Witness.frame_ok t a
  { engine := h.engine, circuits := h.circuits, coins := h.coins, lift := h.lift, roles := h.roles, holders := h.holders
    points := ⟨fun _ => rfl, fun _ => rfl⟩, slots := ⟨fun _ => rfl, fun _ => rfl⟩, sizes := h.sizes
    tags := fun _ => ⟨fun χ i => show lowWeight χ i = ∑ g : Fin 256, χ.2 g * Tagged.lowSum g i from rfl,
      fun χ e => show topWeight χ e = ∑ g : Fin 24, χ.1 g * bitGroups 256 le_rfl g e from rfl⟩ }
instance (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f) : ((resize frame t a).setting C C').Chosen := ⟨C'⟩
theorem setting_ok {C : Finset seventeen.Party} {C' : Sets seventeen.Party seventeen.f} (h : C ⊆ C'.1) : ((resize frame t a).setting C C').Ok where
  one := (by norm_num : 1 ≤ 8)
  within := h
  field := Field.toIsField Nine.Big
  char := inferInstanceAs (CharP Nine.Big 2)
  order := (exists_generator 256).choose_spec
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  sizes _ := Proof.largeFits _
  free := (Witness.setting_ok t a h).free
theorem rings_ok : Wire.First.Ok (resize frame t a).rings (fun _ => univ) (bits 252) := by
  have big := large_field 2 256 (Nat.pow_le_pow_right two_pos (by norm_num))
  have up (d : ZMod 2) : (d.val : Nine.Big) = algebraMap _ _ d := by rw [← map_natCast (algebraMap (ZMod 2) Nine.Big), ZMod.natCast_zmod_val]
  have wide : 1 / (Fintype.card Nine.Big : ℝ) ≤ bits 252 := one_div_le ((Nine.pow_le (by norm_num)).trans_eq (card_field 2 256).symm)
  have tags := regroup_tags (R := (resize frame t a).rings) big (large_field Common.q 11 (by norm_num))
    (a := bitGroups 256 le_rfl) (b := Tagged.lowSum) ⟨fun d d' ne => (bitGroups_parts 256 le_rfl d d' ne).imp fun g h => by
      simpa only [← up] using h, Tagged.lowSum_parts⟩
  exact {
    panels := fun _ => ⟨subset_univ _, (by decide : 2 * 8 + 1 ≤ #(univ : Finset (Fin 25)))⟩
    slots := (Nine.rings_ok t a 0).slots
    split := (Nine.rings_ok t a 0).split
    back := (Nine.rings_ok t a 0).back
    fields := ⟨Field.toIsField (GaloisField prime 6), Field.toIsField Nine.Big⟩
    large := fun
      | .top | .pass => wide
      | .low => one_div_le (le_of_le_of_eq (by norm_num) (card_field Common.q 11).symm)
      | .mask => one_div_le (le_of_le_of_eq (by norm_num) (card_field prime 6).symm)
    top := tags.1
    low := tags.2 }
/-- The premises of the first kind hold on nine slots, at 17 of 25 beside 8, with no packed place. -/
theorem nine_tagged : ∃ F : Frame seventeen, Fintype.card F.Position = 9 ∧ Wire.First.Ok F.rings (fun _ => univ) (bits 252) ∧
    ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 → ∀ read, ∃ layout,
      First.Tagged (F := F) (fun _ => univ) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  refine ⟨resize frame t a, Fintype.card_fin 9, rings_ok t a, fun C C' h read => ?_⟩
  have small : Common.q ^ 11 ≤ 2 ^ 256 := by norm_num
  have z := Nine.sizes t a 0 C C'
  obtain ⟨layout, lay⟩ := layouts_exist (frame_ok t a) room C C' read
  refine ⟨layout, ⟨seventeen_ok, frame_ok _ _, setting_ok _ _ h, lay, by norm_num, fun c => ?_⟩, rfl, fun _ => Subset.rfl⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small z.1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small (z.2 b).symm

end MoulinCores.Run.Witness.NineTags
