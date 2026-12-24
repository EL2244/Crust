import MoulinCores.Witness.Engine.First.Nine

/-! # Tags beside packed places -/
noncomputable section
namespace MoulinCores.Run.Witness.NineTags.Packed
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness
attribute [-instance] Slots.primeQ
variable (t a n : ℕ)
def packer : ∀ s, Packer ((resize NineTags.frame t a).kind s) 8
  | .bit => Nine.packer t a .bit
  | .short m => Nine.packer t a (.short m)
  | .long m => Nine.packer t a (.long m)
  | .residue | .terms | .wide | .low | .high => ⟨⟨Nine.Small, Nine.small.points, Nine.small.slots⟩, fun _ => default, 0⟩
abbrev sized := repack (resize NineTags.frame t a) (packer t a) n
theorem frame_ok' : (sized t a n).Ok :=
  have h := NineTags.frame_ok t a
  { engine := h.engine, circuits := h.circuits, coins := h.coins, lift := h.lift, roles := h.roles, holders := h.holders
    points := h.points, slots := h.slots, sizes := h.sizes, tags := h.tags }
instance (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f) : ((sized t a n).setting C C').Chosen := ⟨C'⟩
theorem setting_ok' {C : Finset seventeen.Party} {C' : Sets seventeen.Party seventeen.f} (h : C ⊆ C'.1) : ((sized t a n).setting C C').Ok where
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
theorem roomy' {t a : ℕ} (h : Roomy (resize NineTags.frame t a)) : Roomy (sized t a n) := by
  have c : Nat.card (sized t a n).Spot = Nat.card (resize NineTags.frame t a).Spot :=
    (Nat.card_congr (proxy_equiv% (sized t a n).Spot).symm).trans (Nat.card_congr (proxy_equiv% (resize NineTags.frame t a).Spot))
  have r : rows (sized t a n) = rows (resize NineTags.frame t a) := by simp only [rows, ← Nat.card_eq_fintype_card, c]
  exact ⟨h.layers, r.le.trans h.pairs, (congrArg (· * products (resize NineTags.frame t a)) r).trans_lt h.levels⟩
theorem spare' {C C'} (P : ((sized t a n).setting C C').Program) (h : P.preparers = univ) : P.Spare := by
  have same {d d' : DecidableEq (Fin 25)} {j O} {S : Finset (Finset (Fin 25))} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  have anchor (A : Finset (Fin 25)) (hA : 25 ≤ #A + 8) : ∃ O ⊆ A, #O = 9 ∧ ∀ j ∉ O, insert j O ∈ (wideCover ∅).family := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    obtain ⟨O, o₁, o₂, o₃⟩ := (wide_ok Aᶜ (by omega)).2.2.2.2.2
    exact ⟨O, fun j hj => by_contra fun z => disjoint_left.1 o₂ hj (mem_compl.2 z), o₁, fun j hj => same (o₃ j hj)⟩
  refine ⟨by rw [h]; exact (by decide : 2 * 8 + Fintype.card (Fin 9) ≤ #(univ : Finset (Fin 25))), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    (wide_ok ∅ (by simp)).2.2.2.2.1, fun A _ hA => ?_⟩
  rw [h] at hA
  obtain ⟨O, o₁, o₂, o₃⟩ := anchor A hA
  exact ⟨O, o₁, o₂, fun j _ hj => same (o₃ j hj)⟩
/-- Tags beside packed places, on nine slots, with batches of up to 128. -/
theorem nine_packed : ∃ F : Frame seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧ Wire.First.Ok F.rings (fun _ => univ) (bits 252) ∧
    ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 → ∀ read, ∃ layout,
      First.Tagged (F := F) (fun _ => univ) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) ∧
      ∀ (o : F.Order) x, (o.program' (layout o)).Checked x → ((o.program' (layout o)).bundle x).isSome := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize NineTags.frame t a) := ⟨_, _, roomy_resize NineTags.frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  let F := resize NineTags.frame t a
  let n := Fintype.card F.Spot + (F.core.make.depth + F.core.carry.depth + F.nonce.gates.depth + F.kit.toss.depth + F.kit.add.depth + 3) + 1
  have small : Common.q ^ 11 ≤ 2 ^ 256 := by norm_num
  refine ⟨sized t a n, rfl, Fintype.card_fin 9, NineTags.rings_ok t a, fun C C' h read => ?_⟩
  have z := Nine.sizes t a 0 C C'
  obtain ⟨e⟩ := exists_pairs (roomy' n room) C C'
  refine ⟨fun o => packed e (bundles e o) o, ⟨⟨seventeen_ok, frame_ok' _ _ _, setting_ok' _ _ _ h,
    packed_ok e (frame_ok' _ _ _) (roomy' n room) (bundles e) read fun o x b hx => ⟨spare' _ _ _ _ rfl, (bundle_spec hx).1, round_bundle hx⟩,
    by norm_num, fun c => ?_⟩, rfl, fun _ => Subset.rfl⟩, fun o x hx => all_packed (F := F) (NineTags.frame_ok t a) (by omega) (by omega) Bool.toNat_le hx⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small z.1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small (z.2 b).symm

end MoulinCores.Run.Witness.NineTags.Packed
