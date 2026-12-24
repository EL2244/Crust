import LargeTables.Proof.Join.Blank.Pass.First.Outs

/-! # The packed key and the wire of D₁ and D₂, lane by lane -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p}

theorem pos_long {a : F.σ × F.bits.Lane} {z : F.σ} {l : F.long.Lane} : pos (F := F) .long a = (z, l) ↔ a = (z, F.downL.lane l) := by
  obtain ⟨a₁, a₂⟩ := a
  simp only [pos, lane, Prod.mk.injEq, Equiv.symm_apply_eq]
theorem packed_eq (s : Pair) (t : F.Keys) (old : F.σ → F.long.P) (z : F.σ) :
    mixed (ρ := .long) (fun e : Entry => (F.keyAt e).1 = t) (fun e => pos .long (F.keyAt e).2) (fun e => coefficient s e + 4) old z =
      F.long.inn (fun l => if (t, z, F.downL.lane l) ∈ Set.range F.keyAt then 0 else F.long.out (old z) l) +
        F.long.inn fun l => (lifted s (t, z, F.downL.lane l) : ℤ) := by
  rw [← map_add]
  refine congrArg F.long.inn (funext fun l => ?_)
  have i (e : Entry) : ((F.keyAt e).1 = t ∧ pos (F := F) .long (F.keyAt e).2 = (z, l)) ↔ F.keyAt e = (t, z, F.downL.lane l) := by
    rw [pos_long]; exact ⟨fun h => Prod.ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  by_cases h : ∃ e, F.keyAt e = (t, z, F.downL.lane l)
  · have h' : ∃ e, (F.keyAt e).1 = t ∧ pos (F := F) .long (F.keyAt e).2 = (z, l) := h.imp fun e => (i e).2
    have e : h'.choose = h.choose := F.keyAt.injective (((i _).1 h'.choose_spec).trans h.choose_spec.symm)
    rw [named, dif_pos h', Pi.add_apply, if_pos (show _ ∈ Set.range F.keyAt from h), lifted, dif_pos h, e]
    simp
  · rw [named, dif_neg fun h' => h (h'.imp fun e => (i e).1), Pi.add_apply, if_neg (show _ ∉ Set.range F.keyAt from h), lifted, dif_neg h]
    simp
theorem laneOf_mul (i : Bool) (c : ℤ) : laneOf F i * (c : F.long.P) = F.long.inn (Pi.single (F.lane (F.maskLane i) .long) c) := by
  rw [laneOf, mul_comm, ← zsmul_eq_mul, ← map_zsmul]
  congr 1
  funext l
  by_cases h : l = F.lane (F.maskLane i) .long
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
/-- The masks in the lanes of D₁ and D₂. -/
abbrev masksOf (v : Bool → F.long.A) (old : F.σ → F.long.P) : F.long.P :=
  mixed (ρ := .long) (fun _ : Bool => True) (fun i => pos .long (F.base, F.maskLane i)) v old F.base
theorem named_mask (v : Bool → F.long.A) (i : Bool) :
    named (fun _ : Bool => True) (fun i => pos (F := F) .long (F.base, F.maskLane i)) v (F.base, F.lane (F.maskLane i) .long) = some (v i) := by
  have h : ∃ j, True ∧ pos (F := F) .long (F.base, F.maskLane j) = (F.base, F.lane (F.maskLane i) .long) := ⟨i, trivial, rfl⟩
  rw [named, dif_pos h, F.maskLane.injective (F.downL.lane.symm.injective (congrArg Prod.snd h.choose_spec.2))]
theorem out_masksOf (v : Bool → F.long.A) (old) (i : Bool) : F.long.out (masksOf v old) (F.lane (F.maskLane i) .long) = v i := by
  rw [masksOf, mixed, Ring.out_inn, named_mask]; rfl
theorem masks_add (v : Bool → F.long.A) (old) (Y : Bool → ℤ) :
    masksOf v old + laneOf F false * (Y false : F.long.P) + laneOf F true * (Y true : F.long.P) = masksOf (fun i => v i + (Y i : F.long.A)) old := by
  rw [laneOf_mul, laneOf_mul, masksOf, mixed, ← map_add, ← map_add]
  refine congrArg F.long.inn (funext fun l => ?_)
  have ne : F.lane (F.maskLane false) .long ≠ F.lane (F.maskLane true) .long := fun e =>
    absurd (F.maskLane.injective (F.downL.lane.symm.injective e)) (by simp)
  by_cases h₀ : l = F.lane (F.maskLane false) .long
  · subst h₀; rw [Pi.add_apply, Pi.add_apply, named_mask, named_mask]; simp [Pi.single_eq_of_ne ne]
  by_cases h₁ : l = F.lane (F.maskLane true) .long
  · subst h₁; rw [Pi.add_apply, Pi.add_apply, named_mask, named_mask]; simp [Pi.single_eq_of_ne ne.symm]
  have no (u : Bool → F.long.A) : named (fun _ : Bool => True) (fun i => pos (F := F) .long (F.base, F.maskLane i)) u (F.base, l) = none :=
    dif_neg fun ⟨i, _, e⟩ => by cases i; exacts [h₀ (congrArg Prod.snd e).symm, h₁ (congrArg Prod.snd e).symm]
  simp [no, Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁]

end LargeTables.Run.Blank
