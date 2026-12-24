import MoulinTables.Statement.Wire.Rings
import MoulinTables.Witness.Wire.Prime
import MoulinCores.Witness.Wire.Rings
import MoulinCores.Witness.Engine.Words

/-! # The rings of proofs/frazil.md meet the premises

Bits, keys and seeds lie in the field with `2^l` elements, and the masked number is checked in the field with `P^6` elements. The points of a nonce lie in
Galois rings of a degree `m` that divides `l`. Modulo `q` and `P` holder `j` stands at `j + 1`, and lane `s` at `-(s + 1)`. -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Witness
open MoulinCores.Wire.Witness (first first_up)
variable {p : Profile}

/-- The sizes and places of proofs/frazil.md: fields of `2^l` and `P^6` elements, `κ` slots with unit differences of which the first is 0, and lanes apart from 0. At
`l = 256` the coin is uniform on two elements of `K`. -/
structure AsInText (R : Rings p) (l κ : ℕ) : Prop where
  fields : Fintype.card R.K = 2 ^ l ∧ Fintype.card R.L = prime ^ 6
  slots : Nat.card R.Slot = κ ∧ ∀ s t, s ≠ t → IsUnit (R.slotK s - R.slotK t) ∧ IsUnit (R.slot₁ s - R.slot₁ t) ∧ IsUnit (R.slot₂ s - R.slot₂ t)
  first : R.slotK default = 0 ∧ R.slot₁ default = 0 ∧ R.slot₂ default = 0
  lanes : ∀ s, R.lanes.x s ≠ 0
  coin : Surjective R.enc ↔ l = 256

abbrev Ring' (n : ℕ) (E : Type) [Field E] := MoulinCores.Run.Witness.Cover n E
theorem coord_linear {n : ℕ} {E : Type} [Field E] (G : Ring' n E) (c : ZMod (2 ^ (n + 1))) (y : G.R) :
    G.basis.coord G.first (algebraMap _ _ c * y) = c * G.basis.coord G.first y := by
  rw [← Algebra.smul_def]; exact map_smul (G.basis.coord G.first) c y
theorem coord_one {n : ℕ} {E : Type} [Field E] (G : Ring' n E) : G.basis.coord G.first 1 = 1 := by
  simpa using repr_algebraMap _ G.one 1
theorem inv_card {n : ℕ} (h : 2 ^ 256 ≤ n) : 1 / (n : ℝ) ≤ MoulinCores.bits 256 := by
  rw [MoulinCores.bits, Real.rpow_neg two_pos.le, show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)

/-- **The rings exist** for each profile with `2f + 1 ≤ T ≤ 256`, at most 256 holders and at most `2^m` holders and slots together. -/
theorem rings_exist (p : Profile) (m l κ : ℕ) [NeZero m] [NeZero l] (hm : m ∣ l) (hl : 256 ≤ l) (h2 : 2 * p.f + 1 ≤ p.T) (hT : p.T ≤ 256) (hN' : p.N ≤ 256)
    (hN : p.N + (κ + 1) ≤ 2 ^ m) : ∃ R : Rings p, R.Ok (MoulinCores.bits 256) ∧ AsInText R l (κ + 1) := by
  have c8 : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (NeZero.ne m)
  have cK : Fintype.card (GaloisField 2 l) = 2 ^ l := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 l (NeZero.ne l)]
  have cL : Fintype.card (GaloisField prime 6) = prime ^ 6 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 6 (by norm_num)]
  obtain ⟨s, s0⟩ := exists_spots (H := p.Party) (σ := Fin (κ + 1)) (GaloisField 2 m) (by rw [c8]; simpa using hN) 0
  obtain ⟨ι⟩ : Nonempty (GaloisField 2 m →ₐ[ZMod 2] GaloisField 2 l) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rwa [GaloisField.finrank 2 (NeZero.ne m), GaloisField.finrank 2 (NeZero.ne l)])
  obtain ⟨G₁, -⟩ := (MoulinCores.Run.Witness.Cover.base 16).exists_over (GaloisField 2 m) (ZMod.castHom (dvd_refl 2) _)
  obtain ⟨G₂, -⟩ := (MoulinCores.Run.Witness.Cover.base 15).exists_over (GaloisField 2 m) (ZMod.castHom (dvd_refl 2) _)
  have cT : Fintype.card Toss = 2 ^ (256 + 256) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (pow_mul 2 8 64).symm
  have cP : Fintype.card (GaloisField 2 l × GaloisField 2 l) = 2 ^ (l + l) := by rw [Fintype.card_prod, cK, pow_add]
  obtain ⟨e⟩ : Nonempty (Toss ↪ GaloisField 2 l × GaloisField 2 l) :=
    Embedding.nonempty_of_card_le (by rw [cT, cP]; exact Nat.pow_le_pow_right two_pos (by omega))
  have onto : Surjective e ↔ l = 256 := ⟨fun h => by
      have := Fintype.card_le_of_surjective _ h
      rw [cT, cP, Nat.pow_le_pow_iff_right one_lt_two] at this; omega,
    fun h => ((Fintype.bijective_iff_injective_and_card _).2 ⟨e.injective, by rw [cT, cP, h]⟩).2⟩
  have hq : p.N + (p.T - p.f + 1) ≤ Common.q := by rw [show Common.q = 8380417 from rfl]; omega
  have hP : p.N + 1 ≤ prime := by rw [show prime = 506115506930881 by norm_num]; omega
  let sQ := primeSpots Common.q p.N (p.T - p.f + 1) hq
  let sL := (primeSpots prime p.N 1 hP).map (algebraMap _ (GaloisField prime 6))
  let sK := s.map ι.toRingHom
  have zQ : sQ.slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
  have zL : sL.slots.a 0 = 0 := (congrArg (algebraMap (ZMod prime) _) ((congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod prime)))).trans (map_zero _)
  have zK : sK.slots.a 0 = 0 := (congrArg ι s0).trans (map_zero _)
  refine ⟨{ K := GaloisField 2 l, L := GaloisField prime 6, R₁ := G₁.R, R₂ := G₂.R, Slot := Fin (κ + 1), slots := ⟨0⟩
            ptsK := sK.points, ptsL := sL.points, ptsQ := sQ.points, pts₁ := (G₁.spots s).points, pts₂ := (G₂.spots s).points
            slotK := sK.slots.a, slot₁ := (G₁.spots s).slots.a, slot₂ := (G₂.spots s).slots.a
            lanes := ⟨fun t => sQ.slots.a t.succ, fun _ _ h => sQ.slots.apart _ _ ((Fin.succ_injective _).ne h)⟩
            up₁ := algebraMap _ _, pr₁ := (G₁.basis.coord G₁.first).toAddMonoidHom
            up₂ := algebraMap _ _, pr₂ := (G₂.basis.coord G₂.first).toAddMonoidHom
            up := algebraMap _ _, pr := first prime 6, enc := e },
    ⟨h2, ⟨zK ▸ sK.slots.slot 0, zL ▸ sL.slots.slot 0, zQ ▸ sQ.slots.slot 0⟩,
      fun t => ⟨sK.slots.slot t, (G₁.spots s).slots.slot t, (G₂.spots s).slots.slot t⟩, fun t => sQ.slots.slot t.succ,
      ⟨coord_linear G₁, coord_one G₁, coord_linear G₂, coord_one G₂⟩, first_up prime 6, e.injective,
      inv_card (cK ▸ Nat.pow_le_pow_right two_pos hl), inv_card (cL ▸ by norm_num)⟩,
    ⟨cK, cL⟩, ⟨by simp, fun a b h => ⟨sK.slots.apart a b h, (G₁.spots s).slots.apart a b h, (G₂.spots s).slots.apart a b h⟩⟩,
    ⟨zK, (congrArg G₁.lift s0).trans (sub_self _), (congrArg G₂.lift s0).trans (sub_self _)⟩, fun t h => ?_, onto⟩
  exact (sQ.slots.apart t.succ 0 t.succ_ne_zero).ne_zero (by rw [zQ, sub_zero]; exact h)

end MoulinTables.Wire.Witness
