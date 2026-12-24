import NunatakCores.Wire.Statement
import MoulinCores.Witness.Wire.Tags
/-! # The rings of the specification meet the premises -/
noncomputable section
namespace NunatakCores.Wire.Witness
open Classical Finset Function Common SeedEngine SeedEngine.Witness MoulinCores.Wire.Witness
open scoped ENNReal
attribute [-instance] Slots.primeQ
variable {Γ : Parties}

/-- At each root, the values of the six polynomials of `ψ'` and of the five of `ψ` form one element. -/
def along11 : Fin 6 ⊕ Fin 5 → GaloisField q 11 := start q 11 11 le_rfl ∘ finSumFinEquiv
def atRoot {n : ℕ} (v : Fin n → GaloisField q 11) (g : Fin 256) (i : Fin (n * 256)) : GaloisField q 11 :=
  v i.divNat * algebraMap Fq _ (Slots.rt g ^ i.modNat.val)
theorem sum_atRoot {n : ℕ} (v : Fin n → GaloisField q 11) (g : Fin 256) (δ : Vec n Fq) :
    ∑ i, atRoot v g i * algebraMap _ _ (δ i) = ∑ r, Slots.ev (Slots.rt g) (Slots.elt δ r) • v r := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [Slots.ev, Slots.elt, sum_smul, atRoot]
  refine sum_congr rfl fun k _ => ?_
  rw [show (finProdFinEquiv (r, k)).divNat = r from congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, k)),
    show (finProdFinEquiv (r, k)).modNat = k from congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, k)), Algebra.smul_def, map_mul]
  ring
theorem roots_part (δ' : Vec 6 Fq) (δ : Vec 5 Fq) (ne : δ' ≠ 0 ∨ δ ≠ 0) : ∃ g, ∑ i, atRoot (along11 ∘ .inl) g i * algebraMap _ _ (δ' i) +
    ∑ i, atRoot (along11 ∘ .inr) g i * algebraMap _ _ (δ i) ≠ 0 := by
  by_contra z
  push Not at z
  have zero (g) := Fintype.linearIndependent_iff.1 ((start_free q 11 11 le_rfl).comp _ (finSumFinEquiv (m := 6) (n := 5)).injective)
    (Sum.elim (fun r => Slots.ev (Slots.rt g) (Slots.elt δ' r)) fun r => Slots.ev (Slots.rt g) (Slots.elt δ r)) (by
      rw [Fintype.sum_sum_type, ← z g, sum_atRoot, sum_atRoot]; rfl)
  rcases ne with ne | ne <;> refine ne (Slots.ext_ev fun r g => ?_)
  · rw [show Slots.ev _ (Slots.elt δ' r) = 0 from zero g (.inl r)]; simp [Slots.ev, Slots.elt]
  · rw [show Slots.ev _ (Slots.elt δ r) = 0 from zero g (.inr r)]; simp [Slots.ev, Slots.elt]

/-- Bits in `GF(2^8)` on `κ + 1` slots, tags in `GF(q^11)` and `GF(2^256)`, keys of 256 and 24 elements, and the last step modulo `2^⌈log₂ 72 T⌉`. -/
@[reducible] def rings {κ : ℕ} (hN : Γ.N + (0 + 1) ≤ q) (s : Spots Γ.Party (Fin (κ + 1)) (GaloisField 2 8)) (ι : GaloisField 2 8 →+* GaloisField 2 256)
    (slot : Place → Fin (κ + 1)) : Rings Γ where
  E := GaloisField 2 8
  F := GaloisField q 11
  K := GaloisField 2 256
  Keys := (Fin 24 → GaloisField 2 256) × (Fin 256 → GaloisField q 11)
  bit := s.points
  res := (primeSpots q Γ.N (0 + 1) hN).points
  low := ((primeSpots q Γ.N (0 + 1) hN).map (algebraMap _ _)).points
  top := (s.map ι).points
  atBit i := s.slots.a (slot i)
  atRes := (primeSpots q Γ.N (0 + 1) hN).slots.a 0
  atLow := ((primeSpots q Γ.N (0 + 1) hN).map (algebraMap _ _)).slots.a 0
  atTop := (s.map ι).slots.a 0
  up := algebraMap _ _
  pr := first 2 8
  upLow := algebraMap _ _
  upTop := algebraMap _ _
  weighResp k i := ∑ g, k.2 g * atRoot (along11 ∘ .inr) g i
  weighLow k i := ∑ g, k.2 g * atRoot (along11 ∘ .inl) g i
  weighTop k e := ∑ g, k.1 g * bitGroups 256 le_rfl g e
  modulus := 2 ^ Nat.clog 2 (72 * Γ.T)
theorem bits_eq : MoulinCores.bits 252 = 1 / 2 ^ 252 := by
  rw [MoulinCores.bits, Real.rpow_neg (by norm_num), show (252 : ℝ) = (252 : ℕ) by norm_num, Real.rpow_natCast, one_div]
theorem rings_ok {κ : ℕ} (hN : Γ.N + (0 + 1) ≤ q) (s : Spots Γ.Party (Fin (κ + 1)) (GaloisField 2 8)) (ι slot) :
    (rings hN s ι slot).Ok (1 / 2 ^ 252) where
  slots := ⟨fun _ => s.slots.slot _, (Spots.slots _).slot _, (Spots.slots _).slot _, (Spots.slots _).slot _⟩
  back := first_up 2 8
  large := bits_eq ▸ one_div_le (by
    rw [Fintype.card_prod, card_field, card_field]
    exact (Nat.pow_le_pow_right two_pos (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  apart x x' ne y := by
    rw [← bits_eq]
    by_cases e : x.1 = x'.1
    · obtain ⟨g, hg⟩ := roots_part (x.2.1 - x'.2.1) (x.2.2 - x'.2.2) (by
        by_contra z
        push Not at z
        exact ne (Prod.ext e (Prod.ext (sub_eq_zero.1 z.1) (sub_eq_zero.1 z.2))))
      refine (mean_unif_prod _).trans_le (mean_le _ fun _ _ => le_trans (mean_ind_mono _ fun χ _ h => ?_)
        ((large_field q 11 (by norm_num)).weights (δ := fun g => ∑ i, atRoot (along11 ∘ .inl) g i * algebraMap _ _ ((x.2.1 - x'.2.1) i) +
          ∑ i, atRoot (along11 ∘ .inr) g i * algebraMap _ _ ((x.2.2 - x'.2.2) i)) hg y.1))
      rw [← h]
      simp only [mul_add, sum_add_distrib, ← sum_groups, Rings.tag, Prod.fst_sub, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
      ring
    · obtain ⟨g, hg⟩ := bitGroups_parts 256 le_rfl _ _ e
      refine le_trans (mean_ind_mono _ fun χ _ h => ?_) ((large_field 2 256 (Nat.pow_le_pow_right two_pos (by norm_num))).beside
        (B := Fin 256 → GaloisField q 11) (δ := fun g => ∑ e, bitGroups 256 le_rfl g e * (algebraMap _ _ (x.1 e) - algebraMap _ _ (x'.1 e))) hg y.2)
      rw [← h, ← sum_groups]
      simp only [Rings.tag, Prod.snd_sub, mul_sub, sum_sub_distrib]

/-- Nine of 25 sign, eight holders are corrupt, and all of these sign. -/
abbrev nine : Parties := ⟨25, 8, 9, Unit, fun _ => univ.filter (·.val < 9), univ.filter fun j => 0 < j.val ∧ j.val < 9, fun _ => 0⟩
/-- **Nine signers of 25 holders beside eight corrupt ones, on nine slots, meet all premises** at `2^-252`, with tag keys of 256 and 24 elements. -/
theorem nine_ok : nine.Ok ∧ #nine.C = nine.f ∧ ∃ R : Rings nine, R.Ok (1 / 2 ^ 252) ∧ Nat.card R.E = 2 ^ 8 ∧ Nat.card R.F = q ^ 11 ∧
    Nat.card R.K = 2 ^ 256 ∧ Nonempty (R.Keys ≃ (Fin 24 → R.K) × (Fin 256 → R.F)) ∧ #(univ.image R.atBit) = 9 ∧ R.modulus = 1024 := by
  obtain ⟨s, -⟩ := exists_spots (H := nine.Party) (GaloisField 2 8) (by rw [GaloisField.card 2 8 (by norm_num)]; simp) (0 : Fin (8 + 1))
  obtain ⟨ι⟩ := exists_embedding 2 8 256 (by norm_num)
  let slot (i : Place) : Fin (8 + 1) := ⟨i.val % 9, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, rings (by norm_num) s ι slot, rings_ok .., GaloisField.card 2 8 (by norm_num),
    GaloisField.card q 11 (by norm_num), GaloisField.card 2 256 (by norm_num), ⟨.refl _⟩, ?_, show 2 ^ Nat.clog 2 (72 * 9) = 1024 by decide⟩
  have onto : univ.image slot = univ := image_univ_of_surjective fun b => ⟨⟨b.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt b.2)⟩
  have inj : Injective s.slots.a := fun a b e => by_contra fun ne => (s.apart (.inr a) (.inr b) (Sum.inr_injective.ne ne)).ne_zero (sub_eq_zero.2 e)
  show #(univ.image (s.slots.a ∘ slot)) = 9
  rw [← image_image, onto, card_image_of_injective _ inj]; rfl
end NunatakCores.Wire.Witness
