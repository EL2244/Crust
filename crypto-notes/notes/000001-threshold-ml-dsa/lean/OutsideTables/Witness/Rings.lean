import OutsideTables.Statement.Wire.Translator
import OutsideTables.Witness.Rows
import MoulinTables.Witness.Wire.Rings

/-! # The rings of proofs/outside-tables.md meet the premises

Bits, screens, factors and tokens lie in the field with `2^256` elements, and the lock key `λ` in the field with `P^4` elements. A token `κ^P` holds the four coordinates
of the first product and the first two of the second one. The points of a nonce lie in Galois rings of degree 8. Modulo `q` and `P` helper `a` stands at `a + 1` and
slot `s` at `-s`. All helpers send each vector. -/
noncomputable section
namespace OutsideTables.Wire.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Witness
open MoulinTables (prime Fp)
open MoulinTables.Wire.Witness (coord_one inv_card)
open MoulinCores (bits)
variable {p : Profile}

/-- Points and slots as a grid. -/
def grid {H σ F : Type} [CommRing F] (s : Spots H σ F) : Grid H σ F := ⟨s.points, ⟨s.slots.a, s.slots.apart⟩⟩
theorem grid_apart {H σ F : Type} [CommRing F] (s : Spots H σ F) : (grid s).Apart := s.slots.slot
abbrev Four := GaloisField prime 4
/-- A basis of the field with `P^4` elements. -/
def basis : Module.Basis (Fin 4) Fp Four := Module.finBasisOfFinrankEq Fp Four (GaloisField.finrank prime (by norm_num))
abbrev Six := (Fin 4 → Fp) × (Fin 2 → Fp)
theorem card_six : Nat.card Six = prime ^ 6 := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_add]
/-- The first six of the eight coordinates. -/
def six : Four × Four →ₗ[Fp] Six :=
  (basis.equivFun.toLinearMap).prodMap ((LinearMap.funLeft Fp Fp (Fin.castLE (by norm_num : 2 ≤ 4))).comp basis.equivFun.toLinearMap)
theorem six_onto : Surjective six := (basis.equivFun.surjective).prodMap
  ((LinearMap.funLeft_surjective_of_injective Fp Fp _ (Fin.castLE_injective _)).comp basis.equivFun.surjective)
/-- The product `∘`. -/
def circ : Four × Four →ₗ[Fp] Four →ₗ[Fp] Six := LinearMap.mk₂ Fp (fun f y => six (f.1 * y, f.2 * y))
  (fun f g y => by rw [← map_add]; simp [add_mul]) (fun c f y => by rw [← map_smul]; simp) (fun f x y => by rw [← map_add]; simp [mul_add])
  fun c f y => by rw [← map_smul]; simp
theorem circ_onto (y : Four) (h : y ≠ 0) : Surjective (circ · y) := fun t => by
  obtain ⟨x, rfl⟩ := six_onto t
  exact ⟨(x.1 * y⁻¹, x.2 * y⁻¹), by simp [circ, mul_assoc, inv_mul_cancel₀ h]⟩

/-- **The rings exist** for each profile with `2h + κ ≤ M ≤ 128`. -/
theorem rings_exist (p : Profile) (κ : ℕ) (h : 2 * p.h + (κ + 1) ≤ p.M) (hM : p.M ≤ 128) : ∃ R : Rings p, R.κ = κ + 1 ∧ Fintype.card R.K = 2 ^ 256 ∧
    Fintype.card R.L = prime ^ 4 ∧ Fintype.card R.Tok = prime ^ 6 ∧ R.Ok (bits 256) (1 / prime ^ 4) := by
  have c8 : Nat.card (GaloisField 2 8) = 2 ^ 8 := GaloisField.card 2 8 (by norm_num)
  have cK : Fintype.card (GaloisField 2 256) = 2 ^ 256 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 256 (by norm_num)]
  have cL : Fintype.card Four = prime ^ 4 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 4 (by norm_num)]
  have cT : @Fintype.card Six (.ofFinite _) = prime ^ 6 := (@Nat.card_eq_fintype_card _ (.ofFinite _)).symm.trans card_six
  obtain ⟨s, -⟩ := exists_spots (H := p.Helper) (σ := Fin (κ + 1)) (GaloisField 2 8) (by rw [c8]; simp; omega) 0
  obtain ⟨ι⟩ : Nonempty (GaloisField 2 8 →ₐ[ZMod 2] GaloisField 2 256) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  obtain ⟨G₁, -⟩ := (MoulinCores.Run.Witness.Cover.base 16).exists_over (GaloisField 2 8) (ZMod.castHom (dvd_refl 2) _)
  obtain ⟨G₂, -⟩ := (MoulinCores.Run.Witness.Cover.base 15).exists_over (GaloisField 2 8) (ZMod.castHom (dvd_refl 2) _)
  have hq : p.M + (κ + 1) ≤ Common.q := by rw [show Common.q = 8380417 from rfl]; omega
  have hP : p.M + (κ + 1) ≤ prime := by rw [show prime = 506115506930881 by norm_num]; omega
  refine ⟨{ K := GaloisField 2 256, L := Four, Tok := Six, finT := .ofFinite _, G₁ := G₁.R, G₂ := G₂.R, κ := κ + 1
            gridQ := grid (primeSpots Common.q p.M (κ + 1) hq), gridP := grid (primeSpots prime p.M (κ + 1) hP), gridK := grid (s.map ι.toRingHom)
            grid₁ := grid (G₁.spots s), grid₂ := grid (G₂.spots s)
            pr₁ := (G₁.basis.coord G₁.first).toAddMonoidHom, pr₂ := (G₂.basis.coord G₂.first).toAddMonoidHom, circ, senders _ _ := univ },
    rfl, cK, cL, cT, fun _ k => ?_, ⟨grid_apart _, grid_apart _, grid_apart _, grid_apart _, grid_apart _⟩, ⟨coord_one G₁, coord_one G₂⟩,
    (algebraMap Fp Four).injective, circ_onto, inv_card cK.ge, inv_card (cT ▸ by norm_num), ?_, by rw [cL]; simp⟩
  · refine le_trans (add_le_add (Nat.mul_le_mul_right _ (show k.degree ≤ 2 by cases k <;> simp [Kind.degree])) (card_le_univ _)) ?_
    simpa using h
  · have := inv_card (n := 2 ^ 256) le_rfl
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem someRings : SomeRings := fun M h κ N T hκ hM h25 h1 _ => by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  obtain ⟨κ, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  let p := OutsideTables.Witness.row n h N T (h + 1) (h + 1) 0
  obtain ⟨R, a, b, c, d, ok⟩ := rings_exist p κ hM (show n + 1 ≤ 128 by omega)
  obtain ⟨C', -, hC⟩ := exists_subset_card_eq (s := (univ : Finset p.Helper)) (n := h) (by
    show h ≤ #(univ : Finset (Fin (n + 1))); rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨p, R, C', rfl, rfl, rfl, rfl, a, OutsideTables.Witness.row_seeds (by omega), by simp only [p, OutsideTables.Witness.row], b, c, d,
    OutsideTables.Witness.row_ok h25 le_rfl le_rfl (by omega), ok, empty_subset _, hC, h1⟩

end OutsideTables.Wire.Witness
