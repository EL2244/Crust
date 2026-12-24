import SeedEngine.Statement.Check
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

/-! # Galois rings exist

A Galois ring `GR(16, d)` is built by adjoining a root of a monic lift of an irreducible polynomial of degree `d` modulo 2. The
same step over such a ring gives an extension of each further degree. The polynomials are chosen, not named. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Polynomial Module

/-- A map onto a field counts the residues of a local ring. -/
theorem residues_of_onto {A K : Type} [CommRing A] [IsLocalRing A] [Field K] (red : A →+* K) (onto : Surjective red) :
    residues A = Nat.card K := by
  refine Nat.card_congr ((Ideal.quotEquivOfEq ?_).trans (RingHom.quotientKerEquivOfSurjective onto)).toEquiv
  exact (IsLocalRing.ker_eq_maximalIdeal red onto).symm

/-- A local ring with fifteen or more residues has fifteen nodes, and the first is zero. -/
theorem exists_nodes (A : Type) [CommRing A] [IsLocalRing A] (h : 15 ≤ residues A) : ∃ ν : ℕ → A, Nodes ν ∧ ν 0 = 0 := by
  have : Finite (IsLocalRing.ResidueField A) := Nat.finite_of_card_ne_zero (by unfold residues at h; omega)
  have := Fintype.ofFinite (IsLocalRing.ResidueField A)
  obtain ⟨e⟩ : Nonempty (Fin 15 ↪ IsLocalRing.ResidueField A) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact h)
  let up := surjInv (IsLocalRing.residue_surjective (R := A))
  have hup : ∀ z, IsLocalRing.residue A (up z) = z := surjInv_eq _
  refine ⟨fun m => up (e (Fin.ofNat 15 m)) - up (e 0), fun m hm m' hm' ne => ?_, by simp⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, sub_sub_sub_cancel_right, map_sub, hup, hup, sub_ne_zero]
  intro x
  have := congrArg Fin.val (e.injective x)
  simp only [Fin.val_ofNat] at this
  omega

section Step
variable {A K : Type} [CommRing A] [Field K] (red : A →+* K) (onto : Surjective red) (ker : ∀ y, red y = 0 → 2 ∣ y)
include onto ker

/-- If 16 is zero and the map onto a field kills even elements only, all other elements are units. -/
theorem unit_of_red (h : (16 : A) = 0) {a : A} (ha : red a ≠ 0) : IsUnit a := by
  obtain ⟨b, hb⟩ := onto (red a)⁻¹
  obtain ⟨t, ht⟩ := ker (a * b - 1) (by rw [map_sub, map_mul, hb, mul_inv_cancel₀ ha, map_one, sub_self])
  have : IsNilpotent (2 * t) := ⟨4, by linear_combination t ^ 4 * h⟩
  have u := this.isUnit_add_one
  rw [← ht, sub_add_cancel] at u
  exact isUnit_of_mul_isUnit_left u

theorem local_of_red (h : (16 : A) = 0) : IsLocalRing A :=
  haveI := red.domain_nontrivial
  .of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases z : red a = 0
    · exact .inr (unit_of_red red onto ker h (by simp [z]))
    · exact .inl (unit_of_red red onto ker h z)

/-- One step up. For a finite extension `L` of the field, a monic lift of the minimal polynomial of a generator gives a ring that
maps onto `L`, again with even elements only in the kernel. -/
theorem exists_step (L : Type) [Field L] [Finite K] [Finite L] [Algebra K L] :
    ∃ (g : A[X]) (red' : AdjoinRoot g →+* L), g.Monic ∧ Irreducible (g.map red) ∧ g.natDegree = finrank K L ∧ Surjective red' ∧
      (∀ y, red' y = 0 → 2 ∣ y) ∧ ∀ a, red' (algebraMap A _ a) = algebraMap K L (red a) := by
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  obtain ⟨g, hg, hd, hm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).2 (map_surjective red onto (minpoly K pb.gen))) (minpoly.monic pb.isIntegral_gen)
  have ev : ∀ p : A[X], p.eval₂ ((algebraMap K L).comp red) pb.gen = aeval pb.gen (p.map red) := fun p => by
    rw [aeval_def, eval₂_map]
  refine ⟨g, AdjoinRoot.lift ((algebraMap K L).comp red) pb.gen (by rw [ev, hg, minpoly.aeval]), hm,
    hg ▸ minpoly.irreducible pb.isIntegral_gen, by rw [hd, pb.natDegree_minpoly, pb.finrank], fun y => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' y
    obtain ⟨p, rfl⟩ := map_surjective red onto p
    exact ⟨AdjoinRoot.mk g p, by rw [AdjoinRoot.lift_mk, ev]⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.lift_mk, ev]
    intro z
    obtain ⟨r, hr⟩ := minpoly.dvd K pb.gen z
    obtain ⟨r, rfl⟩ := map_surjective red onto r
    obtain ⟨t, ht⟩ : C 2 ∣ p - g * r := (C_dvd_iff_dvd_coeff _ _).2 fun i => ker _ (by
      rw [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, hg, hr, sub_self, coeff_zero])
    refine ⟨AdjoinRoot.mk g t, ?_⟩
    rw [show p = g * r + C 2 * t by rw [← ht]; ring, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, map_mul]
    simp [map_ofNat]
  · simp
end Step

/-- A Galois ring `GR(16, d)`: a finite local ring of characteristic 16, free over the integers modulo 16 on a basis of `d`
elements that begins with 1. Reduction modulo 2 maps it onto the field with `2 ^ d` elements. -/
structure Galois (d : ℕ) [NeZero d] where
  R : Type
  [ring : CommRing R] [isLocal : IsLocalRing R] [fin : Fintype R] [alg : Algebra (ZMod 16) R] [char : CharP R 16]
  basis : Basis (Fin d) (ZMod 16) R
  first : basis 0 = 1
  red : R →+* GaloisField 2 d
  onto : Surjective red
  ker : ∀ y, red y = 0 ↔ 2 ∣ y

attribute [instance] Galois.ring Galois.isLocal Galois.fin Galois.alg Galois.char

/-- A basis that holds 1 gives back each scalar. -/
theorem repr_algebraMap {V R ι : Type} [CommRing V] [CommRing R] [Algebra V R] (b : Basis ι V R) {i : ι} (h : b i = 1) (c : V) :
    b.repr (algebraMap V R c) i = c := by
  rw [Algebra.algebraMap_eq_smul_one, ← h, map_smul, b.repr_self]; simp

/-- The step from a ring that is free over the integers modulo 16 to a Galois ring over it. -/
theorem exists_over {A K ι : Type} [CommRing A] [Algebra (ZMod 16) A] [Field K] [Finite K] [Fintype ι]
    (b : Basis ι (ZMod 16) A) {i : ι} (hb : b i = 1) (red : A →+* K) (onto : Surjective red) (ker : ∀ y, red y = 0 → 2 ∣ y)
    (l : ℕ) [NeZero l] [Algebra K (GaloisField 2 l)] (hl : Fintype.card ι * finrank K (GaloisField 2 l) = l) :
    ∃ (G : Galois l) (φ : A →+* G.R), Injective φ ∧ ∀ a, G.red (φ a) = algebraMap K _ (red a) := by
  obtain ⟨g, red', hm, -, hd, onto', ker', sq⟩ := exists_step red onto ker (GaloisField 2 l)
  let pb := AdjoinRoot.powerBasis' hm
  have pos : 0 < pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, hd]; exact Nat.pos_of_ne_zero fun z => NeZero.ne l (by rw [← hl, z, mul_zero])
  have one : pb.basis ⟨0, pos⟩ = 1 := by rw [pb.basis_eq_pow]; simp
  let c := b.smulTower pb.basis
  have one' : c (i, ⟨0, pos⟩) = 1 := by rw [Basis.smulTower_apply, hb, one, one_smul]
  let e : ι × Fin pb.dim ≃ Fin l := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hd, hl])
  have : CharP (AdjoinRoot g) 16 := charP_of_injective_algebraMap (R := ZMod 16)
    (LeftInverse.injective (g := fun y => c.repr y (i, ⟨0, pos⟩)) (repr_algebraMap c one')) 16
  have := local_of_red red' onto' ker' (by exact_mod_cast CharP.cast_eq_zero (AdjoinRoot g) 16)
  have : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ c.equivFun.symm.toEquiv
  refine ⟨⟨AdjoinRoot g, c.reindex (e.trans (Equiv.swap (e (i, ⟨0, pos⟩)) 0)), ?_, red', onto', fun y => ⟨ker' y, ?_⟩⟩,
    algebraMap A _, LeftInverse.injective (g := fun y => pb.basis.repr y ⟨0, pos⟩) (repr_algebraMap pb.basis one), sq⟩
  · rw [Basis.reindex_apply, ← one']; simp
  · rintro ⟨t, rfl⟩
    rw [map_mul, map_ofNat, CharTwo.two_eq_zero (R := GaloisField 2 l), zero_mul]

/-- **Galois rings exist,** in each degree from 1 on. -/
theorem exists_galois (d : ℕ) [NeZero d] : Nonempty (Galois d) :=
  let ⟨G, _⟩ := exists_over (Basis.singleton Unit (ZMod 16)) (i := ()) (by simp) (ZMod.castHom (by norm_num : 2 ∣ 16) (ZMod 2))
    (by decide) (by decide) d (by simp [GaloisField.finrank 2 (NeZero.ne d)])
  ⟨G⟩

/-- The field with `2 ^ d` elements lies in the one with `2 ^ l` elements if `d` divides `l`. -/
theorem exists_embedding (p d l : ℕ) [Fact p.Prime] [NeZero d] [NeZero l] (h : d ∣ l) :
    Nonempty (GaloisField p d →+* GaloisField p l) :=
  ⟨(FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := GaloisField p d) (L := GaloisField p l) (by
    rwa [GaloisField.finrank p (NeZero.ne d), GaloisField.finrank p (NeZero.ne l)])).some.toRingHom⟩

namespace Galois
variable {d : ℕ} [NeZero d] (G : Galois d)

/-- **Extensions exist.** Each embedding of the residue field into a larger one lifts to an embedding into a Galois ring. -/
theorem exists_extension (l : ℕ) [NeZero l] (ι : GaloisField 2 d →+* GaloisField 2 l) :
    ∃ (G' : Galois l) (φ : G.R →+* G'.R), Injective φ ∧ ∀ y, G'.red (φ y) = ι (G.red y) := by
  let := ι.toAlgebra
  have : IsScalarTower (ZMod 2) (GaloisField 2 d) (GaloisField 2 l) := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  refine exists_over G.basis G.first G.red G.onto (fun y => (G.ker y).1) l ?_
  have := finrank_mul_finrank (ZMod 2) (GaloisField 2 d) (GaloisField 2 l)
  rw [GaloisField.finrank 2 (NeZero.ne d), GaloisField.finrank 2 (NeZero.ne l)] at this
  rwa [Fintype.card_fin]

/-- **A Galois ring has an extension of each further degree.** -/
theorem exists_extension_mul (e : ℕ) [NeZero e] : ∃ (G' : Galois (d * e)) (φ : G.R →+* G'.R), Injective φ :=
  let ⟨ι⟩ := exists_embedding 2 d (d * e) (dvd_mul_right d e)
  let ⟨G', φ, h, _⟩ := G.exists_extension (d * e) ι
  ⟨G', φ, h⟩

/-- The residue field has `2 ^ d` elements. -/
theorem residues_eq : residues G.R = 2 ^ d := (residues_of_onto G.red G.onto).trans (GaloisField.card 2 d (NeZero.ne d))

/-- The ring has `16 ^ d` elements. -/
theorem card_eq : Fintype.card G.R = 16 ^ d := by rw [Fintype.card_congr G.basis.equivFun.toEquiv]; simp

theorem sixteen : (16 : G.R) = 0 := by exact_mod_cast CharP.cast_eq_zero G.R 16

theorem isUnit_iff (y : G.R) : IsUnit y ↔ G.red y ≠ 0 :=
  ⟨fun h => (h.map G.red).ne_zero, unit_of_red G.red G.onto (fun y => (G.ker y).1) G.sixteen⟩
end Galois

end SeedEngine.Witness
