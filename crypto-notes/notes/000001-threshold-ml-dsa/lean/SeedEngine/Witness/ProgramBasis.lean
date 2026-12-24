import SeedEngine.Witness.ProgramRings

/-! # Groups of rows along a basis exist

In each check ring the values of rows of bits, residues and values modulo 16 lie in a subring over which the ring has a basis. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical

/-- A family that is independent over the scalars is independent over their image. -/
theorem independent_range {V Λ ι : Type} [CommRing V] [CommRing Λ] [Algebra V Λ] {b : ι → Λ} (h : LinearIndependent V b) :
    LinearIndependent (algebraMap V Λ).range b := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g e i hi
  choose r hr using fun i => (g i).2
  have z := h s r (by
    rw [← e]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, hr]; rfl) i hi
  exact Subtype.ext (by rw [← hr, z, map_zero]; rfl)

/-- The values of rows of the kind lie in a subring over which `m` elements are independent. -/
def Grouped {H σ : Type} {k : Kind H σ} {c : CheckRing H σ} (ι : k.Into c) (m : ℕ) : Prop :=
  ∃ (A : Subring c.Λ) (b : Fin m → c.Λ), ι.factor ∈ A ∧ (∀ w ∈ k.W, ι.emb w ∈ A) ∧ LinearIndependent A b

/-- Rows of bits join in groups of 256, rows of residues in groups of 11, and rows modulo 16 in groups of 256. -/
theorem groups (Z : Sizes) : Grouped Z.bitInto 256 ∧ Grouped Z.resInto 11 ∧ Grouped Z.wordInto 256 := by
  refine ⟨⟨(algebraMap (ZMod 2) FieldK).range,
      Module.finBasisOfFinrankEq (ZMod 2) FieldK (GaloisField.finrank 2 (by norm_num)), one_mem _, ?_,
      independent_range (Module.Basis.linearIndependent _)⟩,
    ⟨(algebraMap (ZMod q) FieldF).range, basisF, one_mem _, fun w _ => ⟨w, rfl⟩, independent_range basisF.linearIndependent⟩,
    (algebraMap (ZMod 16) large.R).range, large.basis, one_mem _, ?_, independent_range large.basis.linearIndependent⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, (DFunLike.congr_fun (RingHom.ext_zmod (intoK.comp (ZMod.castHom (dvd_refl 2) FieldE)) (algebraMap _ _)) v).symm⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, (DFunLike.congr_fun (RingHom.ext_zmod (intoLarge.comp (algebraMap (ZMod 16) small.R)) (algebraMap _ _)) v).symm⟩

end SeedEngine.Witness
