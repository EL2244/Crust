import Whiteout.Proof.Base.Rounding
import Whiteout.Proof.Smoothing.Average
import Whiteout.Proof.Smoothing.Certificates
import Whiteout.Hints.Defs
/-! # Types and ring maps at ML-DSA-65 -/

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.Base
noncomputable def Pr {S : Type} (p : PMF S) (E : S → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}

end Whiteout.Base
end

section
open scoped BigOperators Matrix
namespace Whiteout.Base.Ring
abbrev Ix := (Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256)
abbrev VV := Fin 5 × Fin 256 → Negacyclic.Fq
abbrev GG := Fin 6 × Fin 256 → Negacyclic.Fq
abbrev Chal := {c : Fin 256 → ℤ // Rounding.IsChallenge c}

instance : Finite Chal := by
  refine Finite.of_injective (β := Fin 256 → ({-1, 0, 1} : Finset ℤ))
    (fun c k => ⟨c.1 k, by have := c.2.1 k; simpa using this⟩) fun a b h => ?_
  exact Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
noncomputable instance : Fintype Chal := Fintype.ofFinite _
noncomputable def specAt (c : Fin 256 → ℤ) (ζ : ℂ) : ℝ := ‖∑ k : Fin 256, (c k : ℂ) * ζ ^ (k : ℕ)‖ ^ 2
def Slot (ζ : ℂ) : Prop := ζ ^ 256 = -1 ∧ 0 < ζ.im

def bd {R K : Type} [DecidableEq R] [CommRing K] (a : Fin 256 → K) :
    Matrix (R × Fin 256) (R × Fin 256) K := fun p p' => if p.1 = p'.1 then Negacyclic.nega a p.2 p'.2 else 0
def mulZ (a : Fin 256 → ℤ) : Matrix Ix Ix ℤ := Matrix.fromBlocks (bd a) 0 0 (bd a)
abbrev blk (s1 s2 : ℝ) : Ix → ℝ := Smoothing.blocks s1 s2

theorem red_add {ι : Type} (x y : ι → ℤ) : Smoothing.red (x + y) = Smoothing.red x + Smoothing.red y := by
  funext i; simp [Smoothing.red]

def AbarOf (A : Negacyclic.Mat) : (Ix → ℤ) →+ GG where
  toFun x := Smoothing.barA A *ᵥ Smoothing.red x
  map_zero' := by
    have : Smoothing.red (0 : Ix → ℤ) = 0 := by funext i; simp [Smoothing.red]
    rw [this, Matrix.mulVec_zero]
  map_add' x y := by rw [red_add, Matrix.mulVec_add]

def prOf : (Ix → ℤ) →+ VV where
  toFun x := fun p => (x (.inl p) : Negacyclic.Fq)
  map_zero' := by funext p; simp
  map_add' x y := by funext p; simp
def mulV (a : Fin 256 → ℤ) : VV →ₗ[Negacyclic.Fq] VV := Matrix.mulVecLin (bd (Smoothing.red a))
def mulG (a : Fin 256 → ℤ) : GG →+ GG := (Matrix.mulVecLin (bd (Smoothing.red a))).toAddMonoidHom
def mono (m : Bool × Fin 256) : Fin 256 → ℤ := Pi.single m.2 (if m.1 then -1 else 1)

noncomputable def Dpmf (s1 s2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) : PMF (Ix → ℤ) :=
  have := AdaptiveHints.Proof.isProbabilityMeasure_D (s := blk s1 s2) (by rintro (i | i); exacts [h1, h2]) 0
  (AdaptiveHints.Proof.D (blk s1 s2) 0).toPMF

theorem bd_mulVec {R K : Type} [Fintype R] [DecidableEq R] [CommRing K] (a : Fin 256 → K)
    (x : R × Fin 256 → K) (p : R × Fin 256) :
    (bd a *ᵥ x) p = Negacyclic.rmul a (fun j => x (p.1, j)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, bd, Negacyclic.rmul, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem mulZ_inl (a : Fin 256 → ℤ) (x : Ix → ℤ) (p : Fin 5 × Fin 256) :
    (mulZ a *ᵥ x) (.inl p) = Negacyclic.rmul a (fun j => x (.inl (p.1, j))) p.2 := by
  rw [mulZ, Matrix.fromBlocks_mulVec, ← bd_mulVec a (fun p => x (.inl p)) p]; simp; rfl

theorem mulZ_inr (a : Fin 256 → ℤ) (x : Ix → ℤ) (p : Fin 6 × Fin 256) :
    (mulZ a *ᵥ x) (.inr p) = Negacyclic.rmul a (fun j => x (.inr (p.1, j))) p.2 := by
  rw [mulZ, Matrix.fromBlocks_mulVec, ← bd_mulVec a (fun p => x (.inr p)) p]; simp; rfl

end Whiteout.Base.Ring
end
