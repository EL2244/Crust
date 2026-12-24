import Whiteout.Proof.Base.Types
/-! # Signed monomials act by signed permutations -/

section
open scoped BigOperators Matrix
namespace Whiteout.Base.Ring

def signedPerm {ι K : Type} [CommRing K] (σ : ι ≃ ι) (s : ι → K) (hs : ∀ i, s i * s i = 1) :
    (ι → K) ≃+ (ι → K) where
  toFun x i := s i * x (σ i)
  invFun y j := s (σ.symm j) * y (σ.symm j)
  left_inv x := by funext j; simp only [Equiv.apply_symm_apply]; rw [← mul_assoc, hs, one_mul]
  right_inv y := by funext i; simp only [Equiv.symm_apply_apply]; rw [← mul_assoc, hs, one_mul]
  map_add' x y := by funext i; simp only [Pi.add_apply, mul_add]

def sgn (K : Type) [CommRing K] (m : Bool × Fin 256) (i : Fin 256) : K :=
  (if i - m.2 ≤ i then 1 else -1) * (if m.1 then -1 else 1)

theorem sgn_sq (K : Type) [CommRing K] (m : Bool × Fin 256) (i : Fin 256) :
    sgn K m i * sgn K m i = 1 := by
  unfold sgn; split_ifs <;> ring

theorem sgn_int (m : Bool × Fin 256) (i : Fin 256) : sgn ℤ m i = 1 ∨ sgn ℤ m i = -1 := by
  unfold sgn; split_ifs <;> simp

theorem rmul_single {K : Type} [CommRing K] (m : Bool × Fin 256) (x : Fin 256 → K) (i : Fin 256) :
    Negacyclic.rmul (Pi.single m.2 (if m.1 then -1 else 1) : Fin 256 → K) x i = sgn K m i * x (i - m.2) := by
  simp only [Negacyclic.rmul, Matrix.mulVec, dotProduct, Negacyclic.nega]
  rw [Finset.sum_eq_single (i - m.2)]
  · have : i - (i - m.2) = m.2 := sub_sub_cancel _ _
    rw [this, Pi.single_eq_same]
    unfold sgn
    by_cases h : i - m.2 ≤ i
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, neg_one_mul]
  · intro j _ hj
    have : i - j ≠ m.2 := fun h => hj (by rw [← h, sub_sub_cancel])
    rw [Pi.single_eq_of_ne this]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem red_mono (m : Bool × Fin 256) :
    Smoothing.red (mono m) = (Pi.single m.2 (if m.1 then -1 else 1) : Fin 256 → Negacyclic.Fq) := by
  funext i
  unfold Smoothing.red mono
  by_cases h : i = m.2
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]; split_ifs <;> simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; simp

def shiftP (R : Type) (k : Fin 256) : R × Fin 256 ≃ R × Fin 256 :=
  Equiv.prodCongr (Equiv.refl R) (Equiv.subRight k)
def shiftIx (k : Fin 256) : Ix ≃ Ix := Equiv.sumCongr (shiftP _ k) (shiftP _ k)
def sgnIx (m : Bool × Fin 256) : Ix → ℤ := Sum.elim (fun p => sgn ℤ m p.2) (fun p => sgn ℤ m p.2)

theorem sgnIx_cases (m : Bool × Fin 256) (p : Ix) : sgnIx m p = 1 ∨ sgnIx m p = -1 := by
  rcases p with p | p <;> exact sgn_int m p.2

noncomputable def rotZ (m : Bool × Fin 256) : (Ix → ℤ) ≃+ (Ix → ℤ) :=
  signedPerm (shiftIx m.2) (sgnIx m) fun p => by rcases p with p | p <;> exact sgn_sq ℤ m p.2

theorem rotZ_coord (m : Bool × Fin 256) (x : Ix → ℤ) (p : Ix) :
    rotZ m x p = sgnIx m p * x (shiftIx m.2 p) := rfl

theorem rotZ_apply (m : Bool × Fin 256) (x : Ix → ℤ) : rotZ m x = mulZ (mono m) *ᵥ x := by
  funext p
  rcases p with p | p
  · rw [mulZ_inl, mono, rmul_single]; rfl
  · rw [mulZ_inr, mono, rmul_single]; rfl

noncomputable def rotG (m : Bool × Fin 256) : GG ≃+ GG :=
  signedPerm (shiftP _ m.2) (fun p => sgn Negacyclic.Fq m p.2) fun p => sgn_sq Negacyclic.Fq m p.2

theorem rotG_apply (m : Bool × Fin 256) (g : GG) : rotG m g = mulG (mono m) g := by
  funext p
  have h : mulG (mono m) g p = Negacyclic.rmul (Smoothing.red (mono m)) (fun j => g (p.1, j)) p.2 :=
    bd_mulVec (Smoothing.red (mono m)) g p
  rw [h, red_mono, rmul_single]; rfl

theorem dpm_neg (s : ℝ) (j : ℤ) : AdaptiveHints.Proof.dpm s 0 (-j) = AdaptiveHints.Proof.dpm s 0 j := by
  unfold AdaptiveHints.Proof.dpm AdaptiveHints.Proof.rho
  push_cast
  rw [sub_zero, sub_zero, neg_sq]

theorem blk_shift (s1 s2 : ℝ) (k : Fin 256) (p : Ix) : blk s1 s2 (shiftIx k p) = blk s1 s2 p := by
  rcases p with p | p <;> rfl

theorem Dpmf_apply (s1 s2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) (x : Ix → ℤ) :
    Dpmf s1 s2 h1 h2 x = ENNReal.ofReal (∏ i, AdaptiveHints.Proof.dpm (blk s1 s2 i) 0 (x i)) := by
  unfold Dpmf
  rw [MeasureTheory.Measure.toPMF_apply, AdaptiveHints.Proof.D_singleton]
  rfl

theorem Dpmf_rot (m : Bool × Fin 256) (s1 s2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) (x : Ix → ℤ) :
    Dpmf s1 s2 h1 h2 (rotZ m x) = Dpmf s1 s2 h1 h2 x := by
  rw [Dpmf_apply, Dpmf_apply]
  refine congrArg ENNReal.ofReal ?_
  rw [← Equiv.prod_comp (shiftIx m.2) fun i => AdaptiveHints.Proof.dpm (blk s1 s2 i) 0 (x i)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [rotZ_coord, blk_shift]
  rcases sgnIx_cases m p with h | h
  · rw [h, one_mul]
  · rw [h, neg_one_mul, dpm_neg]

theorem map_equiv_self {X : Type} (p : PMF X) (e : X ≃ X) (h : ∀ x, p (e x) = p x) :
    p.map e = p := by
  classical
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · rw [if_pos (e.apply_symm_apply y).symm, ← h, e.apply_symm_apply]
  · intro b hb
    rw [if_neg]
    intro hy
    exact hb (by rw [hy, e.symm_apply_apply])

theorem rot_law (m : Bool × Fin 256) (s1 s2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) :
    (Dpmf s1 s2 h1 h2).map (rotZ m) = Dpmf s1 s2 h1 h2 :=
  map_equiv_self _ (rotZ m).toEquiv (Dpmf_rot m s1 s2 h1 h2)

end Whiteout.Base.Ring
end

section
open scoped BigOperators Matrix
namespace Whiteout.Base.Good
open Whiteout.Base.Ring

def shiftPerm (k : Fin 256) : Equiv.Perm (Fin 6 × Fin 256) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.subRight k)

theorem mulG_mono (m : Bool × Fin 256) (x : GG) (p : Fin 6 × Fin 256) :
    mulG (mono m) x p = x (shiftPerm m.2 p) ∨ mulG (mono m) x p = - x (shiftPerm m.2 p) := by
  have h : mulG (mono m) x p = ∑ j, Negacyclic.nega (Smoothing.red (mono m)) p.2 j * x (p.1, j) := by
    change (bd (Smoothing.red (mono m)) *ᵥ x) p = _
    rw [bd_mulVec]; rfl
  rw [h, Finset.sum_eq_single (p.2 - m.2)]
  · have e : p.2 - (p.2 - m.2) = m.2 := sub_sub_cancel _ _
    have hs : shiftPerm m.2 p = (p.1, p.2 - m.2) := rfl
    rw [hs]
    simp only [Negacyclic.nega, e, Smoothing.red, mono, Pi.single_eq_same]
    split_ifs <;> simp
  · intro j _ hj
    have : p.2 - j ≠ m.2 := fun h => hj (by rw [← h, sub_sub_cancel])
    simp [Negacyclic.nega, Smoothing.red, mono, Pi.single_eq_of_ne this]
  · simp

theorem mulG_mono_abs (m : Bool × Fin 256) (x : GG) (p : Fin 6 × Fin 256) :
    (mulG (mono m) x p).valMinAbs.natAbs = (x (shiftPerm m.2 p)).valMinAbs.natAbs := by
  rcases mulG_mono m x p with h | h <;> rw [h]
  exact ZMod.natAbs_valMinAbs_neg _

end Whiteout.Base.Good
end
