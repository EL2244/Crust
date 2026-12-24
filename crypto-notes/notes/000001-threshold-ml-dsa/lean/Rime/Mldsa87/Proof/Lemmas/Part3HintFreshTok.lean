import Rime.Mldsa87.Proof.Lemmas.Part3TokLin
import Rime.Mldsa87.Proof.Lemmas.TokenRingSpec
open Rime.Lemmas.Tokens

open scoped BigOperators Matrix Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Ring
open Matrix
open Common (Fq)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Binding (Cmat Budget resid resid_psd)
open Rime.Lemmas.Binding.Ring (SpecOk cR nega_cast blk_bound quad)
open Rime.Lemmas.CommitReveal.I (bd bd_mulVec)

section general
variable {k l : ℕ} {Cl Kt : Type} [Fintype Cl] [DecidableEq Cl] [Fintype Kt] [DecidableEq Kt]

theorem Cmat_inl {U1 : Type} (P : U1 → Cl → Fin 256 → ℤ) (u : Kt → U1) (x : Cl × Ix k l → ℝ) (a : Kt)
    (p : Fin l × Fin 256) :
    (Cmat (fun w i => mulZ k l (P w i)) u *ᵥ x) (a, .inl p)
      = ∑ i, rmul (cR (P (u a) i)) (fun j => x (i, .inl (p.1, j))) p.2 := by
  simp only [Matrix.mulVec, dotProduct, Cmat, Fintype.sum_prod_type (α₁ := Cl), Fintype.sum_sum_type, mulZ,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (bd_mulVec (cR (P (u a) i)) (fun q => x (i, .inl q)) p)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [bd]
  split_ifs <;> simp [nega_cast]

theorem Cmat_inr {U1 : Type} (P : U1 → Cl → Fin 256 → ℤ) (u : Kt → U1) (x : Cl × Ix k l → ℝ) (a : Kt)
    (p : Fin k × Fin 256) :
    (Cmat (fun w i => mulZ k l (P w i)) u *ᵥ x) (a, .inr p)
      = ∑ i, rmul (cR (P (u a) i)) (fun j => x (i, .inr (p.1, j))) p.2 := by
  simp only [Matrix.mulVec, dotProduct, Cmat, Fintype.sum_prod_type (α₁ := Cl), Fintype.sum_sum_type, mulZ,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (bd_mulVec (cR (P (u a) i)) (fun q => x (i, .inr q)) p)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [bd]
  split_ifs <;> simp [nega_cast]

theorem budget_of_specOk {U1 : Type} (P : U1 → Cl → Fin 256 → ℤ) (u : Kt → U1) {lam v1 v2 : ℝ}
    (h1 : 0 < v1) (h2 : 0 < v2) (h : SpecOk (fun a => P (u a)) lam) :
    Budget (fun w i => mulZ k l (P w i)) (blk k l v1 v2) lam u := by
  have hv := blk_pos (k := k) (l := l) h1 h2
  have hinv : (Matrix.diagonal fun p : Kt × Ix k l => blk k l v1 v2 p.2)⁻¹
      = Matrix.diagonal fun p : Kt × Ix k l => (blk k l v1 v2 p.2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    exact mul_inv_cancel₀ (hv p.2).ne'
  unfold Budget Hints.Dl
  rw [hinv]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine (Matrix.isHermitian_diagonal _).sub ?_
    have := Matrix.isHermitian_conjTranspose_mul_mul (Cmat (fun w i => mulZ k l (P w i)) u)
      (Matrix.isHermitian_diagonal fun p : Kt × Ix k l => (blk k l v1 v2 p.2)⁻¹)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, quad, sub_nonneg]
    have e : x ⬝ᵥ ((Matrix.diagonal fun q : Cl × Ix k l => lam / blk k l v1 v2 q.2) *ᵥ x)
        = ∑ q : Cl × Ix k l, lam / blk k l v1 v2 q.2 * x q ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Cmat_inl, Cmat_inr, blk_inl, blk_inr]
    exact add_le_add (blk_bound h h1 fun i p => x (i, .inl p)) (blk_bound h h2 fun i p => x (i, .inr p))

theorem resid2_psd {U1 : Type} (P : U1 → Cl → Fin 256 → ℤ) (w : Wd (Ix k l)) {f1 f2 h1 h2 lam : ℝ}
    (hsf : w.sf = blk k l f1 f2) (hsh : w.sh = blk k l h1 h2) (hl : 0 < lam)
    (hb1 : lam * h1 ^ 2 ≤ f1 ^ 2 - 9) (hb2 : lam * h2 ^ 2 ≤ f2 ^ 2 - 9) (u : Kt → U1)
    (h : SpecOk (fun a => P (u a)) lam) :
    (resid2 w (fun x i => mulZ k l (P x i)) u).PosSemidef := by
  set v : Ix k l → ℝ := fun i => w.sf i ^ 2 - 9 with hvdef
  have hv : ∀ i, 0 < v i := fun i => by
    have := w.sf_gt i; simp only [hvdef]; nlinarith
  have p1 : 0 < (if 0 < l then f1 ^ 2 - 9 else (1 : ℝ)) := by
    split_ifs with hl'
    · have := hv (.inl (⟨0, hl'⟩, 0)); simpa [hvdef, hsf] using this
    · norm_num
  have p2 : 0 < (if 0 < k then f2 ^ 2 - 9 else (1 : ℝ)) := by
    split_ifs with hk'
    · have := hv (.inr (⟨0, hk'⟩, 0)); simpa [hvdef, hsf] using this
    · norm_num
  have hvblk : v = blk k l (if 0 < l then f1 ^ 2 - 9 else 1) (if 0 < k then f2 ^ 2 - 9 else 1) := by
    funext i
    rcases i with ⟨r, j⟩ | ⟨r, j⟩
    · simp [hvdef, hsf, r.pos]
    · simp [hvdef, hsf, r.pos]
  have hB : Budget (fun x i => mulZ k l (P x i)) v lam u := by
    rw [hvblk]; exact budget_of_specOk P u p1 p2 h
  have hres := resid_psd hv hl hB
  have hD : (diagonal fun q : Cl × Ix k l => v q.2 / lam - w.sh q.2 ^ 2).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun q => ?_
    rw [sub_nonneg, le_div_iff₀ hl]
    rcases q with ⟨i, ⟨r, j⟩ | ⟨r, j⟩⟩
    · simp only [hvdef, hsf, hsh, blk_inl]; linarith
    · simp only [hvdef, hsf, hsh, blk_inr]; linarith
  have e : resid2 w (fun x i => mulZ k l (P x i)) u =
      resid (fun x i => mulZ k l (P x i)) v lam u + Cmat (fun x i => mulZ k l (P x i)) u *
        diagonal (fun q : Cl × Ix k l => v q.2 / lam - w.sh q.2 ^ 2) * (Cmat (fun x i => mulZ k l (P x i)) u)ᵀ := by
    rw [show (diagonal fun q : Cl × Ix k l => v q.2 / lam - w.sh q.2 ^ 2) =
        diagonal (fun q : Cl × Ix k l => v q.2 / lam) - diagonal (fun q : Cl × Ix k l => w.sh q.2 ^ 2) from
        (Matrix.diagonal_sub _ _).symm, Matrix.mul_sub, Matrix.sub_mul]
    simp only [resid2, resid]
    abel
  rw [e]
  have := hD.mul_mul_conjTranspose_same (Cmat (fun x i => mulZ k l (P x i)) u)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact hres.add this

end general

end Rime.Lemmas.Ring
