import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Defs
import Common.Laws
import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Rime.Model.Functions
import Common.Hops.Game
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Proof.Figures.Defs
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hybrids.Defs
import Rime.Proof.Lemmas.Renyi.Resp
-- A copy of `Rime.Mldsa87.Proof.Figures.Bridge`, cut to what is used here, with no constant changed.
open Common Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
variable {α β S : Type}

def ix : Vec 7 S × Vec 8 S ≃ (Ix 8 7 → S) where
  toFun x := Sum.elim (fun p => x.1 (finProdFinEquiv p)) fun p => x.2 (finProdFinEquiv p)
  invFun z := (fun i => z (.inl (finProdFinEquiv.symm i)), fun i => z (.inr (finProdFinEquiv.symm i)))
  left_inv x := by ext i <;> simp
  right_inv z := by funext i; cases i <;> simp
@[simp] theorem ix_inl (x : Vec 7 S × Vec 8 S) (p) : ix x (.inl p) = x.1 (finProdFinEquiv p) := rfl
@[simp] theorem ix_inr (x : Vec 7 S × Vec 8 S) (p) : ix x (.inr p) = x.2 (finProdFinEquiv p) := rfl
def vq : Vec 8 Fq ≃+ Vq 8 where
  toFun w p := w (finProdFinEquiv p)
  invFun g i := g (finProdFinEquiv.symm i)
  left_inv w := by funext i; simp
  right_inv g := by funext p; simp
  map_add' _ _ := rfl
abbrev abar (A : Mat) : (Ix 8 7 → ℤ) →+ Vq 8 := Abar (k := 8) (l := 7) A
theorem vq_image (A : Mat) (x : Pair) : vq (image A x) = abar A (ix x) := by
  funext ⟨r, i⟩
  rw [abar, Ring.Abar_apply]
  show Mat.app A (modq x.1) (finProdFinEquiv (r, i)) + modq x.2 (finProdFinEquiv (r, i)) = _
  have h1 : (finProdFinEquiv (r, i) : Fin (8 * 256)).divNat = r := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, i))
  have h2 : (finProdFinEquiv (r, i) : Fin (8 * 256)).modNat = i := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, i))
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [Mat.app, h1, h2, ringMul]
  exact (Fintype.sum_prod_type fun c : Fin 7 × Fin 256 =>
    Smoothing.nega (A r c.1) i c.2 * ((x.1 (finProdFinEquiv c) : ℤ) : Fq)).symm
theorem image_eq_iff (A : Mat) (x : Pair) (w : Vec 8 Fq) : image A x = w ↔ abar A (ix x) = vq w := by
  rw [← vq_image, vq.apply_eq_iff_eq]
end Rime.Mldsa87.Constants
