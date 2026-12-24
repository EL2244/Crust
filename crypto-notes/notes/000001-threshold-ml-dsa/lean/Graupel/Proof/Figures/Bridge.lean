import Common.Dist
import Shared.Gauss.Hints.HintRingGraupel
open Common
noncomputable section
namespace Graupel.Proof.Figures
open Classical Finset Real
open scoped ENNReal
open Shared.F3Graupel.Ring (Ix Vq Abar)
variable {α β S : Type}

def ix : Vec 5 S × Vec 6 S ≃ (Ix 6 5 → S) where
  toFun x := Sum.elim (fun p => x.1 (finProdFinEquiv p)) fun p => x.2 (finProdFinEquiv p)
  invFun z := (fun i => z (.inl (finProdFinEquiv.symm i)), fun i => z (.inr (finProdFinEquiv.symm i)))
  left_inv x := by ext i <;> simp
  right_inv z := by funext i; cases i <;> simp
@[simp] theorem ix_inl (x : Vec 5 S × Vec 6 S) (p) : ix x (.inl p) = x.1 (finProdFinEquiv p) := rfl
@[simp] theorem ix_inr (x : Vec 5 S × Vec 6 S) (p) : ix x (.inr p) = x.2 (finProdFinEquiv p) := rfl
theorem ix_add [Add S] (x y : Vec 5 S × Vec 6 S) : ix (x + y) = ix x + ix y := by funext i; cases i <;> rfl
def vq : Vec 6 Fq ≃+ Vq 6 where
  toFun w p := w (finProdFinEquiv p)
  invFun g i := g (finProdFinEquiv.symm i)
  left_inv w := by funext i; simp
  right_inv g := by funext p; simp
  map_add' _ _ := rfl
abbrev abar (A : Mat) : (Ix 6 5 → ℤ) →+ Vq 6 := Abar (k := 6) (l := 5) A
theorem vq_image (A : Mat) (x : Pair) : vq (Common.image A x) = abar A (ix x) := by
  funext ⟨r, i⟩
  rw [abar, Shared.F3Graupel.Ring.Abar_apply]
  show Mat.app A (modq x.1) (finProdFinEquiv (r, i)) + modq x.2 (finProdFinEquiv (r, i)) = _
  have h1 : (finProdFinEquiv (r, i) : Fin (6 * 256)).divNat = r := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, i))
  have h2 : (finProdFinEquiv (r, i) : Fin (6 * 256)).modNat = i := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, i))
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [Mat.app, h1, h2, ringMul]
  exact (Fintype.sum_prod_type fun c : Fin 5 × Fin 256 =>
    Smoothing.nega (A r c.1) i c.2 * ((x.1 (finProdFinEquiv c) : ℤ) : Fq)).symm
theorem image_eq_iff (A : Mat) (x : Pair) (w : Vec 6 Fq) : Common.image A x = w ↔ abar A (ix x) = vq w := by
  rw [← vq_image, vq.apply_eq_iff_eq]
theorem image_add (A : Mat) (x y : Pair) : Common.image A (x + y) = Common.image A x + Common.image A y :=
  vq.injective (by rw [map_add, vq_image, vq_image, vq_image, ix_add, map_add])
attribute [local instance 2000] Classical.propDecidable in
theorem tsum_coset (A : Mat) (w : Vec 6 Fq) (f : (Ix 6 5 → ℤ) → ℝ≥0∞) :
    ∑' x : Pair, (if Common.image A x = w then f (ix x) else 0) = ∑' z, if abar A z = vq w then f z else 0 := by
  rw [← ix.tsum_eq]; exact tsum_congr fun x => by rw [image_eq_iff]

theorem total_of_prop {p : PMF α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, p x = c * f x) :
    c * ∑' x, f x = 1 := by rw [← ENNReal.tsum_mul_left, ← tsum_congr h, p.tsum_coe]
theorem given_apply {p : PMF α} {E : α → Prop} (h : ∃ x, E x ∧ p x ≠ 0) (x : α) :
    given p E x = (∑' y, if E y then p y else 0)⁻¹ * if E x then p x else 0 := by
  have h' : ∃ x ∈ {x | E x}, x ∈ p.support := h
  rw [given, dif_pos h', PMF.filter_apply, mul_comm]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
theorem bind_pair_apply (p : PMF α) (k : α → PMF β) (x : α) (y : β) :
    (p.bind fun x => (k x).map (x, ·)) (x, y) = p x * k x y := by
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [eq_comm]
  · intro x' hx; rw [PMF.map_apply]; simp [Ne.symm hx]

theorem pair_apply (p : PMF α) (q : PMF β) (x : α × β) : (do pure (← p, ← q) : PMF (α × β)) x = p x.1 * q x.2 :=
  bind_pair_apply p (fun _ => q) x.1 x.2

end Graupel.Proof.Figures
