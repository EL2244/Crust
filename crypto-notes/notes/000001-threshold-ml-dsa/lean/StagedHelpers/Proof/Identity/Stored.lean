import StagedHelpers.Statement.Identity
import Nunatak.Proof.Hides
import Common.Tools.Ring
/-! # The stored value

The proofs of `Identity`, `StoredHides` and `Solves`. The first is a computation modulo `q` with `16 G = -1`. The second shifts the uniform pair of Nunatak's
`Hides` by a value that the hidden draw does not change. The third subtracts two instances of the first. -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Nunatak
open Nunatak.Protocol (xi xi')

theorem app_nsmul (A : Mat) (n : ℕ) (v : Vec 5 Fq) : A.app (n • v) = n • A.app v := map_nsmul A.lin n v
theorem scale_nsmul {m : ℕ} (c : Chal) (n : ℕ) (v : Vec m Fq) : scale c (n • v) = n • scale c v := map_nsmul (scaleLin Fq m c) n v

/-- A piece of the commitment, read modulo `q`. -/
theorem val_x'Of (K : Piece) (w : Vec 6 Fq) (u : Vec 6 (Fin 16)) (k : Fin (6 * 256)) :
    ((x'Of K w u k).val : Fq) = 16 * w k + (u k).val + if K = 2 then ((8 * G : ℕ) : Fq) else 0 := by
  have e (x : ZMod (16 * q)) : (x.val : Fq) = ZMod.castHom (dvd_mul_left q 16) Fq x := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [e]
  simp only [x'Of, map_add, map_mul, map_natCast, map_ofNat, apply_ite (ZMod.castHom (dvd_mul_left q 16) Fq), map_zero,
    ZMod.natCast_zmod_val]

/-- A point is eight times its top part plus its low digit. -/
theorem xi_eq (x : NoncePiece) : xi x = 8 • modq (top x) + modq fun i => ((dither x i).val : ℤ) := by
  funext i
  simp only [xi, modq, top, dither, Pi.add_apply, Pi.smul_apply, ZMod.val_natCast, Int.cast_natCast, nsmul_eq_mul]
  conv_lhs => rw [← Nat.div_add_mod (x i).val 8]
  push_cast
  rfl

theorem sixteen_G : (16 : Fq) * (G : ℕ) = -1 := by decide +kernel

theorem xi'_eq (A : Mat) (g : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (p : AttemptPiece) :
    xi' A g K x p = 2 • A.app (xi x) + stored A x p + if K = 2 then offset A g else 0 := by
  have h1 : (16 : ℕ) • (modq fun i => top x i - if K = 2 then 2 * G * ((g i).val : ℤ) + G else 0) =
      2 • xi x - 2 • modq (fun i => ((dither x i).val : ℤ)) + if K = 2 then modq fun i => 2 * (g i).val + 1 else 0 := by
    rw [xi_eq]
    funext i
    split_ifs
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [modq, nsmul_eq_mul]
      push_cast
      have := sixteen_G
      push_cast at this
      linear_combination (-(2 * ((g i).val : Fq) + 1)) * this
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
      simp only [modq, nsmul_eq_mul]
      push_cast
      ring
  have h2 : (modq fun i => 8 * maskOf p i + (dither x i).val) = 8 • modq (maskOf p) + modq fun i => ((dither x i).val : ℤ) := by
    funext i
    simp only [modq, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rfl
  have h3 := congrArg A.app h1
  rw [app_nsmul, app_add, app_sub, app_nsmul, app_nsmul, apply_ite A.app, app_zero] at h3
  funext k
  have h4 := congrFun h3 k
  simp only [xi', val_x'Of, wOf, maskImage, Common.image, stored, offset, h2, app_add, app_nsmul, modq_neg]
  split_ifs at h4 ⊢ <;>
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply] at h4 ⊢
    simp only [nsmul_eq_mul, modq] at h4 ⊢
    push_cast at h4 ⊢
    linear_combination h4

/-- The low sum of an attempt is the sum of its pieces `ξ'_K`. -/
theorem lowSum_x's (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) :
    lowSum (x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)) = ∑ K, xi' A (gOf X) K (X K) (P K) := by
  funext k
  simp only [lowSum, Finset.sum_apply]
  rfl
theorem psi'Of_eq (x' : Piece → Vec 6 (ZMod (16 * q))) (c : Chal) (s : Pair) : psi'Of x' c s = lowSum x' - 16 • scale c (modq s.2) := by
  funext k
  simp [psi'Of, lowSum]
theorem psiOf_eq (X : Piece → NoncePiece) (c : Chal) (s : Pair) : psiOf X c s = ∑ K, xi (X K) + 8 • scale c (modq s.1) := by
  funext i
  simp [psiOf, xi, Finset.sum_apply]

theorem storedSum_x's (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) :
    storedSum A X (x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)) = ∑ K, stored A (X K) (P K) := by
  rw [storedSum, lowSum_x's]
  simp only [xi'_eq, sum_add_distrib, sum_ite_eq', mem_univ, if_true, app_sum, smul_sum]
  abel
/-- The second part of `Identity` holds for any three pieces of the commitment. -/
theorem psi'Of_stored (A : Mat) (X : Piece → NoncePiece) (x' : Piece → Vec 6 (ZMod (16 * q))) (s : Pair) (c : Chal) :
    psi'Of x' c s = 2 • A.app (psiOf X c s) - 16 • scale c (image A s) + offset A (gOf X) + storedSum A X x' := by
  rw [psi'Of_eq, psiOf_eq, storedSum, Common.image, scale_add, app_add, app_nsmul, app_scale]
  module

theorem identity : Identity := fun A => ⟨xi'_eq A, fun X P => ⟨storedSum_x's A X P, fun s c => psi'Of_stored A X _ s c⟩⟩

theorem storedHides : StoredHides := by
  intro A J X b u
  refine unif_map_inj (fun y y' h => ?_) card_draw
  refine viewPart_inj (fun _ => 0) A 0 J X b u 0 [] ?_
  simp only [Prod.mk.injEq] at h
  simp only [viewOf, add_zero, h.1, psi'Of_stored A X, h.2]

theorem solves : Solves := by
  intro A r X P s c ψ hA x' h
  have e : (2 : ℕ) • (ψ - psiOf X c s) = 0 := hA _ fun k hk => by
    have h1 := h k hk
    rw [psi'Of_stored A X, storedSum_x's] at h1
    rw [app_nsmul, app_sub]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h1 ⊢
    simp only [nsmul_eq_mul] at h1 ⊢
    linear_combination -h1
  funext i
  have h2 : (2 : Fq) * (ψ i - psiOf X c s i) = 0 := by simpa using congrFun e i
  have h3 : (4190209 : Fq) * 2 = 1 := by decide +kernel
  linear_combination 4190209 * h2 - (ψ i - psiOf X c s i) * h3

end StagedHelpers
