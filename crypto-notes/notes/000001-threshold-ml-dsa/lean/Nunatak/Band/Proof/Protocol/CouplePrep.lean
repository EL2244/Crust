import Nunatak.Band.Proof.Protocol.CoupleOffsets
import Nunatak.Proof.CoverFiber
/-! # The rounding of a uniform hidden piece

The rounding of a uniform hidden nonce piece is uniform, since each rounding has the same number of
pieces. `CouplePrepare`, in the same folder, uses this to couple the preparing step with the
simulator. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-! ## The rounding of a uniform piece is uniform -/

theorem gOf_eq_iff' (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    gOf X = g ↔ ∀ i, Nunatak.rnd3 8 17 (Nunatak.at3 X i) = g i := by
  simp only [funext_iff, gOf, Nunatak.rnd3, Nunatak.at3]

theorem mem_bandFiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) :
    x ∈ Nunatak.fiber 8 17 J X g ↔ gOf (update X J x) = g := by
  rw [Nunatak.mem_fiber, gOf_eq_iff']

theorem card_bandFiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    #{x : NoncePiece | gOf (update X J x) = g} = q ^ 1280 := by
  have h := Nunatak.card_fiber (k := 8) 17 (Or.inl rfl) J X g
  rw [Fintype.card_fin] at h
  have e : (univ.filter fun x : NoncePiece => gOf (update X J x) = g) = Nunatak.fiber 8 17 J X g := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_bandFiber]
  rw [e, h]

/-- **The rounding of a uniform hidden piece is uniform.** -/
theorem unif_gOf (J : Piece) (X : Piece → NoncePiece) :
    (unif NoncePiece).map (fun x => gOf (update X J x)) = unif (Vec 5 (ZMod 8)) := by
  refine PMF.ext fun g => ?_
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : #(univ.filter fun x : NoncePiece => g = gOf (update X J x)) = q ^ 1280 := by
    have e : (univ.filter fun x : NoncePiece => g = gOf (update X J x)) =
        univ.filter fun x : NoncePiece => gOf (update X J x) = g := by
      ext x; simp only [mem_filter, mem_univ, true_and]; exact eq_comm
    rw [e, card_bandFiber J X g]
  rw [hc]
  have h1 : Fintype.card NoncePiece = 8 ^ 1280 * q ^ 1280 := by
    simp [NoncePiece, Vec, ZMod.card, mul_pow]
  have h2 : Fintype.card (Vec 5 (ZMod 8)) = 8 ^ 1280 := by simp [Vec, ZMod.card]
  rw [h1, h2]
  simp only [Nat.cast_mul, Nat.cast_pow]
  have hq : (((q : ℕ) : ℝ≥0∞) ^ 1280) ≠ 0 := pow_ne_zero _ (by norm_num [q])
  have hq' : (((q : ℕ) : ℝ≥0∞) ^ 1280) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have h8 : (((8 : ℕ) : ℝ≥0∞) ^ 1280) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h8' : (((8 : ℕ) : ℝ≥0∞) ^ 1280) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  rw [ENNReal.mul_inv (Or.inl h8) (Or.inl h8'), mul_comm, mul_assoc, ENNReal.inv_mul_cancel hq hq', mul_one]
end Nunatak.Band.Protocol
