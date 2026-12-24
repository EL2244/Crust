import Stateless.Statement
import Stateless.Proof.Signs.Facts
/-! # Some pieces sign, under every hash, matrix and short key

A witness for `CanComplete`. Put `8G` in piece 0 of every coefficient of the nonce and zero in the others, and take zero masks
and zero dithers in every attempt piece. The rounding is then `g = 0`, the nonce is `y = 8G/8 - G = 0`, and the pieces of the
commitment and the shift sum to `8G` modulo `q`, near `q/2`. So `w₁ = 0`, `ψ' = 8G - 16 c s₂` and `ψ = 8G + 8 c s₁` lie deep
inside the windows of the test, and no coefficient takes a hint, whatever the challenge. -/
noncomputable section
namespace Stateless.Sessions
namespace Honest
open Classical Function Common
open Finset hiding image
open Nunatak (G NoncePiece View index top dither ctOf cOf)
open scoped BigOperators

/-- An attempt piece with zero masks and zero dithers. -/
def pieceZ : AttemptPiece := (fun _ => 126, fun _ => 9, fun _ => 0)
/-- The nonce pieces: `8G` in piece 0 at each coefficient, and zero in the others. -/
def nonceZ : Party → NoncePiece := fun j _ => if j = 0 then ((8 * G : ℕ) : ZMod (8 * q)) else 0

theorem maskOf_Z : maskOf pieceZ = 0 := by funext i; simp [maskOf, pieceZ]
theorem mask'Of_Z : mask'Of pieceZ = 0 := by funext k; simp [mask'Of, pieceZ]
theorem maskImage_Z (A : Mat) : maskImage A pieceZ = 0 := by
  simp [maskImage, image, maskOf_Z, mask'Of_Z, modq_zero, app_zero]

theorem val_8G : (((8 * G : ℕ) : ZMod (8 * q))).val = 8 * G := by
  rw [ZMod.val_natCast]; simp only [G, q]

theorem gOf_Z : gOf nonceZ = 0 := by
  funext i
  simp only [gOf, roundNonce, index, nonceZ, Fin.sum_univ_four, Pi.zero_apply]
  simp only [show ((1 : Party) = 0) = False by decide, show ((2 : Party) = 0) = False by decide,
    show ((3 : Party) = 0) = False by decide, if_true, if_false, ZMod.val_zero, val_8G]
  simp only [G, q]; norm_num

theorem top_Z (j : Party) : top (nonceZ j) = fun _ => if j = 0 then (G : ℤ) else 0 := by
  funext i
  by_cases h : j = 0
  · subst h; simp only [top, nonceZ, if_true, val_8G]; simp [G]
  · simp [top, nonceZ, h]

theorem nonce_Z : nonceOf nonceZ (fun _ => pieceZ) = 0 := by
  funext i
  simp only [nonceOf, gOf_Z, Pi.zero_apply, ZMod.val_zero, maskOf_Z, top_Z, Fin.sum_univ_four]
  simp [modq]

theorem mask'Sum_Z : mask'Sum (fun _ : Party => pieceZ) = 0 := by funext k; simp [mask'Sum, mask'Of_Z]
theorem dither'_Z (k : Fin (6 * 256)) : (pieceZ.2.2 k : ℕ) = 0 := rfl

theorem int_val_of {z : ℤ} (h0 : 0 ≤ z) (h1 : z < q) : (((z : Fq)).val : ℤ) = z := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

/-- One coefficient of the commitment: four pieces `16 W_j` and the shift `16 W₀ + 8G`, with `Σ W_j + W₀ = 0` in `ℤ/q`, have
rounding zero and sum to `8G` modulo `q`. -/
theorem w_coeff (W : Party → Fq) (W0 : Fq) (hsum : ∑ j, W j + W0 = 0) (x : Party → ZMod (16 * q)) (x0 : ZMod (16 * q))
    (hx : ∀ j, (x j).val = (16 * (W j).val + 0) % (16 * q)) (hx0 : x0.val = (16 * W0.val + 8 * G) % (16 * q)) :
    (roundW x0 x).val = 0 ∧ (((x0.val + ∑ j, (x j).val : ℕ) : Fq)) = ((8 * G : ℕ) : Fq) := by
  have hv : ∀ j, (x j).val = 16 * (W j).val := fun j => by
    rw [hx j, add_zero]; exact Nat.mod_eq_of_lt (by have := ZMod.val_lt (W j); simp only [q] at *; omega)
  have hw0 := ZMod.val_lt W0
  obtain ⟨d, hd, hv0⟩ : ∃ d : ℕ, d ≤ 1 ∧ x0.val + 16 * q * d = 16 * W0.val + 8 * G := by
    by_cases c : 16 * W0.val + 8 * G < 16 * q
    · exact ⟨0, by omega, by rw [hx0, Nat.mod_eq_of_lt c]; ring⟩
    · refine ⟨1, le_rfl, ?_⟩
      rw [hx0, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by simp only [G, q] at *; omega)]
      omega
  obtain ⟨j', hj'⟩ : ∃ j' : ℕ, ∑ j, (W j).val + W0.val = q * j' := by
    have hz : (((∑ j, (W j).val + W0.val : ℕ) : ZMod q)) = 0 := by
      push_cast; simp only [ZMod.natCast_zmod_val]; exact hsum
    exact (ZMod.natCast_eq_zero_iff _ _).1 hz
  have hT : x0.val + ∑ j, (x j).val + 16 * q * d = 8 * G + 16 * q * j' := by
    simp only [hv, ← Finset.mul_sum]
    have := hj'
    nlinarith [hv0, this]
  obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem x0 x
  have hw := ZMod.val_lt (roundW x0 x)
  refine ⟨?_, ?_⟩
  · have h1 : ((x0.val + ∑ j, (x j).val : ℕ) : ℤ) = 8 * G + 16 * q * j' - 16 * q * d := by
      have := congrArg (Nat.cast : ℕ → ℤ) hT; push_cast at this ⊢; linarith
    rw [h1] at hS
    have hw' : ((roundW x0 x).val : ℤ) < 16 := by exact_mod_cast hw
    have hw'' : (0 : ℤ) ≤ (roundW x0 x).val := Int.natCast_nonneg _
    have : ((roundW x0 x).val : ℤ) = 0 := by simp only [G, q] at *; omega
    exact_mod_cast this
  · have h1 : ((x0.val + ∑ j, (x j).val : ℕ) : ℤ) = 8 * G + q * (16 * ((j' : ℤ) - d)) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hT; push_cast at this ⊢; linarith
    have h2 : (((x0.val + ∑ j, (x j).val : ℕ) : ℤ) : Fq) = (((8 * G : ℕ) : ℤ) : Fq) := by
      rw [h1]; push_cast; rw [show (8380417 : Fq) = 0 from q_zero, zero_mul, add_zero]
    exact_mod_cast h2

section Whole
variable (A : Mat)

theorem commit_Z (k : Fin (6 * 256)) : (w1At A nonceZ (fun _ => pieceZ) k).val = 0 ∧
    ((shiftOf A (gOf nonceZ) k).val : Fq) + ∑ j, ((commitOf A nonceZ (fun _ => pieceZ) j k).val : Fq) = ((8 * G : ℕ) : Fq) := by
  have hs := congrFun (sum_w A nonceZ (fun _ => pieceZ)) k
  rw [nonce_Z, mask'Sum_Z, app_zero, modq_zero, add_zero] at hs
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at hs
  have H := w_coeff (fun j => (A.app (modq (top (nonceZ j))) - maskImage A pieceZ) k)
    ((-A.app (modq fun i => 2 * G * ((gOf nonceZ i).val : ℤ) + G)) k) (by rw [add_comm]; exact hs)
    (fun j => commitOf A nonceZ (fun _ => pieceZ) j k) (shiftOf A (gOf nonceZ) k)
    (fun j => by rw [commit_val]; rfl) (by rw [shift_val])
  refine ⟨H.1, ?_⟩
  have := H.2
  push_cast at this
  exact this

variable (H : Bytes → Out) (mu : Bytes) (s : Pair)

theorem passes_Z (hs : Gyre.Online.Short s) :
    Passes (image A s) (cOf H mu (w1At A nonceZ (fun _ => pieceZ)))
      (w1At A nonceZ (fun _ => pieceZ), psi'At A nonceZ (fun _ => pieceZ) (cOf H mu (w1At A nonceZ (fun _ => pieceZ))) s,
        psiAt nonceZ (cOf H mu (w1At A nonceZ (fun _ => pieceZ))) s) := by
  set c := cOf H mu (w1At A nonceZ (fun _ => pieceZ)) with hc
  have hb : Gyre.Online.Bounds c s (image A s) := Gyre.Online.bounds _ hs _
  have hpsi' : ∀ k, ((psi'At A nonceZ (fun _ => pieceZ) c s k).val : ℤ) = 8 * G - 16 * scale c s.2 k := by
    intro k
    have e : psi'At A nonceZ (fun _ => pieceZ) c s k = ((8 * G - 16 * scale c s.2 k : ℤ) : Fq) := by
      simp only [psi'At]
      rw [(commit_Z A k).2, Gyre.Online.scale_modq_apply]
      push_cast; ring
    have := abs_le.1 (hb.two k)
    rw [e, int_val_of (by simp only [G] at *; omega) (by simp only [G, q] at *; omega)]
  have hpsi : ∀ i, ((psiAt nonceZ c s i).val : ℤ) = 8 * G + 8 * scale c s.1 i := by
    intro i
    have e : psiAt nonceZ c s i = ((8 * G + 8 * scale c s.1 i : ℤ) : Fq) := by
      simp only [psiAt, nonceZ, Fin.sum_univ_four, Gyre.Online.scale_modq_apply]
      simp only [show ((1 : Party) = 0) = False by decide, show ((2 : Party) = 0) = False by decide,
        show ((3 : Party) = 0) = False by decide, if_true, if_false, ZMod.val_zero, val_8G]
      push_cast; ring
    have := abs_le.1 (hb.one i)
    rw [e, int_val_of (by simp only [G] at *; omega) (by simp only [G, q] at *; omega)]
  refine ⟨⟨fun k => ?_, ?_⟩, fun i => ?_⟩
  · have h := hpsi' k
    have := abs_le.1 (hb.two k)
    unfold InLowWindow
    simp only [G, q] at *
    constructor <;> omega
  · unfold FewHints
    dsimp only
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    have h := hpsi' k
    have h0 := (commit_Z A k).1
    have := abs_le.1 (hb.two k)
    have := abs_le.1 (hb.low k)
    rw [h0]
    simp only [G] at *
    omega
  · have h := hpsi i
    have := abs_le.1 (hb.one i)
    unfold InResponseWindow
    simp only [G, q] at *
    constructor <;> omega
end Whole
end Honest

theorem canComplete : CanComplete := by
  intro H A s mu h1 h2
  refine ⟨fun _ _ => (Honest.nonceZ, fun _ _ => Honest.pieceZ), fun a ha => absurd ha (by simp), ?_⟩
  exact Honest.passes_Z A H mu s ⟨h1, h2⟩
end Stateless.Sessions
