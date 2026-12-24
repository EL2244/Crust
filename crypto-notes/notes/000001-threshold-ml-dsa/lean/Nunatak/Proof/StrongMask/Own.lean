import Nunatak.Proof.StrongMask.Erase
/-! # An accepted attempt's own signature is near it

If an attempt passes and the forgery is its own message and signature, the mask that the forgery implies for the hidden
piece is the hidden piece's mask, and `A m - b` is its `m'`. Both are short, so the forgery is near the attempt (Lemma 2's
identities). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem own_near (H : Bytes → Out) (pk : PK) (A : Mat) (s : Pair) (hs : Gyre.Online.Short s) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (n : ℕ) (msg : Bytes) (stops : Bool) (o : Bytes × Sig)
    (h : triple ⟨n, msg, X, P, (settleOut H A s J X P (Gyre.Online.muOf H pk msg)).1.1,
      (settleOut H A s J X P (Gyre.Online.muOf H pk msg)).1.2, (settleOut H A s J X P (Gyre.Online.muOf H pk msg)).2,
      stops⟩ o) :
    nearP H pk A J ⟨n, msg, X, P, (settleOut H A s J X P (Gyre.Online.muOf H pk msg)).1.1,
      (settleOut H A s J X P (Gyre.Online.muOf H pk msg)).1.2, (settleOut H A s J X P (Gyre.Online.muOf H pk msg)).2,
      stops⟩ (maskImage A (P J)) o := by
  obtain ⟨hrel, hmsg, hsig⟩ := h
  simp only at hrel hmsg hsig
  unfold settleOut at hrel hsig ⊢
  dsimp only at hrel hsig ⊢
  split_ifs at hrel hsig ⊢ with ok
  set mu := Gyre.Online.muOf H pk msg
  set c := cOf H mu (w1Of (commit A X P))
  have F := facts (c := c) (Gyre.Online.bounds _ hs _) ok
  have hz : o.2 = ⟨ctOf H mu (w1Of (commit A X P)), nonceOf X P + scale c (modq s.1),
      makeHint (-scale c (modq (low (Common.image A s))))
      (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (Common.image A s))))⟩ := by
    rw [← Option.some.inj hsig]; exact F.signature_eq _
  have hm : (fun i => ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G -
      (∑ K ∈ univ.erase J, maskOf (P K) i) - centred o.2.z i) = maskOf (P J) := by
    funext i
    have e := F.psi i
    rw [hz]
    have hsum : maskSum P i = maskOf (P J) i + ∑ K ∈ univ.erase J, maskOf (P K) i :=
      (Finset.add_sum_erase univ (fun K => maskOf (P K) i) (mem_univ J)).symm
    have hd : ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i : ℤ) =
        8 * (centred (nonceOf X P + scale c (modq s.1)) i + maskSum P i + G) := by linarith
    rw [hd, Int.mul_ediv_cancel_left _ (by norm_num), hsum]
    ring
  have hb : A.app (modq (maskOf (P J))) - maskImage A (P J) = modq (mask'Of (P J)) := by
    simp only [maskImage, Common.image, modq_neg]
    abel
  have hc : centred (modq (mask'Of (P J))) = mask'Of (P J) := by
    refine centred_modq _ (size_le_iff_abs.2 fun k => ?_)
    have := mask'_range (P J) k
    rw [abs_le]; constructor <;> norm_num [q] <;> omega
  simp only [nearP]
  refine ⟨hmsg.symm, by rw [hz], ?_, ?_⟩
  · intro i
    have := congrFun hm i
    rw [this]
    exact mask_range (P J) i
  · intro k
    have := congrArg (fun m : Vec 5 ℤ => centred (A.app (modq m) - maskImage A (P J)) k) hm
    rw [this, hb, hc]
    exact mask'_range (P J) k

end Nunatak
