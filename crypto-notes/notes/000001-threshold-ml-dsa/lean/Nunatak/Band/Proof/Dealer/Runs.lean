import Nunatak.Band.Proof.Dealer.Coords
import Nunatak.Band.Proof.Signs
import Nunatak.Band.Proof.Coeff
import Common.Regularity.Proof.CellsPieces
/-! # The real and the flat view of the dealer as the view at draws of the ideal run

The real attempt is the ideal run at `e = 0`. The flat view reads the hidden dither as the residue
`w₁ + ψ' - u'_A - u'_B` modulo 16, which is its true value wherever `ψ'` lies in `[3264, q - 3264)`. The view reads the
dither of a coefficient only where its coarse or its fine arc is inside, and then `ψ'` lies in the arc, so the flat
view equals the view of the ideal run with the true dither. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- A coefficient's marks read its dither only where one of its arcs is inside. -/
theorem rMark_uC {w1 : ZMod 16} {δ uC uC' : ℤ} {base vA vB : Fq}
    (h17 : InsideR (arcOf 17 base vA vB) → uC = uC') (h6 : InsideR (arcOf 6 base vA vB) → uC = uC') :
    rMark w1 δ uC base vA vB = rMark w1 δ uC' base vA vB := by
  by_cases hc : InsideR (arcOf 17 base vA vB)
  · rw [h17 hc]
  by_cases hf : InsideR (arcOf 6 base vA vB)
  · rw [h6 hf]
  simp only [rMark, inBandR, hc, hf, not_false_eq_true, true_or, if_true, false_and]

/-- A value whose arc is inside lies in `[3264, q - 3264)`. -/
theorem val_of_insideR {w : ℕ} {base vA vB : Fq} (h : InsideR (arcOf w base vA vB)) :
    3264 ≤ (base + vA + vB).val ∧ (base + vA + vB).val < q - 3264 := by
  unfold InsideR at h
  have m := arc_mem base vA vB _ _ (cell_mem w vA).1 (cell_mem w vA).2 (cell_mem w vB).1 (cell_mem w vB).2
    (by unfold arcOf at h; omega)
  unfold arcOf at h
  constructor <;> omega

/-- The value of a point of the commitment, modulo 16, is its dither. -/
theorem x'Of_val_mod (K : Piece) (w : Vec 6 Fq) (u : Dither) (k : Fin (6 * 256)) :
    (x'Of K w u k).val % 16 = (u k : ℕ) := by
  have hu := (u k).isLt
  have e : x'Of K w u k = ((16 * (w k).val + (u k : ℕ) + (if K = 2 then 8 * G else 0) : ℕ) : ZMod (16 * q)) := by
    simp only [x'Of]
    split_ifs <;> push_cast <;> ring
  rw [e, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Dvd.intro q rfl)]
  have hG : G = 523776 := rfl
  split_ifs <;> omega

/-- **The residue is the hidden dither** where `ψ'` lies in `[3264, q - 3264)`. -/
theorem residue_eq (x1 x2 x3 : ZMod (16 * q)) {u1 u2 u3 : ℕ} (h1 : x1.val % 16 = u1) (h2 : x2.val % 16 = u2)
    (h3 : x3.val % 16 = u3) (_hu : u3 < 16) {psi' : Fq} {e : ℤ}
    (hpsi : psi' = ((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 3264 ≤ psi'.val) (h : psi'.val < q - 3264) :
    (((rnd 16 16 x1 x2 x3).val : ℤ) + psi'.val - u1 - u2) % 16 = u3 := by
  obtain ⟨t, ht⟩ := Band.psi'_rem x1 x2 x3 hpsi e0 e1 l h
  simp only [q] at *
  omega

variable {H : Bytes → Out} {mu : Bytes} {A : Mat} {s : Pair} {n : Named}

/-- **The real attempt shows the dealer the view of the ideal run at `e = 0`.** -/
theorem settle_true (hJ : n.J = 2) (x : NoncePiece) (u : Dither) :
    (settleOut H A s n x u n.offsets mu).1.1 =
      seenTrue H mu A s n (viewE H mu A s (update n.X n.J x) (update n.u n.J u) n.J 0) u := by
  have h2 : (update n.u 2 u) 2 = u := update_self _ _ _
  simp only [settleOut, seenTrue, viewE, highE_zero, commitE_zero, cOf_eq, hJ, h2]

/-- **The flat view is the view of the ideal run with the true dither.** -/
theorem flat_true (hJ : n.J = 2) (hs : size s.2 ≤ 4) (x : NoncePiece) (e : Vec 6 Fq) (u : Dither) :
    flatSeen H mu A (image A s) n (viewE H mu A s (update n.X n.J x) (update n.u n.J u) n.J e) n.offsets =
      seenTrue H mu A s n (viewE H mu A s (update n.X n.J x) (update n.u n.J u) n.J e) u := by
  unfold flatSeen seenTrue
  rw [if_pos hJ]
  simp only [hJ]
  rw [seen_eq, seen_eq]
  refine seenOf_congr rfl rfl (funext fun k => ?_)
  simp only [rMarks]
  set v := viewE H mu A s (update n.X 2 x) (update n.u 2 u) 2 e with hv
  set r := n.parts A (Gyre.Online.cOf H mu v.1) v with hr
  have hsum : ((sharedOf (image A s) (Gyre.Online.cOf H mu v.1) r n.offsets v.1 (ditherInt u)).base.2 k +
      (sentOf r n.offsets 0).2 k + (sentOf r n.offsets 1).2 k) = v.2.1 k := by
    have := congrArg (fun z : ModPair => z.2 k) (base_add_sent (image A s) (Gyre.Online.cOf H mu v.1) r n.offsets v.1
      (ditherInt u))
    simp only [Prod.snd_add, Pi.add_apply] at this
    rw [this, hr, sum_parts]
  have key : InsideR (arcOf 17 ((sharedOf (image A s) (Gyre.Online.cOf H mu v.1) r n.offsets v.1 (ditherInt u)).base.2 k)
        ((sentOf r n.offsets 0).2 k) ((sentOf r n.offsets 1).2 k)) ∨
      InsideR (arcOf 6 ((sharedOf (image A s) (Gyre.Online.cOf H mu v.1) r n.offsets v.1 (ditherInt u)).base.2 k)
        ((sentOf r n.offsets 0).2 k) ((sentOf r n.offsets 1).2 k)) →
      (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k) % 16 = ditherInt u k := by
    intro hin
    have hval : 3264 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - 3264 := by
      rw [← hsum]
      rcases hin with h | h
      · exact val_of_insideR h
      · exact val_of_insideR h
    obtain ⟨m, hm, hm1⟩ := Common.Regularity.small_key (H (Gyre.Online.ctOf H mu v.1)) hs k
    have hpsi : v.2.1 k = ((((commitE A (update n.X 2 x) (update n.u 2 u) 2 e 0 k).val +
        (commitE A (update n.X 2 x) (update n.u 2 u) 2 e 1 k).val +
        (commitE A (update n.X 2 x) (update n.u 2 u) 2 e 2 k).val : ℕ)) : Fq) - 16 * (m : Fq) := by
      rw [hv]
      simp only [viewE, psi'Of, Fin.sum_univ_three]
      rw [← hm]
      push_cast
      rfl
    have hu0 : (update n.u 2 u) 0 = n.u 0 := update_of_ne (by decide) _ _
    have hu1 : (update n.u 2 u) 1 = n.u 1 := update_of_ne (by decide) _ _
    have hu2 : (update n.u 2 u) 2 = u := update_self _ _ _
    have r0 := x'Of_val_mod 0 (wOf A 0 (gOf (update n.X 2 x)) (update n.X 2 x 0) (if (0 : Fin 3) = 2 then -e else 0))
      (update n.u 2 u 0) k
    have r1 := x'Of_val_mod 1 (wOf A 1 (gOf (update n.X 2 x)) (update n.X 2 x 1) (if (1 : Fin 3) = 2 then -e else 0))
      (update n.u 2 u 1) k
    have r2 := x'Of_val_mod 2 (wOf A 2 (gOf (update n.X 2 x)) (update n.X 2 x 2) (if (2 : Fin 3) = 2 then -e else 0))
      (update n.u 2 u 2) k
    rw [hu0] at r0
    rw [hu1] at r1
    rw [hu2] at r2
    have res := residue_eq _ _ _ r0 r1 r2 (u k).isLt hpsi (by have := abs_le.1 hm1; omega)
      (by have := abs_le.1 hm1; omega) hval.1 hval.2
    simp only [ditherInt]
    rw [← res]
    rfl
  exact rMark_uC (fun h => key (Or.inl h)) (fun h => key (Or.inr h))

end Nunatak.Band.Dealer
