import Nunatak.Proof.Signs.Coeff
import Gyre.Online.Proof.LawForward
/-! # What an accepted attempt gives

The per-coefficient steps, put together on the whole vectors. For an attempt whose pieces are all fixed, with a challenge
`c` whose products with the key are short, the test gives the facts of a stock pass on the nonce `y`: `y + c s₁` is the
signature's `z` and is short, `A y` and `A y - c s₂` have the high bits `w₁`, the low bits of `A y - c s₂` are read from
`ψ'` and lie within `γ₂ - β`, and at most 55 coefficients take a hint. Fit's formulas give back `ψ` and `ψ'`. -/
noncomputable section
namespace Nunatak
open Classical Function Common
open Finset hiding image
open Common.Regularity (hi_of lo_of centred_of)
open scoped BigOperators

/-- The three pieces `X'_K` of the commitment of an attempt whose pieces are all fixed. -/
def commit (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : Piece → Vec 6 (ZMod (16 * q)) :=
  x's A X (fun K => maskImage A (P K)) (fun K => dither'Of (P K))

theorem x'Of_val (K : Piece) (w : Vec 6 Fq) (u : Vec 6 (Fin 16)) (k : Fin (6 * 256)) :
    (x'Of K w u k).val = (16 * (w k).val + (u k : ℕ) + if K = 2 then 8 * G else 0) % (16 * q) := by
  have e : x'Of K w u k = ((16 * (w k).val + (u k : ℕ) + if K = 2 then 8 * G else 0 : ℕ) : ZMod (16 * q)) := by
    unfold x'Of; split_ifs <;> push_cast <;> ring
  rw [e, ZMod.val_natCast]

/-- The pieces `W_K` sum to `A y + m'`. -/
theorem sum_w (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) :
    ∑ K, wOf A K (gOf X) (X K) (maskImage A (P K)) = A.app (nonceOf X P) + modq (mask'Sum P) := by
  have hy : nonceOf X P = ((modq fun i => top (X 0) i) - modq (maskOf (P 0))) +
      ((modq fun i => top (X 1) i) - modq (maskOf (P 1))) +
      ((modq fun i => top (X 2) i - (2 * G * ((gOf X i).val : ℤ) + G)) - modq (maskOf (P 2))) := by
    funext i
    simp only [nonceOf, modq, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
    push_cast; ring
  have hm : modq (mask'Sum P) = modq (mask'Of (P 0)) + modq (mask'Of (P 1)) + modq (mask'Of (P 2)) := by
    funext k
    simp only [modq, mask'Sum, Fin.sum_univ_three, Pi.add_apply]
    push_cast; ring
  rw [hy, hm, Fin.sum_univ_three]
  simp only [wOf, maskImage, image, modq_neg, app_add, app_sub, show ¬((0 : Piece) = 2) by decide,
    show ¬((1 : Piece) = 2) by decide, if_false, if_true, sub_zero]
  abel

/-- What an accepted attempt gives (Lemma 2), for its nonce `y`, `z = y + c s₁` and `r = A y - c s₂`, with `w₁` its
rounding, `V = ψ' + w₁ - 8G`, `U` and `U'` the sums of the dithers, and `m` and `m'` the sums of the masks. -/
structure Facts (A : Mat) (s : Pair) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (c : Fin 256 → ℤ) : Prop where
  /-- `z = (ψ + g - U)/8 - G - m` is `y + c s₁`. -/
  read : (fun i => ((((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 : ℤ) : Fq) -
    (G : Fq) - (maskSum P i : Fq)) = nonceOf X P + scale c (modq s.1)
  short : size (centred (nonceOf X P + scale c (modq s.1))) < 524288 - 196
  /-- `ψ = 8 (z + m + G) + U - g` over the integers. -/
  psi : ∀ i, 8 * (centred (nonceOf X P + scale c (modq s.1)) i + maskSum P i + G) +
    ditherSum (fun K => dither (X K)) i - (gOf X i).val = (psiOf X c s i).val
  nonce : highBits (A.app (nonceOf X P)) = w1Of (commit A X P)
  high : highBits (A.app (nonceOf X P) - scale c (modq s.2)) = w1Of (commit A X P)
  /-- The low bits are `(V - U')/16 - m'`. -/
  lowEq : ∀ k, lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k =
    ((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G - dither'Sum P k) / 16 - mask'Sum P k
  /-- They lie between `r⁻ = ⌈(V - 429)/16⌉` and `r⁺ = ⌊(V + 432)/16⌋`. -/
  bracket : ∀ k, -((429 - ((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G : ℤ)) / 16) ≤
      lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k ∧
    lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k ≤
      ((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G + 432 : ℤ) / 16
  small : size (lowBits (A.app (nonceOf X P) - scale c (modq s.2))) < 261888 - 196
  /-- `ψ' = 16 (r + m') + U' + 8G - w₁` over the integers, with `r` the low bits. -/
  psi' : ∀ k, 16 * (lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k + mask'Sum P k) + dither'Sum P k + 8 * G -
    (w1Of (commit A X P) k).val = (psi'Of (commit A X P) c s k).val
  carry : size (centred (scale c (modq (low (image A s))))) < 261888
  /-- At most 55 coefficients take a hint. -/
  few : #{k | highBits (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image A s)))) k ≠
    w1Of (commit A X P) k} ≤ 55

section
variable {A : Mat} {s : Pair} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ}

theorem mask_range (p : AttemptPiece) (i : Fin (5 * 256)) : -171 ≤ maskOf p i ∧ maskOf p i ≤ 170 := by
  have := (p.1 i).isLt
  simp only [maskOf]; omega
theorem mask'_range (p : AttemptPiece) (k : Fin (6 * 256)) : -9 ≤ mask'Of p k ∧ mask'Of p k ≤ 8 := by
  have := (p.2.1 k).isLt
  simp only [mask'Of]; omega

/-- Steps (i) and (ii) on coefficient `i`. -/
theorem z_coeff {i} (hb : Gyre.Online.Bounds c s (image A s)) (h3 : 1696 ≤ (psiOf X c s i).val)
    (h3' : (psiOf X c s i).val < q - 1696) :
    let a : ℤ := ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G - maskSum P i
    a ≤ 524077 ∧ -524076 ≤ a ∧ (nonceOf X P + scale c (modq s.1)) i = a ∧
      8 * (a + maskSum P i + G) + ditherSum (fun K => dither (X K)) i - (gOf X i).val = (psiOf X c s i).val := by
  have he := abs_le.1 (hb.one i)
  have hpsi : psiOf X c s i =
      (((X 0 i).val + (X 1 i).val + (X 2 i).val : ℕ) : Fq) + 8 * ((scale c s.1 i : ℤ) : Fq) := by
    simp only [psiOf, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
  have hm : maskSum P i = maskOf (P 0) i + maskOf (P 1) i + maskOf (P 2) i := Fin.sum_univ_three _
  have m0 := mask_range (P 0) i
  have m1 := mask_range (P 1) i
  have m2 := mask_range (P 2) i
  have H := nonce_z (X 0 i) (X 1 i) (X 2 i) hpsi he.1 he.2 h3 h3' (m := maskSum P i) (by omega) (by omega)
  dsimp only at H
  obtain ⟨z1, z0, e8, n, hn⟩ := H
  have hU : ditherSum (fun K => dither (X K)) i =
      (((X 0 i).val % 8 : ℕ) : ℤ) + (((X 1 i).val % 8 : ℕ) : ℤ) + (((X 2 i).val % 8 : ℕ) : ℤ) := by
    simp only [ditherSum, dither, Fin.sum_univ_three, ZMod.val_natCast]
  have hg : ((gOf X i).val : ℤ) = ((rnd 8 16 (X 0 i) (X 1 i) (X 2 i)).val : ℤ) := rfl
  have hs : ∑ K, (top (X K) i - maskOf (P K) i) =
      (((X 0 i).val / 8 : ℕ) : ℤ) + (((X 1 i).val / 8 : ℕ) : ℤ) + (((X 2 i).val / 8 : ℕ) : ℤ) - maskSum P i := by
    rw [Fin.sum_univ_three, hm]; simp only [top]; ring
  have hy : (nonceOf X P + scale c (modq s.1)) i =
      ((∑ K, (top (X K) i - maskOf (P K) i) - 2 * G * ((gOf X i).val : ℤ) - G + scale c s.1 i : ℤ) : Fq) := by
    rw [Pi.add_apply, Gyre.Online.scale_modq_apply, Int.cast_add]; rfl
  dsimp only
  refine ⟨by omega, by omega, ?_, by omega⟩
  have key : ∑ K, (top (X K) i - maskOf (P K) i) - 2 * G * ((gOf X i).val : ℤ) - G + scale c s.1 i =
      ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G - maskSum P i + 8380417 * n := by
    simp only [G, q, Nat.cast_ofNat] at hn hg ⊢; omega
  rw [hy, key]
  push_cast
  rw [q_zero]; ring
end

section
variable {A : Mat} {s : Pair} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ}
/-- Step (iii) on coefficient `k`. -/
theorem r_coeff {k} (hb : Gyre.Online.Bounds c s (image A s)) (h1 : 3648 ≤ (psi'Of (commit A X P) c s k).val)
    (h1' : (psi'Of (commit A X P) c s k).val < q - 3648) :
    let V : ℤ := (psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G
    let r : ℤ := (V - dither'Sum P k) / 16 - mask'Sum P k
    r ≤ 261687 ∧ -261686 ≤ r ∧ -((429 - V) / 16) ≤ r ∧ r ≤ (V + 432) / 16 ∧
      16 * (r + mask'Sum P k) + dither'Sum P k + 8 * G - (w1Of (commit A X P) k).val =
        (psi'Of (commit A X P) c s k).val ∧
      (A.app (nonceOf X P) - scale c (modq s.2)) k = 523776 * ((w1Of (commit A X P) k).val : Fq) + r := by
  have he := abs_le.1 (hb.two k)
  have hx (K : Piece) : commit A X P K k = x'Of K (wOf A K (gOf X) (X K) (maskImage A (P K))) (dither'Of (P K)) k := rfl
  have v0 : (commit A X P 0 k).val =
      (16 * (wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val + (dither'Of (P 0) k : ℕ)) % (16 * q) := by
    rw [hx, x'Of_val, if_neg (by decide), add_zero]
  have v1 : (commit A X P 1 k).val =
      (16 * (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val + (dither'Of (P 1) k : ℕ)) % (16 * q) := by
    rw [hx, x'Of_val, if_neg (by decide), add_zero]
  have v2 : (commit A X P 2 k).val =
      (16 * (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val + (dither'Of (P 2) k : ℕ) + 8 * G) % (16 * q) := by
    rw [hx, x'Of_val, if_pos rfl]
  have hpsi : psi'Of (commit A X P) c s k = (((commit A X P 0 k).val + (commit A X P 1 k).val +
      (commit A X P 2 k).val : ℕ) : Fq) - 16 * ((scale c s.2 k : ℤ) : Fq) := by
    simp only [psi'Of, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
  have hm : mask'Sum P k = mask'Of (P 0) k + mask'Of (P 1) k + mask'Of (P 2) k := Fin.sum_univ_three _
  have m0 := mask'_range (P 0) k
  have m1 := mask'_range (P 1) k
  have m2 := mask'_range (P 2) k
  have H := w_low (commit A X P 0 k) (commit A X P 1 k) (commit A X P 2 k) _ _ _ _ _ _ v0 v1 v2 (Fin.isLt _)
    (Fin.isLt _) (Fin.isLt _) hpsi he.1 he.2 h1 h1' (m := mask'Sum P k) (by omega) (by omega)
  dsimp only at H
  obtain ⟨r1, r0, rl, ru, e16, n, hn⟩ := H
  clear v0 v1 v2 hpsi hx
  have hU : dither'Sum P k = ((dither'Of (P 0) k : ℕ) : ℤ) + ((dither'Of (P 1) k : ℕ) : ℤ) +
      ((dither'Of (P 2) k : ℕ) : ℤ) := Fin.sum_univ_three _
  have hw : ((w1Of (commit A X P) k).val : ℤ) =
      ((rnd 16 14 (commit A X P 0 k) (commit A X P 1 k) (commit A X P 2 k)).val : ℤ) := rfl
  have hsum := congrFun (sum_w A X P) k
  rw [Finset.sum_apply, Fin.sum_univ_three, Pi.add_apply] at hsum
  have hAy : (A.app (nonceOf X P)) k = ((((wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val +
      (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val + (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val : ℕ) : ℤ) : Fq) -
      (mask'Sum P k : Fq) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [hsum]; simp only [modq]; ring
  have key : (((wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val +
      (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val + (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val : ℕ) : ℤ) -
      mask'Sum P k - scale c s.2 k = 523776 * ((w1Of (commit A X P) k).val : ℤ) +
      (((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G - dither'Sum P k) / 16 - mask'Sum P k) +
      (q : ℤ) * n := by
    rw [hU, hw]; simp only [G, Nat.cast_ofNat] at hn ⊢; linarith
  dsimp only
  have fin : (A.app (nonceOf X P) - scale c (modq s.2)) k = 523776 * ((w1Of (commit A X P) k).val : Fq) +
      ((((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G - dither'Sum P k) / 16 -
        mask'Sum P k : ℤ) : Fq) := by
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply, hAy]
    have e := congrArg (Int.cast : ℤ → Fq) key
    push_cast at e ⊢
    linear_combination e + (n : Fq) * q_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, fin⟩ <;> rw [hU, hw] <;> assumption
end

section
variable {A : Mat} {s : Pair} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ}
/-- **An accepted attempt gives the facts of a stock pass** (Lemma 2, steps (i) to (iv)). -/
theorem facts (hb : Gyre.Online.Bounds c s (image A s))
    (ok : Passes (image A s) c (w1Of (commit A X P), psi'Of (commit A X P) c s, psiOf X c s)) : Facts A s X P c := by
  obtain ⟨ok1, ok2, ok3⟩ := ok
  have hz (i : Fin (5 * 256)) := z_coeff (A := A) (P := P) hb (ok3 i).1 (ok3 i).2
  have hr (k : Fin (6 * 256)) := r_coeff (X := X) hb (ok1 k).1 (ok1 k).2
  dsimp only at hz hr
  have hc (i : Fin (5 * 256)) : centred (nonceOf X P + scale c (modq s.1)) i =
      ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G - maskSum P i := by
    have := (hz i).1; have := (hz i).2.1
    exact centred_of (hz i).2.2.1 (by omega) (by omega)
  have hl (k : Fin (6 * 256)) : lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k =
      ((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G - dither'Sum P k) / 16 - mask'Sum P k := by
    have := (hr k).1; have := (hr k).2.1
    rewrite [lowBits_form]; exact lo_of (hr k).2.2.2.2.2 (by omega) (by omega)
  refine ⟨funext fun i => ?_, ?_, fun i => ?_, funext fun k => ?_, funext fun k => ?_, hl, fun k => ?_, ?_, fun k => ?_,
    ?_, ?_⟩
  · rw [(hz i).2.2.1]; push_cast; ring
  · refine (size_lt_iff (by norm_num)).2 fun i => ?_
    have := (hz i).1; have := (hz i).2.1
    rw [hc]; omega
  · rw [hc]; exact (hz i).2.2.2
  · have he := abs_le.1 (hb.two k)
    have := (hr k).1; have := (hr k).2.1
    have e := (hr k).2.2.2.2.2
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply] at e; rewrite [highBits_form]
    refine hi_of (e := ((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G - dither'Sum P k) / 16 -
      mask'Sum P k + scale c s.2 k) ?_ (by omega) (by omega)
    push_cast at e ⊢; linear_combination e
  · have := (hr k).1; have := (hr k).2.1
    rewrite [highBits_form]; exact hi_of (hr k).2.2.2.2.2 (by omega) (by omega)
  · rw [hl]; exact ⟨(hr k).2.2.1, (hr k).2.2.2.1⟩
  · refine (size_lt_iff (by norm_num)).2 fun k => ?_
    have := (hr k).1; have := (hr k).2.1
    rw [hl]; omega
  · rw [hl]; exact (hr k).2.2.2.2.1
  · rw [← modq_scale]
    refine (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun k => ?_)
    have := abs_le.1 (hb.low k); omega
  · refine le_trans (card_le_card fun k hk => ?_) ok2
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, by_contra fun no => hk.2 ?_⟩
    dsimp only at no
    have := (hr k).2.2.1; have := (hr k).2.2.2.1; rewrite [highBits_form]
    refine hi_of (e := ((psi'Of (commit A X P) c s k).val + (w1Of (commit A X P) k).val - 8 * G - dither'Sum P k) / 16 -
      mask'Sum P k + scale c (low (image A s)) k) ?_ (by omega) (by omega)
    rw [Pi.add_apply, (hr k).2.2.2.2.2, Gyre.Online.scale_modq_apply]; push_cast; ring
end
end Nunatak
