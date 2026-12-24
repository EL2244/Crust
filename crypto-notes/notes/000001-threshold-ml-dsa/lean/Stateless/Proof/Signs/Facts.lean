import Stateless.Proof.Signs.Coeff
import Nunatak.Proof.Signs.Pass
/-! # What an accepted attempt of the four-party signer gives

The per-coefficient steps, put together on the whole vectors. For an attempt whose pieces are all fixed, with a challenge
`c` whose products with the key are short, the test gives the facts of a stock pass on the nonce `y`: `y + c s₁` is the
signature's `z` and is short, `A y` and `A y - c s₂` have the high bits `w₁`, the low bits of `A y - c s₂` are read from
`ψ'` and lie within `γ₂ - β`, and at most 55 coefficients take a hint. Fit's formulas give back `ψ` and `ψ'`. -/
noncomputable section
namespace Stateless
open Classical Function Common
open Finset hiding image
open Common.Regularity (hi_of lo_of centred_of)
open Nunatak (G NoncePiece View index top dither ctOf cOf signature stockOn)
open scoped BigOperators

/-- The four pieces `X'_j` of the commitment of an attempt whose pieces are all fixed. -/
def commitOf (A : Mat) (X : Party → NoncePiece) (P : Party → AttemptPiece) : Party → Vec 6 (ZMod (16 * q)) :=
  fun j => x'Of A (X j) (maskImage A (P j)) (P j).2.2
/-- The rounding `w₁` of the shift and the four pieces of the commitment. -/
def w1At (A : Mat) (X : Party → NoncePiece) (P : Party → AttemptPiece) : Vec 6 (ZMod 16) :=
  fun k => roundW (shiftOf A (gOf X) k) fun j => commitOf A X P j k
/-- `ψ' = X'₀ + Σ_j X'_j - 16 c s₂` modulo `q`. -/
def psi'At (A : Mat) (X : Party → NoncePiece) (P : Party → AttemptPiece) (c : Fin 256 → ℤ) (s : Pair) : Vec 6 Fq :=
  fun k => ((shiftOf A (gOf X) k).val : Fq) + (∑ j, ((commitOf A X P j k).val : Fq)) - 16 * scale c (modq s.2) k
/-- `ψ = Σ_j X_j + 8 c s₁` modulo `q`. -/
def psiAt (X : Party → NoncePiece) (c : Fin 256 → ℤ) (s : Pair) : Vec 5 Fq :=
  fun i => (∑ j, ((X j i).val : Fq)) + 8 * scale c (modq s.1) i
/-- The sum `m' = Σ_j m'_j`. -/
def mask'Sum (P : Party → AttemptPiece) : Vec 6 ℤ := fun k => ∑ j, mask'Of (P j) k
/-- The sum `U' = Σ_j u'_j`. -/
def dither'Sum (P : Party → AttemptPiece) : Vec 6 ℤ := fun k => ∑ j, (((P j).2.2 k : ℕ) : ℤ)

/-- The view of an attempt whose pieces are all fixed. -/
theorem viewOf_eq (H : Bytes → Out) (A : Mat) (s : Pair) (X : Party → NoncePiece) (P : Party → AttemptPiece)
    (mu : Bytes) : viewOf H A s X (fun j => maskImage A (P j)) (fun j => (P j).2.2) mu =
      (w1At A X P, psi'At A X P (cOf H mu (w1At A X P)) s, psiAt X (cOf H mu (w1At A X P)) s) := rfl

theorem commit_val (A : Mat) (X : Party → NoncePiece) (P : Party → AttemptPiece) (j : Party) (k : Fin (6 * 256)) :
    (commitOf A X P j k).val =
      (16 * ((A.app (modq (top (X j))) - maskImage A (P j)) k).val + ((P j).2.2 k : ℕ)) % (16 * q) := by
  have e : commitOf A X P j k =
      ((16 * ((A.app (modq (top (X j))) - maskImage A (P j)) k).val + ((P j).2.2 k : ℕ) : ℕ) : ZMod (16 * q)) := by
    simp only [commitOf, x'Of]; push_cast; ring
  rw [e, ZMod.val_natCast]

theorem shift_val (A : Mat) (g : Vec 5 (ZMod 8)) (k : Fin (6 * 256)) :
    (shiftOf A g k).val =
      (16 * ((-A.app (modq fun i => 2 * G * ((g i).val : ℤ) + G)) k).val + 8 * G) % (16 * q) := by
  have e : shiftOf A g k =
      ((16 * ((-A.app (modq fun i => 2 * G * ((g i).val : ℤ) + G)) k).val + 8 * G : ℕ) : ZMod (16 * q)) := by
    simp only [shiftOf]; push_cast; ring
  rw [e, ZMod.val_natCast]

/-- The shift and the pieces `W_j` sum to `A y + m'`. -/
theorem sum_w (A : Mat) (X : Party → NoncePiece) (P : Party → AttemptPiece) :
    -A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G) +
      ∑ j, (A.app (modq (top (X j))) - maskImage A (P j)) = A.app (nonceOf X P) + modq (mask'Sum P) := by
  have hy : nonceOf X P = ((modq (top (X 0)) - modq (maskOf (P 0))) + (modq (top (X 1)) - modq (maskOf (P 1))) +
      (modq (top (X 2)) - modq (maskOf (P 2))) + (modq (top (X 3)) - modq (maskOf (P 3)))) -
      modq fun i => 2 * G * ((gOf X i).val : ℤ) + G := by
    funext i
    simp only [nonceOf, modq, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply]
    push_cast; ring
  have hm : modq (mask'Sum P) =
      modq (mask'Of (P 0)) + modq (mask'Of (P 1)) + modq (mask'Of (P 2)) + modq (mask'Of (P 3)) := by
    funext k
    simp only [modq, mask'Sum, Fin.sum_univ_four, Pi.add_apply]
    push_cast; ring
  rw [hy, hm, Fin.sum_univ_four]
  simp only [maskImage, image, modq_neg, app_add, app_sub]
  abel

/-- What an accepted attempt gives (Lemma 2), for its nonce `y`, `z = y + c s₁` and `r = A y - c s₂`, with `w₁` its
rounding, `Y = ψ' + w₁ - 8G`, `U` and `U'` the sums of the dithers, and `m` and `m'` the sums of the masks. -/
structure Facts (A : Mat) (s : Pair) (X : Party → NoncePiece) (P : Party → AttemptPiece) (c : Fin 256 → ℤ) : Prop where
  /-- `z = (ψ + g - U)/8 - G - m` is `y + c s₁`. -/
  read : (fun i => ((((psiAt X c s i).val + (gOf X i).val - ditherSum (fun j => dither (X j)) i) / 8 : ℤ) : Fq) -
    (G : Fq) - (maskSum P i : Fq)) = nonceOf X P + scale c (modq s.1)
  short : size (centred (nonceOf X P + scale c (modq s.1))) < 524288 - 196
  /-- `ψ = 8 (z + m + G) + U - g` over the integers. -/
  psi : ∀ i, 8 * (centred (nonceOf X P + scale c (modq s.1)) i + maskSum P i + G) +
    ditherSum (fun j => dither (X j)) i - (gOf X i).val = (psiAt X c s i).val
  nonce : highBits (A.app (nonceOf X P)) = w1At A X P
  high : highBits (A.app (nonceOf X P) - scale c (modq s.2)) = w1At A X P
  /-- The low bits are `(Y - U')/16 - m'`. -/
  lowEq : ∀ k, lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k =
    ((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G - dither'Sum P k) / 16 - mask'Sum P k
  /-- They lie between `⌈(Y - 572)/16⌉` and `⌊(Y + 576)/16⌋`. -/
  bracket : ∀ k, -((572 - ((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G : ℤ)) / 16) ≤
      lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k ∧
    lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k ≤
      ((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G + 576 : ℤ) / 16
  small : size (lowBits (A.app (nonceOf X P) - scale c (modq s.2))) < 261888 - 196
  /-- `ψ' = 16 (r + m') + U' + 8G - w₁` over the integers, with `r` the low bits. -/
  psi' : ∀ k, 16 * (lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k + mask'Sum P k) + dither'Sum P k + 8 * G -
    (w1At A X P k).val = (psi'At A X P c s k).val
  carry : size (centred (scale c (modq (low (image A s))))) < 261888
  /-- At most 55 coefficients take a hint. -/
  few : #{k | highBits (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image A s)))) k ≠
    w1At A X P k} ≤ 55

theorem mask_range (p : AttemptPiece) (i : Fin (5 * 256)) : -126 ≤ maskOf p i ∧ maskOf p i ≤ 125 := by
  have := (p.1 i).isLt
  simp only [maskOf]; omega
theorem mask'_range (p : AttemptPiece) (k : Fin (6 * 256)) : -9 ≤ mask'Of p k ∧ mask'Of p k ≤ 8 := by
  have := (p.2.1 k).isLt
  simp only [mask'Of]; omega

section
variable {A : Mat} {s : Pair} {X : Party → NoncePiece} {P : Party → AttemptPiece} {c : Fin 256 → ℤ}

/-- Steps (i) and (ii) on coefficient `i`. -/
theorem z_coeff (hb : Gyre.Online.Bounds c s (image A s)) {i : Fin (5 * 256)} (h3 : 1696 ≤ (psiAt X c s i).val)
    (h3' : (psiAt X c s i).val < q - 1632) :
    let a : ℤ := ((psiAt X c s i).val + (gOf X i).val - ditherSum (fun j => dither (X j)) i) / 8 - G - maskSum P i
    a ≤ 524076 ∧ -524068 ≤ a ∧ (nonceOf X P + scale c (modq s.1)) i = a ∧
      8 * (a + maskSum P i + G) + ditherSum (fun j => dither (X j)) i - (gOf X i).val = (psiAt X c s i).val := by
  have he := abs_le.1 (hb.one i)
  have hpsi : psiAt X c s i = ((∑ j, (X j i).val : ℕ) : Fq) + 8 * ((scale c s.1 i : ℤ) : Fq) := by
    simp only [psiAt, Gyre.Online.scale_modq_apply]; push_cast; ring
  have hm : maskSum P i = maskOf (P 0) i + maskOf (P 1) i + maskOf (P 2) i + maskOf (P 3) i := Fin.sum_univ_four _
  have m0 := mask_range (P 0) i
  have m1 := mask_range (P 1) i
  have m2 := mask_range (P 2) i
  have m3 := mask_range (P 3) i
  have H := nonce_z (fun j => X j i) hpsi he.1 he.2 h3 h3' (m := maskSum P i) (by omega) (by omega)
  dsimp only at H
  obtain ⟨z1, z0, e8, n, hn⟩ := H
  have hU : ditherSum (fun j => dither (X j)) i = ∑ j, (((X j i).val % 8 : ℕ) : ℤ) := by
    simp only [ditherSum, dither, ZMod.val_natCast]
  have hg : ((gOf X i).val : ℤ) = ((roundNonce fun j => X j i).val : ℤ) := rfl
  have hs : ∑ j, (top (X j) i - maskOf (P j) i) = ∑ j, (((X j i).val / 8 : ℕ) : ℤ) - maskSum P i := by
    rw [Finset.sum_sub_distrib]; simp only [top, maskSum]
  have hy : (nonceOf X P + scale c (modq s.1)) i =
      ((∑ j, (top (X j) i - maskOf (P j) i) - 2 * G * ((gOf X i).val : ℤ) - G + scale c s.1 i : ℤ) : Fq) := by
    rw [Pi.add_apply, Gyre.Online.scale_modq_apply, Int.cast_add]; rfl
  dsimp only
  rw [hU] at *
  refine ⟨by omega, by omega, ?_, by omega⟩
  have key : ∑ j, (top (X j) i - maskOf (P j) i) - 2 * G * ((gOf X i).val : ℤ) - G + scale c s.1 i =
      ((psiAt X c s i).val + (gOf X i).val - ∑ j, (((X j i).val % 8 : ℕ) : ℤ)) / 8 - G - maskSum P i + 8380417 * n := by
    rw [hs]
    simp only [G, q, Nat.cast_ofNat] at hn hg ⊢; omega
  rw [hy, key]
  push_cast
  rw [q_zero]; ring

/-- Step (iii) on coefficient `k`. -/
theorem r_coeff (hb : Gyre.Online.Bounds c s (image A s)) {k : Fin (6 * 256)} (h1 : 3728 ≤ (psi'At A X P c s k).val)
    (h1' : (psi'At A X P c s k).val < q - 3728) :
    let Y : ℤ := (psi'At A X P c s k).val + (w1At A X P k).val - 8 * G
    let r : ℤ := (Y - dither'Sum P k) / 16 - mask'Sum P k
    r ≤ 261691 ∧ -261691 ≤ r ∧ -((572 - Y) / 16) ≤ r ∧ r ≤ (Y + 576) / 16 ∧
      16 * (r + mask'Sum P k) + dither'Sum P k + 8 * G - (w1At A X P k).val = (psi'At A X P c s k).val ∧
      (A.app (nonceOf X P) - scale c (modq s.2)) k = 523776 * ((w1At A X P k).val : Fq) + r := by
  have he := abs_le.1 (hb.two k)
  have hpsi : psi'At A X P c s k = (((shiftOf A (gOf X) k).val + ∑ j, (commitOf A X P j k).val : ℕ) : Fq) -
      16 * ((scale c s.2 k : ℤ) : Fq) := by
    simp only [psi'At, Gyre.Online.scale_modq_apply]; push_cast; ring
  have hm : mask'Sum P k = mask'Of (P 0) k + mask'Of (P 1) k + mask'Of (P 2) k + mask'Of (P 3) k :=
    Fin.sum_univ_four _
  have m0 := mask'_range (P 0) k
  have m1 := mask'_range (P 1) k
  have m2 := mask'_range (P 2) k
  have m3 := mask'_range (P 3) k
  have H := w_low (shiftOf A (gOf X) k) (fun j => commitOf A X P j k)
    ((-A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G)) k).val
    (fun j => ((A.app (modq (top (X j))) - maskImage A (P j)) k).val) (fun j => ((P j).2.2 k : ℕ))
    (shift_val A (gOf X) k) (fun j => commit_val A X P j k) (fun j => ((P j).2.2 k).isLt) hpsi he.1 he.2 h1 h1'
    (m := mask'Sum P k) (by omega) (by omega)
  dsimp only at H
  obtain ⟨r1, r0, rl, ru, e16, n, hn⟩ := H
  have hsum := congrFun (sum_w A X P) k
  rw [Pi.add_apply, Finset.sum_apply, Pi.add_apply] at hsum
  have hsum' : A.app (nonceOf X P) k = (-A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G)) k +
      ∑ j, (A.app (modq (top (X j))) - maskImage A (P j)) k - (mask'Sum P k : Fq) := by
    rw [hsum]; simp only [modq]; ring
  have hAy : (A.app (nonceOf X P)) k = (((((-A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G)) k).val +
      ∑ j, ((A.app (modq (top (X j))) - maskImage A (P j)) k).val : ℕ) : ℤ) : Fq) - (mask'Sum P k : Fq) := by
    rw [hsum']
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have key : ((((-A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G)) k).val +
      ∑ j, ((A.app (modq (top (X j))) - maskImage A (P j)) k).val : ℕ) : ℤ) - mask'Sum P k - scale c s.2 k =
      523776 * ((w1At A X P k).val : ℤ) +
      (((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G - dither'Sum P k) / 16 - mask'Sum P k) +
      (q : ℤ) * n := by
    have hw : ((w1At A X P k).val : ℤ) = ((roundW (shiftOf A (gOf X) k) fun j => commitOf A X P j k).val : ℤ) := rfl
    have hU : dither'Sum P k = ∑ j, (((P j).2.2 k : ℕ) : ℤ) := rfl
    rw [hw, hU]; simp only [G, Nat.cast_ofNat] at hn ⊢; linarith
  dsimp only
  have fin : (A.app (nonceOf X P) - scale c (modq s.2)) k = 523776 * ((w1At A X P k).val : Fq) +
      ((((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G - dither'Sum P k) / 16 -
        mask'Sum P k : ℤ) : Fq) := by
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply, hAy]
    have e := congrArg (Int.cast : ℤ → Fq) key
    push_cast at e ⊢
    linear_combination e + (n : Fq) * q_zero
  exact ⟨r1, r0, rl, ru, e16, fin⟩

/-- **An accepted attempt gives the facts of a stock pass** (Lemma 2, steps (i) to (iv)). -/
theorem facts (hb : Gyre.Online.Bounds c s (image A s))
    (ok : Passes (image A s) c (w1At A X P, psi'At A X P c s, psiAt X c s)) : Facts A s X P c := by
  obtain ⟨⟨ok1, ok2⟩, ok3⟩ := ok
  have hz (i : Fin (5 * 256)) := z_coeff (A := A) (P := P) hb (i := i) (ok3 i).1 (ok3 i).2
  have hr (k : Fin (6 * 256)) := r_coeff (X := X) hb (k := k) (ok1 k).1 (ok1 k).2
  dsimp only at hz hr
  have hc (i : Fin (5 * 256)) : centred (nonceOf X P + scale c (modq s.1)) i =
      ((psiAt X c s i).val + (gOf X i).val - ditherSum (fun j => dither (X j)) i) / 8 - G - maskSum P i := by
    have := (hz i).1; have := (hz i).2.1
    exact centred_of (hz i).2.2.1 (by omega) (by omega)
  have hl (k : Fin (6 * 256)) : lowBits (A.app (nonceOf X P) - scale c (modq s.2)) k =
      ((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G - dither'Sum P k) / 16 - mask'Sum P k := by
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
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply] at e
    rewrite [highBits_form]; refine hi_of (e := ((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G - dither'Sum P k) / 16 -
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
  · unfold FewHints at ok2
    refine le_trans (card_le_card fun k hk => ?_) ok2
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, by_contra fun no => hk.2 ?_⟩
    dsimp only at no
    have := (hr k).2.2.1; have := (hr k).2.2.2.1
    rewrite [highBits_form]; refine hi_of (e := ((psi'At A X P c s k).val + (w1At A X P k).val - 8 * G - dither'Sum P k) / 16 -
      mask'Sum P k + scale c (low (image A s)) k) ?_ (by omega) (by omega)
    rw [Pi.add_apply, (hr k).2.2.2.2.2, Gyre.Online.scale_modq_apply]; push_cast; ring
end
end Stateless
