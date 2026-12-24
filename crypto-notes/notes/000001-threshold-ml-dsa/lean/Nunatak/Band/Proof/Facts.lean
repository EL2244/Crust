import Nunatak.Band.Proof.Coeff
import Nunatak.Band.Proof.Arc
import Nunatak.Proof.Signs.Facts
/-! # What an accepted attempt gives

The per-coefficient steps, put together on the whole vectors. For an attempt whose pieces are all fixed, with a challenge
`c` whose products with the key are short, if `ψ` and `ψ'` lie in the windows of the stock loop, then `y + c s₁` is the
signature's `z` and is short, `A y` and `A y - c s₂` have the high bits `w₁`, the low bits of `A y - c s₂` are read from
`ψ'` and lie within `γ₂ - β`, and Fit's formulas give back `ψ` and `ψ'` (`Facts`). If the test passes, the windows hold,
the low bits lie between the bounds `r⁻` and `r⁺` of the arcs that the test reads, and so at most 55 coefficients take a
hint. -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open Common.Regularity (hi hi_of lo_of centred_of)
open scoped BigOperators

/-- The three pieces `X'_K` of the commitment of an attempt whose pieces are all fixed. -/
def commit (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) : Piece → Vec 6 (ZMod (16 * q)) :=
  fun K => commitPiece A (gOf X) K (X K) (u K)
/-- The sum `U' = Σ_K u'_K` of the dithers. -/
def dSum (u : Piece → Dither) : Vec 6 ℤ := fun k => ∑ K, ditherInt (u K) k

/-- The pieces `W_K` sum to `A y`. -/
theorem sum_w (A : Mat) (X : Piece → NoncePiece) : ∑ K, wOf A K (gOf X) (X K) 0 = A.app (nonceOf X) := by
  have hy : nonceOf X = (modq fun i => top (X 0) i) + (modq fun i => top (X 1) i) +
      (modq fun i => top (X 2) i - (2 * G * ((gOf X i).val : ℤ) + G)) := by
    funext i
    simp only [nonceOf, modq, Fin.sum_univ_three, Pi.add_apply]
    push_cast; ring
  rw [hy, Fin.sum_univ_three]
  simp only [wOf, app_add, show ¬((0 : Piece) = 2) by decide, show ¬((1 : Piece) = 2) by decide, if_false, if_true,
    sub_zero]

/-- What an accepted attempt gives, for its nonce `y`, `z = y + c s₁` and `r = A y - c s₂`, with `w₁` its
rounding, and `U` and `U'` the sums of the dithers. -/
structure Facts (A : Mat) (s : Pair) (X : Piece → NoncePiece) (u : Piece → Dither) (c : Fin 256 → ℤ) : Prop where
  /-- `z = (ψ + g - U)/8 - G` is `y + c s₁`. -/
  read : (fun i => ((((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 : ℤ) : Fq) -
    (G : Fq)) = nonceOf X + scale c (modq s.1)
  short : size (centred (nonceOf X + scale c (modq s.1))) < 524288 - 196
  /-- `ψ = 8 (z + G) + U - g` over the integers. -/
  psi : ∀ i, 8 * (centred (nonceOf X + scale c (modq s.1)) i + G) + ditherSum (fun K => dither (X K)) i -
    (gOf X i).val = (psiOf X c s i).val
  nonce : highBits (A.app (nonceOf X)) = highOf A X u
  high : highBits (A.app (nonceOf X) - scale c (modq s.2)) = highOf A X u
  /-- The low bits are `(ψ' + w₁ - 8G - U')/16`. -/
  lowEq : ∀ k, lowBits (A.app (nonceOf X) - scale c (modq s.2)) k =
    ((psi'Of (commit A X u) c s k).val + (highOf A X u k).val - 8 * G - dSum u k) / 16
  small : size (lowBits (A.app (nonceOf X) - scale c (modq s.2))) < 261888 - 196
  /-- `ψ' = 16 r + U' + 8G - w₁` over the integers, with `r` the low bits. -/
  psi' : ∀ k, 16 * lowBits (A.app (nonceOf X) - scale c (modq s.2)) k + dSum u k + 8 * G - (highOf A X u k).val =
    (psi'Of (commit A X u) c s k).val
  carry : size (centred (scale c (modq (low (image A s))))) < 261888
  /-- `A y - c s₂ + c t₀` is `G w₁` plus the low bits plus `c t₀`. -/
  split : ∀ k, (A.app (nonceOf X) - scale c (modq s.2) + scale c (modq (low (image A s)))) k =
    523776 * ((highOf A X u k).val : Fq) + ((lowBits (A.app (nonceOf X) - scale c (modq s.2)) k +
      scale c (low (image A s)) k : ℤ) : Fq)

section
variable {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither} {c : Fin 256 → ℤ}

/-- Steps (i) and (ii) on coefficient `i`. -/
theorem z_coeff {i : Fin (5 * 256)} (hb : Gyre.Online.Bounds c s (image A s)) (h3 : 1632 ≤ (psiOf X c s i).val)
    (h3' : (psiOf X c s i).val < q - 1632) :
    let a : ℤ := ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G
    a ≤ 523572 ∧ -523575 ≤ a ∧ (nonceOf X + scale c (modq s.1)) i = a ∧
      8 * (a + G) + ditherSum (fun K => dither (X K)) i - (gOf X i).val = (psiOf X c s i).val := by
  have he := abs_le.1 (hb.one i)
  have hpsi : psiOf X c s i =
      (((X 0 i).val + (X 1 i).val + (X 2 i).val : ℕ) : Fq) + 8 * ((scale c s.1 i : ℤ) : Fq) := by
    simp only [psiOf, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
  have H := nonce_z (X 0 i) (X 1 i) (X 2 i) hpsi he.1 he.2 h3 h3'
  dsimp only at H
  obtain ⟨z1, z0, e8, n, hn⟩ := H
  have hU : ditherSum (fun K => dither (X K)) i =
      (((X 0 i).val % 8 : ℕ) : ℤ) + (((X 1 i).val % 8 : ℕ) : ℤ) + (((X 2 i).val % 8 : ℕ) : ℤ) := by
    simp only [ditherSum, dither, Fin.sum_univ_three, ZMod.val_natCast]
  have hg : ((gOf X i).val : ℤ) = ((rnd 8 17 (X 0 i) (X 1 i) (X 2 i)).val : ℤ) := rfl
  have hs : ∑ K, top (X K) i = (((X 0 i).val / 8 : ℕ) : ℤ) + (((X 1 i).val / 8 : ℕ) : ℤ) + (((X 2 i).val / 8 : ℕ) : ℤ) := by
    rw [Fin.sum_univ_three]; rfl
  have hy : (nonceOf X + scale c (modq s.1)) i =
      (((∑ K, top (X K) i) - 2 * G * ((gOf X i).val : ℤ) - G + scale c s.1 i : ℤ) : Fq) := by
    rw [Pi.add_apply, Gyre.Online.scale_modq_apply, Int.cast_add]; rfl
  dsimp only
  refine ⟨by omega, by omega, ?_, by omega⟩
  have key : (∑ K, top (X K) i) - 2 * G * ((gOf X i).val : ℤ) - G + scale c s.1 i =
      ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G + 8380417 * n := by
    simp only [G, q, Nat.cast_ofNat] at hn hg ⊢; omega
  rw [hy, key]
  push_cast
  rw [Common.Regularity.q_zero]; ring

/-- Step (iii) on coefficient `k`. -/
theorem r_coeff {k : Fin (6 * 256)} (hb : Gyre.Online.Bounds c s (image A s))
    (h1 : 3264 ≤ (psi'Of (commit A X u) c s k).val) (h1' : (psi'Of (commit A X u) c s k).val < q - 3264) :
    let V : ℤ := (psi'Of (commit A X u) c s k).val + (highOf A X u k).val - 8 * G
    let r : ℤ := (V - dSum u k) / 16
    r ≤ 261684 ∧ -261686 ≤ r ∧
      16 * r + dSum u k + 8 * G - (highOf A X u k).val = (psi'Of (commit A X u) c s k).val ∧
      (A.app (nonceOf X) - scale c (modq s.2)) k = 523776 * ((highOf A X u k).val : Fq) + r := by
  have he := abs_le.1 (hb.two k)
  have hx (K : Piece) : commit A X u K k = x'Of K (wOf A K (gOf X) (X K) 0) (u K) k := rfl
  have v0 : (commit A X u 0 k).val = (16 * (wOf A 0 (gOf X) (X 0) 0 k).val + (u 0 k : ℕ)) % (16 * q) := by
    rw [hx, Nunatak.x'Of_val, if_neg (by decide), add_zero]
  have v1 : (commit A X u 1 k).val = (16 * (wOf A 1 (gOf X) (X 1) 0 k).val + (u 1 k : ℕ)) % (16 * q) := by
    rw [hx, Nunatak.x'Of_val, if_neg (by decide), add_zero]
  have v2 : (commit A X u 2 k).val =
      (16 * (wOf A 2 (gOf X) (X 2) 0 k).val + (u 2 k : ℕ) + 8 * G) % (16 * q) := by
    rw [hx, Nunatak.x'Of_val, if_pos rfl]
  have hpsi : psi'Of (commit A X u) c s k = (((commit A X u 0 k).val + (commit A X u 1 k).val +
      (commit A X u 2 k).val : ℕ) : Fq) - 16 * ((scale c s.2 k : ℤ) : Fq) := by
    simp only [psi'Of, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
  have H := w_low (commit A X u 0 k) (commit A X u 1 k) (commit A X u 2 k) _ _ _ _ _ _ v0 v1 v2 (Fin.isLt _)
    (Fin.isLt _) (Fin.isLt _) hpsi he.1 he.2 h1 h1'
  dsimp only at H
  obtain ⟨r1, r0, e16, n, hn⟩ := H
  clear v0 v1 v2 hpsi hx
  have hU : dSum u k = ((u 0 k : ℕ) : ℤ) + ((u 1 k : ℕ) : ℤ) + ((u 2 k : ℕ) : ℤ) := by
    simp only [dSum, ditherInt, Fin.sum_univ_three]
  have hw : ((highOf A X u k).val : ℤ) =
      ((rnd 16 16 (commit A X u 0 k) (commit A X u 1 k) (commit A X u 2 k)).val : ℤ) := rfl
  have hsum := congrFun (sum_w A X) k
  rw [Finset.sum_apply, Fin.sum_univ_three] at hsum
  have hAy : (A.app (nonceOf X)) k = ((((wOf A 0 (gOf X) (X 0) 0 k).val + (wOf A 1 (gOf X) (X 1) 0 k).val +
      (wOf A 2 (gOf X) (X 2) 0 k).val : ℕ) : ℤ) : Fq) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← hsum]
  have key : (((wOf A 0 (gOf X) (X 0) 0 k).val + (wOf A 1 (gOf X) (X 1) 0 k).val +
      (wOf A 2 (gOf X) (X 2) 0 k).val : ℕ) : ℤ) - scale c s.2 k = 523776 * ((highOf A X u k).val : ℤ) +
      (((psi'Of (commit A X u) c s k).val + (highOf A X u k).val - 8 * G - dSum u k) / 16) + (q : ℤ) * n := by
    rw [hU, hw]; simp only [G, Nat.cast_ofNat] at hn ⊢; linarith
  dsimp only
  have fin : (A.app (nonceOf X) - scale c (modq s.2)) k = 523776 * ((highOf A X u k).val : Fq) +
      ((((psi'Of (commit A X u) c s k).val + (highOf A X u k).val - 8 * G - dSum u k) / 16 : ℤ) : Fq) := by
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply, hAy]
    have e := congrArg (Int.cast : ℤ → Fq) key
    push_cast at e ⊢
    linear_combination e + (n : Fq) * Common.Regularity.q_zero
  refine ⟨?_, ?_, ?_, fin⟩ <;> rw [hU, hw] <;> assumption

/-- **An attempt whose openings lie in the windows gives the facts of a stock pass**. -/
theorem facts (hb : Gyre.Online.Bounds c s (image A s))
    (h3 : ∀ i, 1632 ≤ (psiOf X c s i).val ∧ (psiOf X c s i).val < q - 1632)
    (h1 : ∀ k, 3264 ≤ (psi'Of (commit A X u) c s k).val ∧ (psi'Of (commit A X u) c s k).val < q - 3264) :
    Facts A s X u c := by
  have hz (i : Fin (5 * 256)) := z_coeff (A := A) hb (h3 i).1 (h3 i).2
  have hr (k : Fin (6 * 256)) := r_coeff (X := X) hb (h1 k).1 (h1 k).2
  dsimp only at hz hr
  have hc (i : Fin (5 * 256)) : centred (nonceOf X + scale c (modq s.1)) i =
      ((psiOf X c s i).val + (gOf X i).val - ditherSum (fun K => dither (X K)) i) / 8 - G := by
    have := (hz i).1; have := (hz i).2.1
    exact centred_of (hz i).2.2.1 (by omega) (by omega)
  have hl (k : Fin (6 * 256)) : lowBits (A.app (nonceOf X) - scale c (modq s.2)) k =
      ((psi'Of (commit A X u) c s k).val + (highOf A X u k).val - 8 * G - dSum u k) / 16 := by
    have := (hr k).1; have := (hr k).2.1
    rewrite [lowBits_form]; exact lo_of (hr k).2.2.2 (by omega) (by omega)
  have hh (k : Fin (6 * 256)) : highBits (A.app (nonceOf X) - scale c (modq s.2)) k = highOf A X u k := by
    have := (hr k).1; have := (hr k).2.1
    rewrite [highBits_form]; exact hi_of (hr k).2.2.2 (by omega) (by omega)
  refine ⟨funext fun i => ?_, ?_, fun i => ?_, funext fun k => ?_, funext hh, hl, ?_, fun k => ?_, ?_, fun k => ?_⟩
  · rw [(hz i).2.2.1]; push_cast; ring
  · refine (size_lt_iff (by norm_num)).2 fun i => ?_
    have := (hz i).1; have := (hz i).2.1
    rw [hc]; omega
  · rw [hc]; exact (hz i).2.2.2
  · have he := abs_le.1 (hb.two k)
    have := (hr k).1; have := (hr k).2.1
    have e := (hr k).2.2.2
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply] at e; rewrite [highBits_form]
    refine hi_of (e := ((psi'Of (commit A X u) c s k).val + (highOf A X u k).val - 8 * G - dSum u k) / 16 +
      scale c s.2 k) ?_ (by omega) (by omega)
    push_cast at e ⊢; linear_combination e
  · refine (size_lt_iff (by norm_num)).2 fun k => ?_
    have := (hr k).1; have := (hr k).2.1
    rw [hl]; omega
  · rw [hl]; exact (hr k).2.2.1
  · rw [← modq_scale]
    refine (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun k => ?_)
    have := abs_le.1 (hb.low k); omega
  · rw [Pi.add_apply, (hr k).2.2.2, hl, Gyre.Online.scale_modq_apply]
    push_cast; ring
end

/-- Where the bottom of the range that takes no hint is `-γ₂ - 1` (at `w₁ = 0`), the value `-γ₂` keeps the high bits 0. -/
theorem hi_of_bottom {r : Fq} {w : ZMod 16} {e : ℤ} (h : r = 523776 * (w.val : Fq) + e)
    (e0 : (if w = 0 then -261889 else -261888 : ℤ) < e) (e1 : e ≤ 261888) : hi r = w := by
  by_cases he : -261888 < e
  · exact hi_of h he e1
  · have hw : w = 0 := by
      by_contra hw
      rw [if_neg hw] at e0
      omega
    rw [if_pos hw] at e0
    have he' : e = -261888 := by omega
    subst hw he'
    obtain ⟨h', h0, h1, hh, hv, -, -⟩ := Common.Regularity.parts r
    have hr : (r.val : ℤ) = 8118529 := by
      have e : r = ((-261888 : ℤ) : Fq) := by rw [h]; simp
      rw [e, ZMod.val_intCast]; norm_num [q]
    have := Common.Regularity.lo_range r
    rcases hv with ⟨hv, -⟩ | ⟨-, rfl⟩
    · omega
    · rw [hh]; rfl

/-- **At most 55 coefficients take a hint.** If the test passes on parts that sum to `(ψ, ψ')`, and the low bits `ρ` satisfy
`ψ' = 16 ρ + U' + 8G - w₁` with `U' - u'_C` in `[0, 30]`, then `ρ` lies between the bounds of the arcs that the test reads,
and at most 55 coefficients of `G w₁ + ρ + c t₀` have high bits other than `w₁`. -/
theorem few_hints {t : Vec 6 Fq} {c : Fin 256 → ℤ} {r : Piece → ModPair} {ζ : Offsets} {w1 : Vec 6 (ZMod 16)}
    {uC : Vec 6 ℤ} {ψ' : Vec 6 Fq} {ρ U : Vec 6 ℤ}
    (ok : Accepts (sharedOf t c r ζ w1 uC) (topsOf (sentOf r ζ)) (finesOf (sharedOf t c r ζ w1 uC) (sentOf r ζ)))
    (hsum : (∑ K, r K).2 = ψ') (hρ : ∀ k, 16 * ρ k + U k + 8 * G - (w1 k).val = (ψ' k).val)
    (hU : ∀ k, uC k ≤ U k ∧ U k ≤ uC k + 30) :
    #{k | hi (523776 * ((w1 k).val : Fq) + ((ρ k + scale c (low t) k : ℤ) : Fq)) ≠ w1 k} ≤ 55 := by
  have hs := base_add_sent t c r ζ w1 uC
  have hbr (k : Fin (6 * 256)) : rLow (sharedOf t c r ζ w1 uC) k (arcR (sharedOf t c r ζ w1 uC) (sentOf r ζ) k) ≤ ρ k ∧
      ρ k ≤ rHigh (sharedOf t c r ζ w1 uC) k (arcR (sharedOf t c r ζ w1 uC) (sentOf r ζ) k) := by
    obtain ⟨-, l, u⟩ := accepts_r ok k
    have e : (sharedOf t c r ζ w1 uC).base.2 k + (sentOf r ζ 0).2 k + (sentOf r ζ 1).2 k = ψ' k := by
      rw [← hsum, ← hs]; rfl
    rw [e] at l u
    have := hρ k; have := hU k
    generalize arcR (sharedOf t c r ζ w1 uC) (sentOf r ζ) k = a at l u ⊢
    simp only [rLow, rHigh, sharedOf]
    constructor <;> omega
  refine le_trans (card_le_card fun k hk => ?_) (accepts_hints ok ρ hbr)
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  by_contra no
  rw [not_or, not_lt, not_le] at no
  refine hk (hi_of_bottom rfl ?_ no.1)
  have := no.2
  simp only [bottom, sharedOf] at this ⊢
  exact this
end Nunatak.Band
