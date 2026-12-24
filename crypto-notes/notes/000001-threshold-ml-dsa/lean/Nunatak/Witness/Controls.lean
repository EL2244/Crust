import Nunatak.Witness.Accept
import Gyre.Online.Witness.Controls
/-! # Controls: the test cannot be loosened

Each constant of the public test is needed for a claim over every hash, matrix and short key, which each control chooses. With the shift `432` of `r⁺` or the shift `429` of `r⁻` smaller by one, or with
no limit on the count of hints, some attempt passes the changed test and gives a signature that no pass of the stock signer
gives, so a stock signing oracle could not supply it (`Strays`). With the start `3648` of the window of `ψ'` or the start
`1696` of the window of `ψ` smaller by one, some attempt passes the changed test while the stock pass on its own nonce does
not give its signature (`Breaks`), so an accepted attempt is no longer a stock pass; for `3648` no pass of the stock
signer gives that signature at all. With the true constants neither happens (`none_strays`, `no_breaks`).

All draws use the constant hash, whose challenge `c = 1 + X^208 + ⋯ + X^255` has all 49 signs positive, and nonces that
are multiples of one unit vector. The sections below say what each draw puts where. -/
noncomputable section
namespace Nunatak.Witness
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (fixedHash law)
open Common.Regularity (hi_of lo_of centred_of)
open scoped BigOperators

/-! ## The changed test -/

/-- The public test with its constants as parameters: (T1) `ψ'` in `[l₁, q - l₁)`, (T2) at most `ω` places with
`⌊(V + p)/16⌋ + c t₀ > γ₂` or `-⌊(n - V)/16⌋ + c t₀ ≤ -γ₂`, and (T3) `ψ` in `[l₃, q - l₃)`. -/
def PassesWith (l1 : ℕ) (p n : ℤ) (ω l3 : ℕ) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) : Prop :=
  let V (k : Fin (6 * 256)) : ℤ := (v.2.1 k).val + (v.1 k).val - 8 * G
  let e := scale c (low t)
  (∀ k, l1 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - l1) ∧
  #{k | 261888 < (V k + p) / 16 + e k ∨ -((n - V k) / 16) + e k ≤ -261888} ≤ ω ∧
  (∀ i, l3 ≤ (v.2.2 i).val ∧ (v.2.2 i).val < q - l3)

theorem passes_iff (t : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) : Passes t c v ↔ PassesWith 3648 432 429 55 1696 t c v :=
  Iff.rfl

/-- The view of an attempt whose pieces are all fixed. -/
def viewAt (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    View :=
  (w1Of (commit A X P), psi'Of (commit A X P) (cOf H mu (w1Of (commit A X P))) s,
    psiOf X (cOf H mu (w1Of (commit A X P))) s)

/-- The signature that the parties compute from that view. -/
def sigAt (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) : Sig :=
  signature A (image A s) (ctOf H mu (w1Of (commit A X P))) (cOf H mu (w1Of (commit A X P))) (gOf X)
    (viewAt H A s X P mu) (ditherSum fun K => dither (X K)) (maskSum P)

/-- Some attempt passes the changed test and gives a signature that no pass of the stock signer gives. -/
def Strays (l1 : ℕ) (p n : ℤ) (ω l3 : ℕ) : Prop :=
  ∃ (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes),
    Gyre.Online.Short s ∧ PassesWith l1 p n ω l3 (image A s) (cOf H mu (w1Of (commit A X P))) (viewAt H A s X P mu) ∧
    Gyre.Online.pass H A s mu (some (sigAt H A s X P mu)) = 0

/-- The nonce of an accepted attempt lies in the box from which the stock signer draws its nonce. -/
theorem nonce_in_box {A : Mat} {s : Pair} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ}
    (F : Facts A s X P c) (hb : Gyre.Online.Bounds c s (image A s)) :
    ∃ y ∈ (boxInt 5 (-524287) 1048575).support, modq y = nonceOf X P := by
  refine ⟨fun i => centred (nonceOf X P + scale c (modq s.1)) i - scale c s.1 i, Gyre.Online.mem_boxInt fun i => ?_,
    funext fun i => ?_⟩
  · have h1 := (size_lt_iff (by norm_num)).1 F.short i
    have h2 := abs_le.1 (hb.one i)
    constructor <;> omega
  · have e : ((centred (nonceOf X P + scale c (modq s.1)) i : ℤ) : Fq) = (nonceOf X P + scale c (modq s.1)) i :=
      ZMod.coe_valMinAbs _
    simp only [modq]
    push_cast
    rw [e, Pi.add_apply, Gyre.Online.scale_modq_apply]
    ring

/-- **The twin that passes**: with the true constants no attempt strays, since an accepted attempt is a stock pass. -/
theorem none_strays : ¬ Strays 3648 432 429 55 1696 := by
  rintro ⟨H, A, s, X, P, mu, hs, ok, h⟩
  unfold viewAt at ok
  have F := facts (c := cOf H mu (w1Of (commit A X P))) (Gyre.Online.bounds _ hs _) ok
  have e : (settleOut H A s 0 X P mu).2 = some (sigAt H A s X P mu) := by
    unfold settleOut
    dsimp only
    rw [if_pos ((passes_iff _ _ _).2 ok)]
    rfl
  have hp := passOut_of_settle hs e
  obtain ⟨y, hy, hy'⟩ := nonce_in_box F (Gyre.Online.bounds _ hs _)
  refine (PMF.mem_support_iff _ _).1 ?_ h
  rw [Gyre.Online.pass_eq, PMF.mem_support_bind_iff]
  exact ⟨y, hy, by rw [hy', hp, PMF.mem_support_pure_iff]⟩

/-! ## One coefficient of the commitment, for a small `A y` -/

/-- If `q w' + N + 16 q s = V` with `w'` in `[0, 16)`, `N` within `512` of `[0, q)` and `V` within `[q w + 513, q w + q - 513]`
for some `w` in `[0, 16)`, then `w' = w` and `s = 0`. -/
theorem near_at {w' N s V w : ℤ} (hw0 : 0 ≤ w') (hw1 : w' < 16) (hN0 : -512 ≤ N) (hN1 : N < q + 512) (hw : 0 ≤ w)
    (hw' : w < 16) (hV0 : q * w + 513 ≤ V) (hV1 : V ≤ q * w + q - 513) (h : q * w' + N + 16 * q * s = V) :
    w' = w ∧ s = 0 := by
  simp only [q] at *
  omega

/-- One coefficient of the commitment. Let the pieces be `X'_K = 16 b_K + u'_K` in `ℤ/16q`, with `8G` added to the
third, where the `b_K` lie in `[0, q)` and sum to `W + q j`. If `16 W + U' + 8G` lies in `[q w + 3649, q w + q - 3649]`,
their rounding is `w`, and `ψ' = Σ X'_K - 16e` read modulo `q` is `16 W + U' + 8G - q w - 16e` for every `|e| ≤ β`. -/
theorem commit_gen (x1 x2 x3 : ZMod (16 * q)) (b1 b2 b3 u1 u2 u3 : ℕ)
    (h1 : x1.val = (16 * b1 + u1) % (16 * q)) (h2 : x2.val = (16 * b2 + u2) % (16 * q))
    (h3 : x3.val = (16 * b3 + u3 + 8 * G) % (16 * q)) (hb1 : b1 < q) (hb2 : b2 < q) (hb3 : b3 < q)
    (hu1 : u1 < 16) (hu2 : u2 < 16) (hu3 : u3 < 16) {W j : ℤ} (hj : ((b1 + b2 + b3 : ℕ) : ℤ) = W + q * j) {w : ℕ}
    (hw : w < 16) (r0 : q * w + 3649 ≤ 16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G)
    (r1 : 16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G ≤ q * w + q - 3649) {e : ℤ} (e0 : -196 ≤ e) (e1 : e ≤ 196) :
    (rnd 16 14 x1 x2 x3).val = w ∧
      ((((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq)).val : ℤ) =
        16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G - q * w - 16 * e := by
  obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem x1 x2 x3
  have hr := ZMod.val_lt (rnd 16 14 x1 x2 x3)
  have v1 : x1.val = 16 * b1 + u1 := by rw [h1]; exact Nat.mod_eq_of_lt (by simp only [q] at *; omega)
  have v2 : x2.val = 16 * b2 + u2 := by rw [h2]; exact Nat.mod_eq_of_lt (by simp only [q] at *; omega)
  have v3 : ∃ d : ℕ, d ≤ 1 ∧ x3.val + 16 * q * d = 16 * b3 + u3 + 8 * G := by
    by_cases c : 16 * b3 + u3 + 8 * G < 16 * q
    · exact ⟨0, by omega, by rw [h3, Nat.mod_eq_of_lt c]; ring⟩
    · refine ⟨1, le_rfl, ?_⟩
      rw [h3, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by simp only [G, q] at *; omega)]
      omega
  obtain ⟨d, hd, v3⟩ := v3
  have hsum : ((x1.val + x2.val + x3.val : ℕ) : ℤ) =
      16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G + 16 * q * (j - d) := by
    have := congrArg (Nat.cast : ℕ → ℤ) v3
    push_cast at this hj ⊢
    rw [v1, v2]; push_cast; linarith
  have hr' : (0 : ℤ) ≤ ((rnd 16 14 x1 x2 x3).val : ℤ) := Int.natCast_nonneg _
  have hr'' : ((rnd 16 14 x1 x2 x3).val : ℤ) < 16 := by exact_mod_cast hr
  have key := near_at (s := t - j + d) (V := 16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G) (w := w) hr' hr'' hN0 hN1
    (Int.natCast_nonneg _) (by exact_mod_cast hw) (by omega) (by omega) (by rw [hsum] at hS; linarith)
  have e' : ((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq) =
      ((((x1.val + x2.val + x3.val : ℕ) : ℤ) - 16 * e : ℤ) : Fq) := by push_cast; ring
  refine ⟨by exact_mod_cast key.1, ?_⟩
  rw [e', ZMod.val_intCast, hsum, show 16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G + 16 * q * (j - d) - 16 * e =
    (16 * W + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G - q * w - 16 * e) + (q : ℤ) * (w + 16 * (j - d)) by ring,
    Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The commitment at one coefficient when `A y` there is an integer `W` with `16 (W + m') + U' + 8G` well inside
`[q w, q w + q)`: rounding `w`, and `ψ' = 16 (W + m') + U' + 8G - q w - 16 c s₂`. -/
theorem commit_at {A : Mat} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ} {s : Pair}
    {k : Fin (6 * 256)} {W : ℤ} (hW : A.app (nonceOf X P) k = (W : Fq)) (he : |scale c s.2 k| ≤ 196) {w : ℕ}
    (hw : w < 16) (r0 : q * w + 3649 ≤ 16 * (W + mask'Sum P k) + dither'Sum P k + 8 * G)
    (r1 : 16 * (W + mask'Sum P k) + dither'Sum P k + 8 * G ≤ q * w + q - 3649) :
    (w1Of (commit A X P) k).val = w ∧ ((psi'Of (commit A X P) c s k).val : ℤ) =
      16 * (W + mask'Sum P k) + dither'Sum P k + 8 * G - q * w - 16 * scale c s.2 k := by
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
  have hsum := congrFun (sum_w A X P) k
  rw [Finset.sum_apply, Fin.sum_univ_three, Pi.add_apply] at hsum
  have hj : (((((wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val + (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val +
      (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val : ℕ) : ℤ) - (W + mask'Sum P k) : ℤ) : Fq) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, hsum, hW, Int.cast_add]
    simp only [modq, sub_self]
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hj
  have he' := abs_le.1 he
  have hU : dither'Sum P k = ((dither'Of (P 0) k : ℕ) : ℤ) + ((dither'Of (P 1) k : ℕ) : ℤ) +
      ((dither'Of (P 2) k : ℕ) : ℤ) := Fin.sum_univ_three _
  have H := commit_gen (commit A X P 0 k) (commit A X P 1 k) (commit A X P 2 k) _ _ _ _ _ _ v0 v1 v2
    (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)
    (W := W + mask'Sum P k) (j := j) (by linarith) hw
    (by push_cast; rw [← hU]; simp only [G, q, Nat.cast_ofNat] at r0 r1 ⊢; linarith)
    (by push_cast; rw [← hU]; simp only [G, q, Nat.cast_ofNat] at r0 r1 ⊢; linarith) he'.1 he'.2
  refine ⟨H.1, ?_⟩
  rw [hpsi, H.2]
  push_cast
  rw [← hU]

/-! ## Draws with a chosen nonce -/

/-- A nonce piece that carries the nonce `y` alone: `8 (G + y)` at each coefficient. -/
def nonce8 (y : Vec 5 ℤ) : NoncePiece := fun i => ((8 * (G + y i) : ℤ) : ZMod (8 * q))
/-- The nonce pieces: `nonce8 y` in the first and zero in the other two. -/
def piecesOf (y : Vec 5 ℤ) : Piece → NoncePiece := fun K => if K = 0 then nonce8 y else 0
/-- An attempt piece with the mask `m = 0`, the mask `m' = mi - 9` and the dither `u' = ui` at every coefficient. -/
def edge (mi : Fin 18) (ui : Fin 16) : AttemptPiece := (fun _ => 171, fun _ => mi, fun _ => ui)

theorem nonce8_val {y : Vec 5 ℤ} (hy : ∀ i, |y i| ≤ 1000) (i : Fin (5 * 256)) :
    ((nonce8 y i).val : ℤ) = 8 * (G + y i) := by
  have := abs_le.1 (hy i)
  unfold nonce8
  rw [ZMod.val_intCast]
  simp only [G, q] at *
  omega

theorem gOf_pieces {y : Vec 5 ℤ} (hy : ∀ i, |y i| ≤ 1000) : gOf (piecesOf y) = 0 := funext fun i => by
  have h := nonce8_val hy i
  have := abs_le.1 (hy i)
  show rnd 8 16 (nonce8 y i) 0 0 = 0
  have e : (index 8 16 (nonce8 y i) + index 8 16 0 + index 8 16 0 + 1) / 2 ^ 16 = 0 := by
    simp only [index, ZMod.val_zero, mul_zero, Nat.zero_div, add_zero, q, G, Nat.reducePow] at *
    omega
  unfold rnd
  rw [e]
  rfl

theorem nonceOf_pieces {y : Vec 5 ℤ} (hy : ∀ i, |y i| ≤ 1000) (mi : Fin 18) (ui : Fin 16) :
    nonceOf (piecesOf y) (fun _ => edge mi ui) = modq y := funext fun i => by
  have h := nonce8_val hy i
  have hg := congrFun (gOf_pieces hy) i
  have ht : (((nonce8 y i).val / 8 : ℕ) : ℤ) = G + y i := by simp only [G] at *; omega
  show ((∑ K, (top (piecesOf y K) i - maskOf (edge mi ui) i) - 2 * G * ((gOf (piecesOf y) i).val : ℤ) - G : ℤ) : Fq) =
    (y i : Fq)
  rw [hg, Fin.sum_univ_three]
  simp only [piecesOf, top, maskOf, edge, if_true, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  simp only [show ((1 : Piece) = 0) = False from by decide, show ((2 : Piece) = 0) = False from by decide, if_false,
    Pi.zero_apply, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  have h171 : ((171 : Fin 342) : ℕ) = 171 := rfl
  rw [ht, h171]
  push_cast
  ring

theorem psiOf_pieces {y : Vec 5 ℤ} (hy : ∀ i, |y i| ≤ 1000) {c : Fin 256 → ℤ} {s : Pair}
    (he : ∀ i, |scale c s.1 i| ≤ 196) (i : Fin (5 * 256)) :
    ((psiOf (piecesOf y) c s i).val : ℤ) = 8 * (G + y i + scale c s.1 i) := by
  have h := nonce8_val hy i
  have := abs_le.1 (hy i)
  have := abs_le.1 (he i)
  have h' : ((nonce8 y i).val : Fq) = ((8 * (G + y i) : ℤ) : Fq) := by rw [← h, Int.cast_natCast]
  have hpsi : psiOf (piecesOf y) c s i = ((8 * (G + y i + scale c s.1 i) : ℤ) : Fq) := by
    simp only [psiOf, Fin.sum_univ_three, Gyre.Online.scale_modq_apply, piecesOf, if_true]
    simp only [show ((1 : Piece) = 0) = False from by decide, show ((2 : Piece) = 0) = False from by decide, if_false,
      Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, h']
    push_cast
    ring
  rw [hpsi, ZMod.val_intCast]
  simp only [G, q] at *
  omega

theorem mask'Sum_edge (mi : Fin 18) (ui : Fin 16) (k : Fin (6 * 256)) :
    mask'Sum (fun _ => edge mi ui) k = 3 * ((mi : ℤ) - 9) := by
  simp only [mask'Sum, mask'Of, edge, Fin.sum_univ_three]
  ring

theorem dither'Sum_edge (mi : Fin 18) (ui : Fin 16) (k : Fin (6 * 256)) :
    dither'Sum (fun _ => edge mi ui) k = 3 * (ui : ℤ) := by
  simp only [dither'Sum, dither'Of, edge, Fin.sum_univ_three]
  ring

/-! ## The constant hash -/

/-- The sum of signs with which the challenge of the constant hash meets a constant polynomial at place `j`. -/
def signs (j : Fin 256) : ℤ := ∑ e : Fin 256, if e ≤ j then Gyre.Online.heavy (j - e) else -Gyre.Online.heavy (j - e)

theorem signs_range : ∀ j : Fin 256, -47 ≤ signs j ∧ signs j ≤ 49 := by
  unfold signs
  decide +kernel

theorem scale_const (τ : ℤ) (k : Fin (6 * 256)) :
    scale (sampleInBall fun _ => 0) (fun _ => τ : Vec 6 ℤ) k = signs k.modNat * τ := by
  simp only [scale, ringMul, Gyre.Online.ball_zero, Int.cast_id, ← sum_mul, signs]

/-! ## A stray from a chosen nonce -/

/-- The signature of the draw with nonce `y` has `z = y + c s₁`. -/
theorem sig_z_pieces {y : Vec 5 ℤ} (hy : ∀ i, |y i| ≤ 1000) (mi : Fin 18) (ui : Fin 16) (H : Bytes → Out) (A : Mat)
    (s : Pair) (mu : Bytes) (he : ∀ i, |scale (cOf H mu (w1Of (commit A (piecesOf y) fun _ => edge mi ui))) s.1 i| ≤ 196) :
    (sigAt H A s (piecesOf y) (fun _ => edge mi ui) mu).z =
      modq y + scale (cOf H mu (w1Of (commit A (piecesOf y) fun _ => edge mi ui))) (modq s.1) := funext fun i => by
  have hp := psiOf_pieces hy he i
  have hg := congrFun (gOf_pieces hy) i
  have h := nonce8_val hy i
  have hU : ditherSum (fun K => dither (piecesOf y K)) i = 0 := by
    simp only [ditherSum, dither, Fin.sum_univ_three, piecesOf, if_true]
    simp only [show ((1 : Piece) = 0) = False from by decide, show ((2 : Piece) = 0) = False from by decide, if_false,
      Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, ZMod.val_natCast]
    simp only [G] at h
    omega
  have hm : maskSum (fun _ => edge mi ui) i = 0 := by
    have h171 : ((171 : Fin 342) : ℕ) = 171 := rfl
    simp only [maskSum, maskOf, edge, Fin.sum_univ_three, h171]
    norm_num
  show ((((psiOf (piecesOf y) _ s i).val + (gOf (piecesOf y) i).val - ditherSum (fun K => dither (piecesOf y K)) i) / 8 :
    ℤ) : Fq) - (G : Fq) - (maskSum (fun _ => edge mi ui) i : Fq) = _
  rw [hp, hg, hU, hm, Pi.add_apply, Gyre.Online.scale_modq_apply]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, sub_zero, Int.cast_zero]
  rw [Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]
  simp only [modq]
  push_cast
  ring

/-- It suffices that the draw with nonce `y` passes the changed test under the constant hash and that the stock signer
refuses that nonce. -/
theorem stray_pieces {l1 : ℕ} {p n : ℤ} {ω l3 : ℕ} {A : Mat} {s : Pair} (hs : Gyre.Online.Short s) {y : Vec 5 ℤ}
    (hy : ∀ i, |y i| ≤ 1000) (mi : Fin 18) (ui : Fin 16)
    (ok : PassesWith l1 p n ω l3 (image A s) (sampleInBall fun _ => 0)
      (viewAt (fun _ _ => 0) A s (piecesOf y) (fun _ => edge mi ui) []))
    (no : Gyre.Online.passOut (fun _ _ => 0) A s [] (modq y) = none) : Strays l1 p n ω l3 := by
  refine ⟨fun _ _ => 0, A, s, piecesOf y, fun _ => edge mi ui, [], hs, ok, ?_⟩
  rw [PMF.apply_eq_zero_iff, Gyre.Online.pass_eq, PMF.mem_support_bind_iff]
  rintro ⟨y', -, e⟩
  have e := ((PMF.mem_support_pure_iff _ _).1 e).symm
  have e' := Gyre.Online.nonce_eq e
  rw [sig_z_pieces hy mi ui _ A s [] (Gyre.Online.bounds _ hs (image A s)).one] at e'
  have e'' : modq y' = modq y := e'.trans (add_sub_cancel_right _ _)
  rw [e'', no] at e
  cases e

/-! ## The shift of `r⁺` and the count of hints

The draw: a matrix whose entries are all `a = -2448`, the key whose only nonzero coefficient is a one in `s₁`, and the
nonce `y` that is `-60` times that unit vector. Then `t = a` and `t₀ = -2447` at every place, `c t₀ = 47 · 2447` at the
first 208 places of each polynomial, and `A y = 146880` at every place. The masks `m'` sit at `-9` and the dithers `u'` at
zero, where `r⁺` is exact, so `r + c t₀ = γ₂ + 1` at those places: each takes a hint, while the test with `431` sees
`r⁺ - 1 + c t₀ = γ₂` and counts none. -/

theorem short_unit : Gyre.Online.Short (Gyre.Online.unit 1, 0) :=
  ⟨size_le_iff_abs.2 (Gyre.Online.abs_unit (by norm_num)), size_zero.trans_le (Nat.zero_le _)⟩

/-- `t = -2448` and `t₀ = -2447` at every place. -/
theorem low_flat : low (image (Gyre.Online.flat (-2448)) (Gyre.Online.unit 1, 0)) = fun _ => -2447 := funext fun k => by
  have e : ((image (Gyre.Online.flat (-2448)) (Gyre.Online.unit 1, 0) k).val : ℤ) = 8377969 := by
    refine val_of_int ?_ (by norm_num) (by norm_num)
    rw [image, modq_zero, add_zero, Gyre.Online.app_unit, one_mul]
    push_cast
    linear_combination -q_zero
  rw [low_form, e]
  decide

theorem app_flat (k : Fin (6 * 256)) : (Gyre.Online.flat (-2448)).app
    (nonceOf (piecesOf (Gyre.Online.unit (-60))) fun _ => edge 0 0) k = ((146880 : ℤ) : Fq) := by
  rw [nonceOf_pieces (Gyre.Online.abs_unit (by norm_num)), Gyre.Online.app_unit]
  norm_num

/-- The commitment of the draw: rounding zero and `ψ' = 16 (146880 - 27) + 8G` at every place. -/
theorem commit_flat (k : Fin (6 * 256)) :
    (w1Of (commit (Gyre.Online.flat (-2448)) (piecesOf (Gyre.Online.unit (-60))) fun _ => edge 0 0) k).val = 0 ∧
    ((psi'Of (commit (Gyre.Online.flat (-2448)) (piecesOf (Gyre.Online.unit (-60))) fun _ => edge 0 0)
      (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) k).val : ℤ) = 6539856 := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_unit (image (Gyre.Online.flat (-2448)) (Gyre.Online.unit 1, 0))
  have H := commit_at (c := sampleInBall fun _ => 0) (s := (Gyre.Online.unit 1, 0)) (app_flat k) (hb.two k)
    (w := 0) (by norm_num) (by rw [mask'Sum_edge, dither'Sum_edge]; simp only [G]; norm_num)
    (by rw [mask'Sum_edge, dither'Sum_edge]; simp only [G, q]; norm_num)
  refine ⟨H.1, ?_⟩
  rw [H.2, mask'Sum_edge, dither'Sum_edge]
  simp only [scale_zero, Pi.zero_apply, G]
  norm_num

/-- The challenge of the constant hash meets `t₀` with `c t₀ = -2447 · signs`. -/
theorem ct0_flat (k : Fin (6 * 256)) :
    scale (sampleInBall fun _ => 0) (low (image (Gyre.Online.flat (-2448)) (Gyre.Online.unit 1, 0))) k =
      signs k.modNat * (-2447) := by
  rw [low_flat, scale_const]

/-- The windows (T1) and (T3) of the draw hold with the true constants. -/
theorem windows_flat :
    (∀ k, 3648 ≤ (psi'Of (commit (Gyre.Online.flat (-2448)) (piecesOf (Gyre.Online.unit (-60))) fun _ => edge 0 0)
      (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) k).val ∧
      (psi'Of (commit (Gyre.Online.flat (-2448)) (piecesOf (Gyre.Online.unit (-60))) fun _ => edge 0 0)
        (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) k).val < q - 3648) ∧
    (∀ i, 1696 ≤ (psiOf (piecesOf (Gyre.Online.unit (-60))) (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) i).val ∧
      (psiOf (piecesOf (Gyre.Online.unit (-60))) (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) i).val < q - 1696) := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_unit (image (Gyre.Online.flat (-2448)) (Gyre.Online.unit 1, 0))
  refine ⟨fun k => ?_, fun i => ?_⟩
  · have h := (commit_flat k).2
    simp only [q] at *
    constructor <;> omega
  · have h := psiOf_pieces (Gyre.Online.abs_unit (n := -60) (b := 1000) (by norm_num)) hb.one i
    have := abs_le.1 (Gyre.Online.abs_unit (n := -60) (b := 1000) (by norm_num) i)
    have := abs_le.1 (hb.one i)
    simp only [G, q] at *
    constructor <;> omega

/-- The stock signer refuses the nonce of the draw: at the first 56 places `r + c t₀ = γ₂ + 1`, so each takes a hint. -/
theorem refuses_flat : Gyre.Online.passOut (fun _ _ => 0) (Gyre.Online.flat (-2448)) (Gyre.Online.unit 1, 0) []
    (modq (Gyre.Online.unit (-60))) = none := by
  refine Gyre.Online.passOut_none ?_
  dsimp only
  intro _ c4
  rw [low_flat, Gyre.Online.makeHint_eq, modq_zero, scale_zero, sub_zero, weight] at c4
  have sub : Iio (56 : Fin (6 * 256)) ⊆ univ.filter fun k => decide (highBits ((Gyre.Online.flat (-2448)).app
      (modq (Gyre.Online.unit (-60))) + scale (sampleInBall fun _ => 0) (modq fun _ => -2447)) k ≠
      highBits ((Gyre.Online.flat (-2448)).app (modq (Gyre.Online.unit (-60)))) k) = true := by
    intro k hk
    have hk' : k.val < 56 := Fin.lt_def.1 (mem_Iio.1 hk)
    have hs := Gyre.Online.heavy_sum k.modNat (by rw [Fin.coe_modNat]; omega)
    have hc : scale (sampleInBall fun _ => 0) (fun _ => -2447 : Vec 6 ℤ) k = 115009 := by
      rw [scale_const, signs, hs]; norm_num
    have e0 : highBits ((Gyre.Online.flat (-2448)).app (modq (Gyre.Online.unit (-60)))) k = 0 :=
      (highBits_form ..).trans <| hi_of (e := 146880) (by rw [Gyre.Online.app_unit]; norm_num) (by norm_num) (by norm_num)
    have e1 : highBits ((Gyre.Online.flat (-2448)).app (modq (Gyre.Online.unit (-60))) +
        scale (sampleInBall fun _ => 0) (modq fun _ => -2447)) k = 1 := by
      rewrite [highBits_form]; refine hi_of (e := -261887) ?_ (by norm_num) (by norm_num)
      rw [Pi.add_apply, Gyre.Online.app_unit, Gyre.Online.scale_modq_apply, hc, show (1 : ZMod 16).val = 1 from rfl]
      push_cast
      ring
    rw [mem_filter, e0, e1]
    exact ⟨mem_univ _, by decide⟩
  have := (card_le_card sub).trans c4
  rw [Fin.card_Iio] at this
  exact absurd this (by decide)

/-! ## The controls -/

/-- **The shift of `r⁺` cannot be `431`.** With `⌊(V + 431)/16⌋` in place of `⌊(V + 432)/16⌋`, the draw passes the
changed test, for it sees `γ₂` where a hint sits at `γ₂ + 1`, and gives a signature that no pass of the stock signer
gives. -/
theorem wider_r_plus : Strays 3648 431 429 55 1696 := by
  refine stray_pieces short_unit (y := Gyre.Online.unit (-60)) (Gyre.Online.abs_unit (by norm_num)) 0 0 ?_ refuses_flat
  obtain ⟨w1, w3⟩ := windows_flat
  unfold PassesWith viewAt
  dsimp only
  refine ⟨w1, (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _), w3⟩
  obtain ⟨h0, h1⟩ := commit_flat k
  have h2 := ct0_flat k
  have := signs_range k.modNat
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl, h0, h1, h2]
  simp only [G]
  omega

/-- **The count of hints cannot go.** With no limit on the count, the same draw passes and gives a signature that no pass
of the stock signer gives. -/
theorem no_count : Strays 3648 432 429 1536 1696 := by
  refine stray_pieces short_unit (y := Gyre.Online.unit (-60)) (Gyre.Online.abs_unit (by norm_num)) 0 0 ?_ refuses_flat
  obtain ⟨w1, w3⟩ := windows_flat
  exact ⟨w1, (card_le_univ _).trans (by simp), w3⟩

/-! ## The shift of `r⁻`

A second draw: the matrix whose entries are all `3968`, the same key, the nonce `113` times the unit vector, the masks
`m' = 8` and the dithers `u' = 15`, where `r⁻` is exact. Then `A y = 448384 = 2γ₂ + r` with `r = -75392`, so `w₁ = 1`, and
`c t₀ = -47 · 3968` at the first 208 places of each polynomial, so `r + c t₀ = -γ₂`. With `w₁ = 1` that moves the high bits
to zero, a hint, while the changed test sees `r⁻ + 1 + c t₀ = 1 - γ₂` and counts none. -/

/-- `t = t₀ = 3968` at every place. -/
theorem low_flat' : low (image (Gyre.Online.flat 3968) (Gyre.Online.unit 1, 0)) = fun _ => 3968 := funext fun k => by
  have e : ((image (Gyre.Online.flat 3968) (Gyre.Online.unit 1, 0) k).val : ℤ) = 3968 := by
    refine val_of_int ?_ (by norm_num) (by norm_num)
    rw [image, modq_zero, add_zero, Gyre.Online.app_unit, one_mul]
  rw [low_form, e]
  decide

theorem app_flat' (k : Fin (6 * 256)) : (Gyre.Online.flat 3968).app
    (nonceOf (piecesOf (Gyre.Online.unit 113)) fun _ => edge 17 15) k = ((448384 : ℤ) : Fq) := by
  rw [nonceOf_pieces (Gyre.Online.abs_unit (by norm_num)), Gyre.Online.app_unit]
  norm_num

theorem edge_vals : ((17 : Fin 18) : ℕ) = 17 ∧ ((15 : Fin 16) : ℕ) = 15 := ⟨rfl, rfl⟩

/-- The commitment of the second draw: rounding one and `ψ' = 16 (448384 + 24) + 45 + 8G - q` at every place. -/
theorem commit_flat' (k : Fin (6 * 256)) :
    (w1Of (commit (Gyre.Online.flat 3968) (piecesOf (Gyre.Online.unit 113)) fun _ => edge 17 15) k).val = 1 ∧
    ((psi'Of (commit (Gyre.Online.flat 3968) (piecesOf (Gyre.Online.unit 113)) fun _ => edge 17 15)
      (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) k).val : ℤ) = 2984364 := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_unit (image (Gyre.Online.flat 3968) (Gyre.Online.unit 1, 0))
  have H := commit_at (c := sampleInBall fun _ => 0) (s := (Gyre.Online.unit 1, 0)) (app_flat' k) (hb.two k)
    (w := 1) (by norm_num)
    (by rw [mask'Sum_edge, dither'Sum_edge, edge_vals.1, edge_vals.2]; simp only [G, q]; norm_num)
    (by rw [mask'Sum_edge, dither'Sum_edge, edge_vals.1, edge_vals.2]; simp only [G, q]; norm_num)
  refine ⟨H.1, ?_⟩
  rw [H.2, mask'Sum_edge, dither'Sum_edge, edge_vals.1, edge_vals.2]
  simp only [scale_zero, Pi.zero_apply, G, q]
  norm_num

theorem ct0_flat' (k : Fin (6 * 256)) :
    scale (sampleInBall fun _ => 0) (low (image (Gyre.Online.flat 3968) (Gyre.Online.unit 1, 0))) k =
      signs k.modNat * 3968 := by
  rw [low_flat', scale_const]

theorem windows_flat' :
    (∀ k, 3648 ≤ (psi'Of (commit (Gyre.Online.flat 3968) (piecesOf (Gyre.Online.unit 113)) fun _ => edge 17 15)
      (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) k).val ∧
      (psi'Of (commit (Gyre.Online.flat 3968) (piecesOf (Gyre.Online.unit 113)) fun _ => edge 17 15)
        (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) k).val < q - 3648) ∧
    (∀ i, 1696 ≤ (psiOf (piecesOf (Gyre.Online.unit 113)) (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) i).val ∧
      (psiOf (piecesOf (Gyre.Online.unit 113)) (sampleInBall fun _ => 0) (Gyre.Online.unit 1, 0) i).val < q - 1696) := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_unit (image (Gyre.Online.flat 3968) (Gyre.Online.unit 1, 0))
  refine ⟨fun k => ?_, fun i => ?_⟩
  · have h := (commit_flat' k).2
    simp only [q] at *
    constructor <;> omega
  · have h := psiOf_pieces (Gyre.Online.abs_unit (n := 113) (b := 1000) (by norm_num)) hb.one i
    have := abs_le.1 (Gyre.Online.abs_unit (n := 113) (b := 1000) (by norm_num) i)
    have := abs_le.1 (hb.one i)
    simp only [G, q] at *
    constructor <;> omega

/-- The stock signer refuses the nonce of the second draw: at the first 56 places the high bits move from one to zero. -/
theorem refuses_flat' : Gyre.Online.passOut (fun _ _ => 0) (Gyre.Online.flat 3968) (Gyre.Online.unit 1, 0) []
    (modq (Gyre.Online.unit 113)) = none := by
  refine Gyre.Online.passOut_none ?_
  dsimp only
  intro _ c4
  rw [low_flat', Gyre.Online.makeHint_eq, modq_zero, scale_zero, sub_zero, weight] at c4
  have sub : Iio (56 : Fin (6 * 256)) ⊆ univ.filter fun k => decide (highBits ((Gyre.Online.flat 3968).app
      (modq (Gyre.Online.unit 113)) + scale (sampleInBall fun _ => 0) (modq fun _ => 3968)) k ≠
      highBits ((Gyre.Online.flat 3968).app (modq (Gyre.Online.unit 113))) k) = true := by
    intro k hk
    have hk' : k.val < 56 := Fin.lt_def.1 (mem_Iio.1 hk)
    have hs := Gyre.Online.heavy_sum k.modNat (by rw [Fin.coe_modNat]; omega)
    have hc : scale (sampleInBall fun _ => 0) (fun _ => 3968 : Vec 6 ℤ) k = -186496 := by
      rw [scale_const, signs, hs]; norm_num
    have e0 : highBits ((Gyre.Online.flat 3968).app (modq (Gyre.Online.unit 113))) k = 1 := by
      rewrite [highBits_form]; refine hi_of (e := -75392) ?_ (by norm_num) (by norm_num)
      rw [Gyre.Online.app_unit, show (1 : ZMod 16).val = 1 from rfl]
      push_cast
      ring
    have e1 : highBits ((Gyre.Online.flat 3968).app (modq (Gyre.Online.unit 113)) +
        scale (sampleInBall fun _ => 0) (modq fun _ => 3968)) k = 0 := by
      rewrite [highBits_form]; refine hi_of (e := 261888) ?_ (by norm_num) (by norm_num)
      rw [Pi.add_apply, Gyre.Online.app_unit, Gyre.Online.scale_modq_apply, hc, show (0 : ZMod 16).val = 0 from rfl]
      push_cast
      ring
    rw [mem_filter, e0, e1]
    exact ⟨mem_univ _, by decide⟩
  have := (card_le_card sub).trans c4
  rw [Fin.card_Iio] at this
  exact absurd this (by decide)

/-- **The shift of `r⁻` cannot be `428`.** With `-⌊(428 - V)/16⌋` in place of `-⌊(429 - V)/16⌋`, the second draw passes the
changed test, for it sees `1 - γ₂` where a hint sits at `-γ₂` (above `w₁ = 0` that value would take no hint), and gives a
signature that no pass of the stock signer gives. -/
theorem wider_r_minus : Strays 3648 432 428 55 1696 := by
  refine stray_pieces short_unit (y := Gyre.Online.unit 113) (Gyre.Online.abs_unit (by norm_num)) 17 15 ?_ refuses_flat'
  obtain ⟨w1, w3⟩ := windows_flat'
  unfold PassesWith viewAt
  dsimp only
  refine ⟨w1, (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _), w3⟩
  obtain ⟨h0, h1⟩ := commit_flat' k
  have h2 := ct0_flat' k
  have := signs_range k.modNat
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl, h0, h1, h2]
  simp only [G]
  omega

/-! ## The window of `ψ`

A weaker control, for the window of (T3): with `1695` in place of `1696`, an accepted attempt need not be a stock pass on its
nonce (`Breaks`), though its signature may still be a stock output for another nonce. The draw puts, at the first
coefficient, the two known pieces at `1023`, the last point of cell 7 at precision 16, which starts the window of the third
piece at `a₀ = 128`, and the third piece at `q - 1919`, so that the remainder is `q + 127` and the rounding zero. The key
gives `c s₁ = 196` there, so `ψ = 1695`, which the changed test admits, and the parties read the remainder as `127`. Their
`z` is then `⌈q/8⌉` below the `z = y + c s₁` of the stock pass on the nonce. The matrix is zero, so nothing else moves. -/

/-- The test passes with the changed constants, and the stock pass on the attempt's own nonce does not give the attempt's
signature. -/
def Breaks (l1 : ℕ) (p n : ℤ) (ω l3 : ℕ) : Prop :=
  ∃ (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes),
    Gyre.Online.Short s ∧ PassesWith l1 p n ω l3 (image A s) (cOf H mu (w1Of (commit A X P))) (viewAt H A s X P mu) ∧
    Gyre.Online.passOut H A s mu (nonceOf X P) ≠ some (sigAt H A s X P mu)

/-- With the true constants the stock pass on the nonce gives the signature (`StockPass`). -/
theorem no_breaks : ¬ Breaks 3648 432 429 55 1696 := by
  rintro ⟨H, A, s, X, P, mu, hs, ok, h⟩
  unfold viewAt at ok
  have e : (settleOut H A s 0 X P mu).2 = some (sigAt H A s X P mu) := by
    unfold settleOut
    dsimp only
    rw [if_pos ((passes_iff _ _ _).2 ok)]
    rfl
  exact h (passOut_of_settle hs e)

/-- The first coefficient of `s₁` is `4` and the next 48 are `-4`, so that `(c s₁)₀ = 196` for the constant hash. -/
def s1w : Vec 5 ℤ := fun i => if i.val = 0 then 4 else if i.val ≤ 48 then -4 else 0
/-- The nonce pieces: at the first coefficient `1023`, `1023` and `q - 1919`; elsewhere `8G`, `0` and `0`. -/
def piecesW (K : Piece) : NoncePiece := fun i =>
  if i.val = 0 then (if K = 2 then ((8378498 : ℕ) : ZMod (8 * q)) else ((1023 : ℕ) : ZMod (8 * q)))
  else (if K = 0 then ((4190208 : ℕ) : ZMod (8 * q)) else 0)
/-- The nonce of the draw: `523790` at the first coefficient and zero elsewhere. -/
def yW : Vec 5 ℤ := fun i => if i.val = 0 then 523790 else 0

theorem val8 {n : ℕ} (h : n < 8 * q) : ((n : ZMod (8 * q))).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem piecesW0 (i : Fin (5 * 256)) : (piecesW 0 i).val = if i.val = 0 then 1023 else 4190208 := by
  unfold piecesW
  simp only [show ((0 : Piece) = 2) = False from by decide, if_false, if_true]
  split_ifs <;> exact val8 (by norm_num)
theorem piecesW1 (i : Fin (5 * 256)) : (piecesW 1 i).val = if i.val = 0 then 1023 else 0 := by
  unfold piecesW
  simp only [show ((1 : Piece) = 2) = False from by decide, show ((1 : Piece) = 0) = False from by decide, if_false]
  split_ifs
  · exact val8 (by norm_num)
  · exact ZMod.val_zero
theorem piecesW2 (i : Fin (5 * 256)) : (piecesW 2 i).val = if i.val = 0 then 8378498 else 0 := by
  unfold piecesW
  simp only [show ((2 : Piece) = 0) = False from by decide, if_false, if_true]
  split_ifs
  · exact val8 (by norm_num)
  · exact ZMod.val_zero

theorem short_w : Gyre.Online.Short (s1w, 0) := by
  refine ⟨size_le_iff_abs.2 fun i => ?_, size_zero.trans_le (Nat.zero_le _)⟩
  show |s1w i| ≤ ((4 : ℕ) : ℤ)
  unfold s1w
  split_ifs <;> norm_num

theorem cs1_w : scale (sampleInBall fun _ => 0) s1w ⟨0, by norm_num⟩ = 196 := by
  simp only [scale, ringMul, Gyre.Online.ball_zero, Int.cast_id, s1w]
  decide +kernel

theorem gOf_w : gOf piecesW = 0 := funext fun i => by
  show rnd 8 16 (piecesW 0 i) (piecesW 1 i) (piecesW 2 i) = 0
  unfold rnd index
  rw [piecesW0, piecesW1, piecesW2]
  split_ifs <;> simp only [q] <;> norm_num

theorem nonceOf_w : nonceOf piecesW (fun _ => edge 0 0) = modq yW := funext fun i => by
  have hg := congrFun gOf_w i
  show ((∑ K, (top (piecesW K) i - maskOf (edge 0 0) i) - 2 * G * ((gOf piecesW i).val : ℤ) - G : ℤ) : Fq) =
    (yW i : Fq)
  have h171 : ((171 : Fin 342) : ℕ) = 171 := rfl
  rw [hg, Fin.sum_univ_three]
  simp only [top, maskOf, edge, h171, piecesW0, piecesW1, piecesW2, yW, Pi.zero_apply, ZMod.val_zero, G]
  split_ifs <;> norm_num

theorem app_zero_mat (v : Vec 5 Fq) : (0 : Mat).app v = 0 := funext fun c => by
  simp [Mat.app, ringMul]

/-- The draw passes the test with `1695` in place of `1696`. -/
theorem passes_w : PassesWith 3648 432 429 55 1695 (image 0 (s1w, 0)) (sampleInBall fun _ => 0)
    (viewAt (fun _ _ => 0) 0 (s1w, 0) piecesW (fun _ => edge 0 0) []) := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_w (image 0 (s1w, 0))
  have hc (k : Fin (6 * 256)) := commit_at (A := 0) (X := piecesW) (P := fun _ => edge 0 0)
    (c := sampleInBall fun _ => 0) (s := (s1w, 0)) (k := k) (W := 0) (by rw [app_zero_mat]; simp) (hb.two k)
    (w := 0) (by norm_num) (by rw [mask'Sum_edge, dither'Sum_edge]; simp only [G]; norm_num)
    (by rw [mask'Sum_edge, dither'Sum_edge]; simp only [G, q]; norm_num)
  have ht : low (image 0 (s1w, 0)) = 0 := by
    rw [image, app_zero_mat, modq_zero, add_zero, Gyre.Online.low_zero]
  unfold PassesWith viewAt
  dsimp only
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl, ht, scale_zero]
  refine ⟨fun k => ?_, (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _), fun i => ?_⟩
  · have h := (hc k).2
    rw [mask'Sum_edge, dither'Sum_edge] at h
    simp only [scale_zero, Pi.zero_apply, G, q] at h ⊢
    constructor <;> omega
  · obtain ⟨h0, h1⟩ := hc k
    rw [mask'Sum_edge, dither'Sum_edge] at h1
    rw [h0, h1]
    simp only [scale_zero, Pi.zero_apply, G]
    norm_num
  · have he := abs_le.1 (hb.one i)
    change -196 ≤ scale _ s1w i ∧ scale _ s1w i ≤ 196 at he
    have hpsi : psiOf piecesW (sampleInBall fun _ => 0) (s1w, 0) i =
        (((piecesW 0 i).val + (piecesW 1 i).val + (piecesW 2 i).val : ℕ) : Fq) +
          8 * ((scale (sampleInBall fun _ => 0) s1w i : ℤ) : Fq) := by
      simp only [psiOf, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
    rw [hpsi, piecesW0, piecesW1, piecesW2]
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by norm_num⟩ := Fin.ext h0
      rw [if_pos h0, if_pos h0, if_pos h0, hi, cs1_w]
      have e : (((1023 + 1023 + 8378498 : ℕ) : Fq) + 8 * ((196 : ℤ) : Fq)) = ((1695 : ℤ) : Fq) := by
        push_cast
        linear_combination q_zero
      have := val_of_int e (by norm_num) (by norm_num)
      simp only [q]
      constructor <;> omega
    · rw [if_neg h0, if_neg h0, if_neg h0, add_zero, add_zero]
      have e : ((4190208 : ℕ) : Fq) + 8 * ((scale (sampleInBall fun _ => 0) s1w i : ℤ) : Fq) =
          ((4190208 + 8 * scale (sampleInBall fun _ => 0) s1w i : ℤ) : Fq) := by push_cast; ring
      rw [e]
      have := val_of_int (m := 4190208 + 8 * scale (sampleInBall fun _ => 0) s1w i) rfl (by omega) (by omega)
      simp only [q]
      constructor <;> omega

/-- **The window of `ψ` cannot start at `1695`.** The draw passes the changed test, but the stock pass on its nonce
gives `z₀ = 523986` where the parties' signature has `z₀ = -523567`, a difference of `⌈q/8⌉`. -/
theorem narrow_psi : Breaks 3648 432 429 55 1695 := by
  refine ⟨fun _ _ => 0, 0, (s1w, 0), piecesW, fun _ => edge 0 0, [], short_w, passes_w, ?_⟩
  have hpsi : ((psiOf piecesW (sampleInBall fun _ => 0) (s1w, 0) ⟨0, by norm_num⟩).val : ℤ) = 1695 := by
    have e : psiOf piecesW (sampleInBall fun _ => 0) (s1w, 0) ⟨0, by norm_num⟩ =
        (((piecesW 0 ⟨0, by norm_num⟩).val + (piecesW 1 ⟨0, by norm_num⟩).val + (piecesW 2 ⟨0, by norm_num⟩).val : ℕ) :
          Fq) + 8 * ((scale (sampleInBall fun _ => 0) s1w ⟨0, by norm_num⟩ : ℤ) : Fq) := by
      simp only [psiOf, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
    rw [e, piecesW0, piecesW1, piecesW2, cs1_w]
    simp only [if_true]
    exact val_of_int (by push_cast; linear_combination q_zero) (by norm_num) (by norm_num)
  have hU : ditherSum (fun K => dither (piecesW K)) ⟨0, by norm_num⟩ = 16 := by
    simp only [ditherSum, dither, Fin.sum_univ_three, ZMod.val_natCast, piecesW0, piecesW1, piecesW2, if_true]
    norm_num
  have hm : maskSum (fun _ => edge 0 0) (⟨0, by norm_num⟩ : Fin (5 * 256)) = 0 := by
    have h171 : ((171 : Fin 342) : ℕ) = 171 := rfl
    simp only [maskSum, maskOf, edge, Fin.sum_univ_three, h171]
    norm_num
  have hg : (gOf piecesW ⟨0, by norm_num⟩).val = 0 := by rw [gOf_w]; rfl
  rw [nonceOf_w]
  intro h
  unfold Gyre.Online.passOut at h
  dsimp only at h
  split_ifs at h
  have e := congrArg (fun σ : Sig => σ.z ⟨0, by norm_num⟩) (Option.some.inj h)
  simp only [sigAt, signature, viewAt] at e
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl, hpsi, hg, hU, hm,
    Pi.add_apply, Gyre.Online.scale_modq_apply] at e
  rw [show ∀ o, Gyre.Online.cOf (fun _ _ => 0) [] o = sampleInBall fun _ => 0 from fun _ => rfl, cs1_w] at e
  have h0 : ((1047553 : ℤ) : Fq) = 0 := by
    simp only [modq, yW, G] at e
    norm_num at e
    push_cast
    linear_combination e
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd 1047553 q).1 h0
  simp only [q] at hk
  omega

/-! ## The window of `ψ'`

The same kind of control for the window of (T1): with `3647` in place of `3648`, an accepted attempt need not be a stock
pass on its nonce. The matrix has a single nonzero entry, a one at the first place, so that `A v` is the first coefficient
of `v` at the first place and zero elsewhere. The nonce pieces put `63`, `63` and `261792` into the first coefficient of the
three pieces of `w`; with the dithers `15`, `15` and `2` the pieces of the commitment there are `1023`, `1023` and
`q - 1535`. The first two are the last point of cell 1 at precision 14, which starts the window of the third at `a₀ = 512`,
and the remainder is `q + 511` with rounding zero. The key `(0, s₂)` gives `c s₂ = -196` there, so `ψ' = 3647`, which the
changed test admits. The parties read the remainder as `511` and keep `w₁ = 0`, while `A y - c s₂ = 262114` has high bits
one: the stock pass on the nonce takes no hint at that place, and the parties' signature does. -/

/-- The first coefficient of `s₂` is `-4` and the next 48 are `4`, so that `(c s₂)₀ = -196` for the constant hash. -/
def s2w : Vec 6 ℤ := fun k => if k.val = 0 then -4 else if k.val ≤ 48 then 4 else 0
/-- The matrix with a single one, at the first place of the first entry. -/
def A1 : Mat := fun r j k => if r = 0 ∧ j = 0 ∧ k = 0 then 1 else 0
/-- The nonce pieces: at the first coefficient `504`, `504` and `6284544`; elsewhere `0`, `0` and `8G`. -/
def piecesV (K : Piece) : NoncePiece := fun i =>
  if i.val = 0 then (if K = 2 then ((6284544 : ℕ) : ZMod (8 * q)) else ((504 : ℕ) : ZMod (8 * q)))
  else (if K = 2 then ((4190208 : ℕ) : ZMod (8 * q)) else 0)
/-- The attempt pieces: no masks, and the dithers `15`, `15` and `2`. -/
def attemptV (K : Piece) : AttemptPiece := if K = 2 then edge 9 2 else edge 9 15

theorem piecesV01 (K : Piece) (hK : K ≠ 2) (i : Fin (5 * 256)) : (piecesV K i).val = if i.val = 0 then 504 else 0 := by
  unfold piecesV
  rw [if_neg hK, if_neg hK]
  split_ifs
  · exact val8 (by norm_num)
  · exact ZMod.val_zero
theorem piecesV2 (i : Fin (5 * 256)) : (piecesV 2 i).val = if i.val = 0 then 6284544 else 4190208 := by
  unfold piecesV
  simp only [if_true]
  split_ifs <;> exact val8 (by norm_num)

theorem short_v : Gyre.Online.Short (0, s2w) := by
  refine ⟨size_zero.trans_le (Nat.zero_le _), size_le_iff_abs.2 fun i => ?_⟩
  show |s2w i| ≤ ((4 : ℕ) : ℤ)
  unfold s2w
  split_ifs <;> norm_num

theorem cs2_v : scale (sampleInBall fun _ => 0) s2w ⟨0, by norm_num⟩ = -196 := by
  simp only [scale, ringMul, Gyre.Online.ball_zero, Int.cast_id, s2w]
  decide +kernel

theorem image_v : image A1 (0, s2w) = modq s2w := by
  rw [image, modq_zero, app_zero, zero_add]

theorem low_v (i : Fin (6 * 256)) : |low (image A1 (0, s2w)) i| ≤ 4 := by
  rw [image_v]
  have h : ((((s2w i : ℤ) : Fq)).val : ℤ) = s2w i % q := ZMod.val_intCast _
  rewrite [low_form]
  show |modpm (((s2w i : ℤ) : Fq).val : ℤ) 8192| ≤ 4
  rw [h]
  unfold modpm s2w
  split_ifs <;> simp only [q] at * <;> norm_num at *

theorem ct0_v (c : Fin 256 → ℤ) (o : Out) (hc : c = sampleInBall o) (i : Fin (6 * 256)) :
    |scale c (low (image A1 (0, s2w))) i| ≤ 196 := by
  rw [hc]
  exact (abs_scale_challenge o _ 4 low_v i).trans (by norm_num)

/-- `A1` reads the first coefficient of a multiple of the unit vector into the first place. -/
theorem A1_unit (n : ℤ) (c : Fin (6 * 256)) : A1.app (modq (Gyre.Online.unit n)) c = if c.val = 0 then (n : Fq) else 0 := by
  have e : modq (Gyre.Online.unit n) = (n : Fq) • Pi.single 0 1 := funext fun i => by
    unfold modq Gyre.Online.unit
    rcases eq_or_ne i 0 with rfl | e
    · simp
    · simp [Pi.single_eq_of_ne e]
  rw [e, app_smul, app_one, Pi.smul_apply, smul_eq_mul]
  unfold A1
  have hd := Fin.coe_divNat c
  have hm := Fin.coe_modNat c
  by_cases h : c.val = 0
  · rw [if_pos ⟨Fin.ext (by rw [hd, h]; rfl), rfl, Fin.ext (by rw [hm, h]; rfl)⟩, if_pos h, mul_one]
  · rw [if_neg h, if_neg, mul_zero]
    rintro ⟨h1, -, h2⟩
    have a := congrArg Fin.val h1
    have b := congrArg Fin.val h2
    rw [hd] at a
    rw [hm] at b
    simp only [Fin.val_zero] at a b
    omega

theorem gOf_v : gOf piecesV = 0 := funext fun i => by
  show rnd 8 16 (piecesV 0 i) (piecesV 1 i) (piecesV 2 i) = 0
  unfold rnd index
  rw [piecesV01 0 (by decide), piecesV01 1 (by decide), piecesV2]
  split_ifs <;> simp only [q] <;> norm_num

theorem maskOf_edge (mi : Fin 18) (ui : Fin 16) : maskOf (edge mi ui) = 0 := funext fun i => by
  have h171 : ((171 : Fin 342) : ℕ) = 171 := rfl
  simp only [maskOf, edge, h171, Pi.zero_apply]
  norm_num
theorem mask'Of_edge (ui : Fin 16) : mask'Of (edge 9 ui) = 0 := funext fun k => by
  have h9 : ((9 : Fin 18) : ℕ) = 9 := rfl
  simp only [mask'Of, edge, h9, Pi.zero_apply]
  norm_num
theorem maskOf_v (K : Piece) : maskOf (attemptV K) = 0 := by
  unfold attemptV; split_ifs <;> exact maskOf_edge _ _
theorem mask'Of_v (K : Piece) : mask'Of (attemptV K) = 0 := by
  unfold attemptV; split_ifs <;> exact mask'Of_edge _
theorem maskImage_v (K : Piece) : maskImage A1 (attemptV K) = 0 := by
  simp only [maskImage, image, maskOf_v, mask'Of_v, neg_zero, modq_zero, app_zero, add_zero]
theorem mask'Sum_v (k : Fin (6 * 256)) : mask'Sum attemptV k = 0 := by
  simp only [mask'Sum, mask'Of_v, Pi.zero_apply, Finset.sum_const_zero]
theorem dither'Sum_v (k : Fin (6 * 256)) : dither'Sum attemptV k = 32 := by
  have h15 : ((15 : Fin 16) : ℕ) = 15 := rfl
  have h2 : ((2 : Fin 16) : ℕ) = 2 := rfl
  simp only [dither'Sum, dither'Of, attemptV, edge, Fin.sum_univ_three, if_true,
    show ((0 : Piece) = 2) = False from by decide, show ((1 : Piece) = 2) = False from by decide, if_false, h15, h2]
  norm_num

theorem top_v01 (K : Piece) (hK : K ≠ 2) : (fun i => top (piecesV K) i) = Gyre.Online.unit 63 := funext fun i => by
  simp only [top, piecesV01 K hK]
  unfold Gyre.Online.unit
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    rw [if_pos h, hi, Pi.single_eq_same]
    norm_num
  · rw [if_neg h, Pi.single_eq_of_ne (fun e => h (by rw [e]; rfl))]
    norm_num
theorem top_v2 : (fun i => top (piecesV 2) i - (2 * G * ((gOf piecesV i).val : ℤ) + G)) = Gyre.Online.unit 261792 :=
  funext fun i => by
    simp only [top, piecesV2, gOf_v, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add]
    unfold Gyre.Online.unit
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      rw [if_pos h, hi, Pi.single_eq_same]
      simp only [G]
      norm_num
    · rw [if_neg h, Pi.single_eq_of_ne (fun e => h (by rw [e]; rfl))]
      simp only [G]
      norm_num

theorem nonceOf_v : nonceOf piecesV attemptV = modq (Gyre.Online.unit 261918) := by
  have h0 := congrFun (top_v01 0 (by decide))
  have h1 := congrFun (top_v01 1 (by decide))
  have h2 := congrFun top_v2
  funext i
  show ((∑ K, (top (piecesV K) i - maskOf (attemptV K) i) - 2 * G * ((gOf piecesV i).val : ℤ) - G : ℤ) : Fq) = _
  rw [Fin.sum_univ_three, maskOf_v, maskOf_v, maskOf_v]
  simp only [Pi.zero_apply, sub_zero] at h0 h1 h2 ⊢
  rw [h0 i, h1 i, show top (piecesV 2) i = Gyre.Online.unit 261792 i + (2 * G * ((gOf piecesV i).val : ℤ) + G) by
    rw [← h2 i]; ring]
  simp only [modq, Gyre.Online.unit]
  by_cases h : i = 0
  · subst h
    simp only [Pi.single_eq_same]
    push_cast
    ring
  · simp only [Pi.single_eq_of_ne h]
    push_cast
    ring

theorem W_v01 (K : Piece) (hK : K ≠ 2) (c : Fin (6 * 256)) :
    wOf A1 K (gOf piecesV) (piecesV K) (maskImage A1 (attemptV K)) c = if c.val = 0 then (63 : Fq) else 0 := by
  unfold wOf
  rw [maskImage_v, sub_zero]
  simp only [if_neg hK, sub_zero]
  rw [show (fun i => top (piecesV K) i) = Gyre.Online.unit 63 from top_v01 K hK, A1_unit]
  push_cast
  rfl
theorem W_v2 (c : Fin (6 * 256)) :
    wOf A1 2 (gOf piecesV) (piecesV 2) (maskImage A1 (attemptV 2)) c = if c.val = 0 then (261792 : Fq) else 0 := by
  unfold wOf
  rw [maskImage_v, sub_zero]
  simp only [if_true]
  rw [top_v2, A1_unit]
  push_cast
  rfl

/-- The pieces of the commitment at the first place: `1023`, `1023` and `q - 1535`. -/
theorem commit_v0 : (commit A1 piecesV attemptV 0 ⟨0, by norm_num⟩).val = 1023 ∧
    (commit A1 piecesV attemptV 1 ⟨0, by norm_num⟩).val = 1023 ∧
    (commit A1 piecesV attemptV 2 ⟨0, by norm_num⟩).val = 8378882 := by
  have hx (K : Piece) : commit A1 piecesV attemptV K ⟨0, by norm_num⟩ =
      x'Of K (wOf A1 K (gOf piecesV) (piecesV K) (maskImage A1 (attemptV K))) (dither'Of (attemptV K))
        ⟨0, by norm_num⟩ := rfl
  have h15 : ((15 : Fin 16) : ℕ) = 15 := rfl
  have h2 : ((2 : Fin 16) : ℕ) = 2 := rfl
  have v63 : ((63 : Fq)).val = 63 := rfl
  have v2 : ((261792 : Fq)).val = 261792 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, x'Of_val, W_v01 0 (by decide), if_pos rfl, if_neg (by decide), v63]
    simp only [dither'Of, attemptV, edge, show ((0 : Piece) = 2) = False from by decide, if_false, h15, q]
  · rw [hx, x'Of_val, W_v01 1 (by decide), if_pos rfl, if_neg (by decide), v63]
    simp only [dither'Of, attemptV, edge, show ((1 : Piece) = 2) = False from by decide, if_false, h15, q]
  · rw [hx, x'Of_val, W_v2, if_pos rfl, if_pos rfl, v2]
    simp only [dither'Of, attemptV, edge, if_true, h2, G, q]

/-- At the first place the rounding is zero and `ψ' = 3647`. -/
theorem view_v0 : (w1Of (commit A1 piecesV attemptV) ⟨0, by norm_num⟩) = 0 ∧
    ((psi'Of (commit A1 piecesV attemptV) (sampleInBall fun _ => 0) (0, s2w) ⟨0, by norm_num⟩).val : ℤ) = 3647 := by
  obtain ⟨h0, h1, h2⟩ := commit_v0
  refine ⟨?_, ?_⟩
  · show rnd 16 14 (commit A1 piecesV attemptV 0 ⟨0, by norm_num⟩) (commit A1 piecesV attemptV 1 ⟨0, by norm_num⟩)
      (commit A1 piecesV attemptV 2 ⟨0, by norm_num⟩) = 0
    unfold rnd index
    rw [h0, h1, h2]
    simp only [q]
    norm_num
  · have hpsi : psi'Of (commit A1 piecesV attemptV) (sampleInBall fun _ => 0) (0, s2w) ⟨0, by norm_num⟩ =
        (((commit A1 piecesV attemptV 0 ⟨0, by norm_num⟩).val + (commit A1 piecesV attemptV 1 ⟨0, by norm_num⟩).val +
          (commit A1 piecesV attemptV 2 ⟨0, by norm_num⟩).val : ℕ) : Fq) -
          16 * ((scale (sampleInBall fun _ => 0) s2w ⟨0, by norm_num⟩ : ℤ) : Fq) := by
      simp only [psi'Of, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
    rw [hpsi, h0, h1, h2, cs2_v]
    exact val_of_int (by push_cast; linear_combination q_zero) (by norm_num) (by norm_num)

/-- Elsewhere the commitment is that of a zero nonce. -/
theorem view_v (k : Fin (6 * 256)) (hk : k.val ≠ 0) : (w1Of (commit A1 piecesV attemptV) k).val = 0 ∧
    ((psi'Of (commit A1 piecesV attemptV) (sampleInBall fun _ => 0) (0, s2w) k).val : ℤ) =
      32 + 8 * G - 16 * scale (sampleInBall fun _ => 0) s2w k := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_v (image A1 (0, s2w))
  have H := commit_at (A := A1) (X := piecesV) (P := attemptV) (c := sampleInBall fun _ => 0) (s := (0, s2w)) (k := k)
    (W := 0) (by rw [nonceOf_v, A1_unit, if_neg hk]; simp) (hb.two k) (w := 0) (by norm_num)
    (by rw [mask'Sum_v, dither'Sum_v]; simp only [G]; norm_num)
    (by rw [mask'Sum_v, dither'Sum_v]; simp only [G, q]; norm_num)
  refine ⟨H.1, ?_⟩
  rw [H.2, mask'Sum_v, dither'Sum_v]
  simp only [Nat.cast_zero, mul_zero]
  ring

theorem psi_v (i : Fin (5 * 256)) : ((psiOf piecesV (sampleInBall fun _ => 0) (0, s2w) i).val : ℤ) =
    if i.val = 0 then 6285552 else 4190208 := by
  have hpsi : psiOf piecesV (sampleInBall fun _ => 0) (0, s2w) i =
      (((piecesV 0 i).val + (piecesV 1 i).val + (piecesV 2 i).val : ℕ) : Fq) := by
    simp only [psiOf, Fin.sum_univ_three, modq_zero, scale_zero, Pi.zero_apply, mul_zero, add_zero]
    push_cast
    ring
  rw [hpsi, piecesV01 0 (by decide), piecesV01 1 (by decide), piecesV2]
  split_ifs
  · exact val_of_int (by push_cast; ring) (by norm_num) (by norm_num)
  · exact val_of_int (by push_cast; ring) (by norm_num) (by norm_num)

/-- The draw passes the test with `3647` in place of `3648`. -/
theorem passes_v : PassesWith 3647 432 429 55 1696 (image A1 (0, s2w)) (sampleInBall fun _ => 0)
    (viewAt (fun _ _ => 0) A1 (0, s2w) piecesV attemptV []) := by
  have hb := Gyre.Online.bounds (fun _ => 0) short_v (image A1 (0, s2w))
  unfold PassesWith viewAt
  dsimp only
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl]
  refine ⟨fun k => ?_, (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _), fun i => ?_⟩
  · by_cases hk : k.val = 0
    · have hk' : k = ⟨0, by norm_num⟩ := Fin.ext hk
      rw [hk']
      have h := view_v0.2
      simp only [q] at h ⊢
      constructor <;> omega
    · have h := (view_v k hk).2
      have := abs_le.1 (hb.two k)
      simp only [G, q] at h this ⊢
      constructor <;> omega
  · have he := abs_le.1 (ct0_v _ (fun _ => 0) rfl k)
    by_cases hk : k.val = 0
    · have hk' : k = ⟨0, by norm_num⟩ := Fin.ext hk
      rw [hk'] at he ⊢
      rw [view_v0.1, view_v0.2]
      simp only [ZMod.val_zero, G]
      omega
    · obtain ⟨h0, h1⟩ := view_v k hk
      have := abs_le.1 (hb.two k)
      rw [h0, h1]
      simp only [G] at this ⊢
      omega
  · have h := psi_v i
    simp only [q]
    split_ifs at h <;> constructor <;> omega

/-- The hints of the parties' signature. -/
theorem sigAt_h (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes)
    (k : Fin (6 * 256)) : (sigAt H A s X P mu).h k = decide (highBits (A.app (sigAt H A s X P mu).z -
      scale (cOf H mu (w1Of (commit A X P))) (scaleUp (high (image A s)))) k ≠ w1Of (commit A X P) k) := by
  unfold sigAt signature viewAt
  dsimp only
  try exact decide_eq_decide.2 Iff.rfl

/-- The parties' signature has `z = y` for the nonce `y = 261918` times the unit vector. -/
theorem sig_z_v : (sigAt (fun _ _ => 0) A1 (0, s2w) piecesV attemptV []).z = modq (Gyre.Online.unit 261918) := by
  funext i
  have hU : ditherSum (fun K => dither (piecesV K)) i = 0 := by
    simp only [ditherSum, dither, Fin.sum_univ_three, ZMod.val_natCast, piecesV01 0 (by decide),
      piecesV01 1 (by decide), piecesV2]
    split_ifs <;> norm_num
  have hm : maskSum attemptV i = 0 := by
    simp only [maskSum, maskOf_v, Pi.zero_apply, Finset.sum_const_zero]
  have hg : (gOf piecesV i).val = 0 := by rw [gOf_v]; rfl
  show ((((psiOf piecesV (cOf (fun _ _ => 0) [] (w1Of (commit A1 piecesV attemptV))) (0, s2w) i).val +
    (gOf piecesV i).val - ditherSum (fun K => dither (piecesV K)) i) / 8 : ℤ) : Fq) - (G : Fq) -
      (maskSum attemptV i : Fq) = _
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl, psi_v, hg, hU, hm]
  simp only [modq, Gyre.Online.unit]
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    rw [if_pos h, hi, Pi.single_eq_same]
    simp only [G]
    norm_num
  · rw [if_neg h, Pi.single_eq_of_ne (fun e => h (by rw [e]; rfl))]
    simp only [G]
    norm_num

/-- The stock pass on the nonce of the draw sets no hint at the first place, where the parties' signature sets one. -/
theorem refuses_v : Gyre.Online.passOut (fun _ _ => 0) A1 (0, s2w) [] (nonceOf piecesV attemptV) ≠
    some (sigAt (fun _ _ => 0) A1 (0, s2w) piecesV attemptV []) := by
  have he := ct0_v _ (fun _ => 0) rfl ⟨0, by norm_num⟩
  rw [image_v] at he
  have he' := abs_le.1 he
  have hr : highBits (A1.app (modq (Gyre.Online.unit 261918)) - scale (sampleInBall fun _ => 0) (modq s2w))
      ⟨0, by norm_num⟩ = 1 := by
    rewrite [highBits_form]; refine hi_of (e := -261662) ?_ (by norm_num) (by norm_num)
    rw [Pi.sub_apply, A1_unit, if_pos rfl, Gyre.Online.scale_modq_apply, cs2_v, show (1 : ZMod 16).val = 1 from rfl]
    push_cast
    ring
  have hX : highBits (A1.app (modq (Gyre.Online.unit 261918)) - scale (sampleInBall fun _ => 0) (modq s2w) +
      scale (sampleInBall fun _ => 0) (modq (low (modq s2w)))) ⟨0, by norm_num⟩ = 1 := by
    rewrite [highBits_form]; refine hi_of (e := -261662 + scale (sampleInBall fun _ => 0) (low (modq s2w)) ⟨0, by norm_num⟩) ?_
      (by omega) (by omega)
    rw [Pi.add_apply, Pi.sub_apply, A1_unit, if_pos rfl, Gyre.Online.scale_modq_apply, Gyre.Online.scale_modq_apply, cs2_v,
      show (1 : ZMod 16).val = 1 from rfl]
    push_cast
    ring
  rw [nonceOf_v]
  intro h
  unfold Gyre.Online.passOut at h
  dsimp only at h
  split_ifs at h
  have e := congrArg (fun σ : Sig => σ.h ⟨0, by norm_num⟩) (Option.some.inj h)
  dsimp only at e
  rw [sigAt_h, sig_z_v, show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl,
    Gyre.Online.rounded_key, image_v] at e
  rw [show ∀ w, Gyre.Online.cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl,
    Gyre.Online.makeHint_eq] at e
  try dsimp only at e
  rw [hX, hr, view_v0.1] at e
  simp at e
  exact absurd e (by decide)

/-- **The window of `ψ'` cannot start at `3647`.** The draw passes the changed test, but the stock pass on its nonce does
not give its signature. -/
theorem narrow_psi' : Breaks 3647 432 429 55 1696 :=
  ⟨fun _ _ => 0, A1, (0, s2w), piecesV, attemptV, [], short_v, passes_v, refuses_v⟩

/-- For the window of `ψ'` the control holds in the strong form too: the signature fixes its nonce, which is the attempt's
own, so no pass of the stock signer gives it. -/
theorem narrow_psi'_strays : Strays 3647 432 429 55 1696 := by
  refine ⟨fun _ _ => 0, A1, (0, s2w), piecesV, attemptV, [], short_v, passes_v, ?_⟩
  rw [PMF.apply_eq_zero_iff, Gyre.Online.pass_eq, PMF.mem_support_bind_iff]
  rintro ⟨y', -, e⟩
  have e := ((PMF.mem_support_pure_iff _ _).1 e).symm
  have e' := Gyre.Online.nonce_eq e
  rw [sig_z_v, modq_zero, scale_zero, sub_zero] at e'
  rw [e'] at e
  exact refuses_v (by rw [nonceOf_v]; exact e)
end Nunatak.Witness
