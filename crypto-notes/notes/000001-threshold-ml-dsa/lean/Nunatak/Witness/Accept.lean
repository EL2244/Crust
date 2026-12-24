import Nunatak.Proof.Signs.Pass
import Nunatak.Proof.Cover
/-! # An attempt is accepted with a positive chance

Whatever the hash, the matrix, the short key, the hidden piece, the known pieces, the public rounding `g` and the message,
some draw of the hidden pieces makes an attempt pass its test, so an accepted attempt has a positive chance.

The draw puts the nonce at zero. Coverage gives, at each coefficient, a hidden nonce piece with the given rounding whose
remainder is `N = 8 (G + m) + U₀ - g`, where `m` is the sum of the masks and `U₀` the sum of the two known dithers. Then the
hidden dither is zero and `y = 0`. So `A y = 0`, and the pieces of the commitment add up to `16 m' + U' + 8G`, close to
`q/2`. Their rounding `w₁` is zero, and `ψ'`, `ψ` and the count of hints lie deep inside the windows of the test, whatever
the challenge. -/
noncomputable section
namespace Nunatak.Witness
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators

/-! ## One coefficient -/

/-- One coefficient of the nonce at zero. Let the three nonce pieces have values `v K` in `[0, 8q)`, with `J` the hidden
one, and let their sum be `q g + N` modulo `8q`, for `N = 8 (G + m) + U₀ - g`, where `U₀` is the sum of the two known
dithers `v K mod 8`. Then the hidden dither is zero, and `Σ ⌊v K/8⌋ - m - 2G g - G` is a multiple of `q`. -/
theorem nonce_coeff (v : Fin 3 → ℕ) (J : Fin 3) (hv : ∀ K, v K < 8 * q) (g : ℕ) (m t : ℤ)
    (h : ((v 0 + v 1 + v 2 : ℕ) : ℤ) =
      q * g + (8 * (G + m) + ∑ K, (if K = J then 0 else ((v K % 8 : ℕ) : ℤ)) - g) + 8 * q * t) :
    v J % 8 = 0 ∧
      ((v 0 / 8 : ℕ) : ℤ) + ((v 1 / 8 : ℕ) : ℤ) + ((v 2 / 8 : ℕ) : ℤ) - m - 2 * G * g - G = q * t := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  rw [Fin.sum_univ_three] at h
  fin_cases J <;> simp at h ⊢ <;> simp only [q] at * <;> omega

/-- One coefficient of the opened `ψ`: if the nonce pieces sum to `q g + N` modulo `8q` with `N` deep inside `[0, q)`,
then `ψ = Σ X_K + 8e` read modulo `q` is `N + 8e` for every `|e| ≤ β`. -/
theorem psi_coeff (x1 x2 x3 : ZMod (8 * q)) {g : ℕ} {N t e : ℤ}
    (hS : ((x1.val + x2.val + x3.val : ℕ) : ℤ) = q * g + N + 8 * q * t) (hN0 : 3264 ≤ N) (hN1 : N < q - 3264)
    (e0 : -196 ≤ e) (e1 : e ≤ 196) : ((((x1.val + x2.val + x3.val : ℕ) : Fq) + 8 * (e : Fq)).val : ℤ) = N + 8 * e := by
  have e' : ((x1.val + x2.val + x3.val : ℕ) : Fq) + 8 * (e : Fq) =
      ((((x1.val + x2.val + x3.val : ℕ) : ℤ) + 8 * e : ℤ) : Fq) := by push_cast; ring
  rw [e', ZMod.val_intCast]
  simp only [q] at *
  omega

/-- A multiple of `q` near `q/2`: if `q w + N + 16 q s = 8G + V` with `w` in `[0, 16)`, `N` within `512` of `[0, q)` and
`V` in `[-432, 429]`, then `w = 0` and `s = 0`. -/
theorem near_half {w N s V : ℤ} (hw0 : 0 ≤ w) (hw1 : w < 16) (hN0 : -512 ≤ N) (hN1 : N < q + 512) (hV0 : -432 ≤ V)
    (hV1 : V ≤ 429) (h : q * w + N + 16 * q * s = 8 * G + V) : w = 0 ∧ s = 0 := by
  simp only [G, q] at *
  omega

/-- One coefficient of the commitment when `A y = 0`. Let the three pieces be `X'_K = 16 b_K + u'_K` in `ℤ/16q`, with
`8G` added to the third, where the `b_K` lie in `[0, q)` and sum to `m' + q j` for a sum of masks `m'` in `[-27, 24]`.
Then their rounding is zero, and `ψ' = Σ X'_K - 16e` read modulo `q` is `16 m' + U' + 8G - 16e` for every `|e| ≤ β`,
where `U'` is the sum of the dithers. -/
theorem commit_coeff (x1 x2 x3 : ZMod (16 * q)) (b1 b2 b3 u1 u2 u3 : ℕ)
    (h1 : x1.val = (16 * b1 + u1) % (16 * q)) (h2 : x2.val = (16 * b2 + u2) % (16 * q))
    (h3 : x3.val = (16 * b3 + u3 + 8 * G) % (16 * q)) (hb1 : b1 < q) (hb2 : b2 < q) (hb3 : b3 < q)
    (hu1 : u1 < 16) (hu2 : u2 < 16) (hu3 : u3 < 16) {m j : ℤ} (hm0 : -27 ≤ m) (hm1 : m ≤ 24)
    (hj : ((b1 + b2 + b3 : ℕ) : ℤ) = m + q * j) {e : ℤ} (e0 : -196 ≤ e) (e1 : e ≤ 196) :
    (rnd 16 14 x1 x2 x3).val = 0 ∧
      ((((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq)).val : ℤ) =
        16 * m + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G - 16 * e := by
  obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem x1 x2 x3
  have hw := ZMod.val_lt (rnd 16 14 x1 x2 x3)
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
      16 * m + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G + 16 * q * (j - d) := by
    have := congrArg (Nat.cast : ℕ → ℤ) v3
    push_cast at this hj ⊢
    rw [v1, v2]; push_cast; linarith
  have hu : ((u1 + u2 + u3 : ℕ) : ℤ) ≤ 45 := by push_cast; omega
  have hu' : (0 : ℤ) ≤ ((u1 + u2 + u3 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hw' : (0 : ℤ) ≤ ((rnd 16 14 x1 x2 x3).val : ℤ) := Int.natCast_nonneg _
  have hw'' : ((rnd 16 14 x1 x2 x3).val : ℤ) < 16 := by exact_mod_cast hw
  have key := near_half (s := t - j + d) (V := 16 * m + ((u1 + u2 + u3 : ℕ) : ℤ)) hw' hw'' hN0 hN1 (by omega) (by omega)
    (by rw [hsum] at hS; linarith)
  have e' : ((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq) =
      ((((x1.val + x2.val + x3.val : ℕ) : ℤ) - 16 * e : ℤ) : Fq) := by push_cast; ring
  refine ⟨by exact_mod_cast key.1, ?_⟩
  rw [e', ZMod.val_intCast, hsum, show 16 * m + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G + 16 * q * (j - d) - 16 * e =
    (16 * m + ((u1 + u2 + u3 : ℕ) : ℤ) + 8 * G - 16 * e) + (q : ℤ) * (16 * (j - d)) by ring,
    Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by simp only [G]; omega) (by simp only [G, q]; omega)

/-! ## Whole vectors -/

/-- `ψ` at one coefficient, when the nonce pieces there sum to `q g + N` modulo `8q` with `N` deep inside `[0, q)`. -/
theorem psi_of_sum {X : Piece → NoncePiece} {N : ℤ} {i : Fin (5 * 256)}
    (hS : ∃ t : ℤ, (((X 0 i).val + (X 1 i).val + (X 2 i).val : ℕ) : ℤ) = q * (gOf X i).val + N + 8 * q * t)
    (hN0 : 3264 ≤ N) (hN1 : N < q - 3264) {c : Fin 256 → ℤ} {s : Pair} (he : |scale c s.1 i| ≤ 196) :
    ((psiOf X c s i).val : ℤ) = N + 8 * scale c s.1 i := by
  obtain ⟨t, ht⟩ := hS
  have hpsi : psiOf X c s i =
      (((X 0 i).val + (X 1 i).val + (X 2 i).val : ℕ) : Fq) + 8 * ((scale c s.1 i : ℤ) : Fq) := by
    simp only [psiOf, Fin.sum_univ_three, Gyre.Online.scale_modq_apply]; push_cast; ring
  have he' := abs_le.1 he
  rw [hpsi]
  exact psi_coeff (X 0 i) (X 1 i) (X 2 i) ht hN0 hN1 he'.1 he'.2

/-- When the nonce is zero, every coefficient of the commitment has rounding zero, and `ψ'` is `16 m' + U' + 8G - 16 c s₂`. -/
theorem commit_zero {A : Mat} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} (hy : nonceOf X P = 0)
    {c : Fin 256 → ℤ} {s : Pair} (he : ∀ k, |scale c s.2 k| ≤ 196) (k : Fin (6 * 256)) :
    (w1Of (commit A X P) k).val = 0 ∧
      ((psi'Of (commit A X P) c s k).val : ℤ) = 16 * mask'Sum P k + dither'Sum P k + 8 * G - 16 * scale c s.2 k := by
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
  have hsum := congrFun (sum_w A X P) k
  rw [hy, app_zero, zero_add, Finset.sum_apply, Fin.sum_univ_three] at hsum
  have hj : (((((wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val + (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val +
      (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val : ℕ) : ℤ) - mask'Sum P k : ℤ) : Fq) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, hsum]
    exact sub_self _
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hj
  have he' := abs_le.1 (he k)
  have H := commit_coeff (commit A X P 0 k) (commit A X P 1 k) (commit A X P 2 k) _ _ _ _ _ _ v0 v1 v2
    (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)
    (m := mask'Sum P k) (j := j) (by omega) (by omega) (by linarith) he'.1 he'.2
  refine ⟨H.1, ?_⟩
  rw [hpsi, H.2]
  simp only [dither'Sum, Fin.sum_univ_three]
  push_cast; ring

/-! ## The draw -/

/-- A hidden attempt piece. Any other would serve as well. -/
def piece0 : AttemptPiece := (fun _ => 0, fun _ => 0, fun _ => 0)

/-- The remainder that the hidden nonce piece is chosen to give at coefficient `i`: `8 (G + m) + U₀ - g`, where `m` is the
sum of the masks with the hidden attempt piece `piece0` and `U₀` the sum of the two known dithers. -/
def target (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) (i : Fin (5 * 256)) :
    ℤ :=
  8 * (G + maskSum (update P J piece0) i) + ∑ K, (if K = J then 0 else (((X K i).val % 8 : ℕ) : ℤ)) - (g i).val

theorem mask'Sum_range (P : Piece → AttemptPiece) (k : Fin (6 * 256)) : -27 ≤ mask'Sum P k ∧ mask'Sum P k ≤ 24 := by
  have hm : mask'Sum P k = mask'Of (P 0) k + mask'Of (P 1) k + mask'Of (P 2) k := Fin.sum_univ_three _
  have m0 := mask'_range (P 0) k
  have m1 := mask'_range (P 1) k
  have m2 := mask'_range (P 2) k
  omega

theorem dither'Sum_range (P : Piece → AttemptPiece) (k : Fin (6 * 256)) : 0 ≤ dither'Sum P k ∧ dither'Sum P k ≤ 45 := by
  have hm : dither'Sum P k = ((dither'Of (P 0) k : ℕ) : ℤ) + ((dither'Of (P 1) k : ℕ) : ℤ) +
      ((dither'Of (P 2) k : ℕ) : ℤ) := Fin.sum_univ_three _
  have m0 := (dither'Of (P 0) k).isLt
  have m1 := (dither'Of (P 1) k).isLt
  have m2 := (dither'Of (P 2) k).isLt
  omega

theorem target_range (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece)
    (i : Fin (5 * 256)) : 4186000 ≤ target J X g P i ∧ target J X g P i ≤ 4194400 := by
  have hm : maskSum (update P J piece0) i = maskOf (update P J piece0 0) i + maskOf (update P J piece0 1) i +
      maskOf (update P J piece0 2) i := Fin.sum_univ_three _
  have m0 := mask_range (update P J piece0 0) i
  have m1 := mask_range (update P J piece0 1) i
  have m2 := mask_range (update P J piece0 2) i
  have hg := ZMod.val_lt (g i)
  have u (K : Piece) : (0 : ℤ) ≤ (if K = J then 0 else (((X K i).val % 8 : ℕ) : ℤ)) ∧
      (if K = J then 0 else (((X K i).val % 8 : ℕ) : ℤ)) ≤ 7 := by
    split_ifs <;> omega
  have u0 := u 0
  have u1 := u 1
  have u2 := u 2
  unfold target
  rw [Fin.sum_univ_three, hm]
  simp only [G, Nat.cast_ofNat]
  constructor <;> omega

theorem cell16 : cell 16 = 128 := rfl

/-- The representative of a point, read back in `ℤ/kq`, is the point. -/
theorem cast_repFrom (k : ℕ) [NeZero (k * q)] (a : ℤ) (v : ZMod (k * q)) : ((repFrom k a v : ℤ) : ZMod (k * q)) = v := by
  unfold repFrom
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_comm]
  exact sub_add_cancel v _

/-- The pieces at one coefficient sum to `q g + N` modulo `8q` when `N` represents their remainder. -/
theorem sum_eq_of_rep {P : Fin 3 → ZMod (8 * q)} {a N : ℤ} (h : repFrom 8 a (rem3 8 16 P) = N) :
    ∃ t : ℤ, (((P 0).val + (P 1).val + (P 2).val : ℕ) : ℤ) = q * (rnd3 8 16 P).val + N + 8 * q * t := by
  have hc := cast_repFrom 8 a (rem3 8 16 P)
  rw [h] at hc
  have hz : (((((P 0).val + (P 1).val + (P 2).val : ℕ) : ℤ) - q * (rnd3 8 16 P).val - N : ℤ) : ZMod (8 * q)) = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Nat.cast_add,
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc]
    exact sub_self _
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 * q)).1 hz
  refine ⟨t, ?_⟩
  simp only [q, Nat.cast_mul, Nat.cast_ofNat] at ht ⊢
  linarith

/-- Coverage gives a hidden nonce piece with the rounding `g` whose pieces sum, at each coefficient, to `q g` plus the
target. -/
theorem exists_hidden (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) :
    ∃ x : NoncePiece, gOf (update X J x) = g ∧ ∀ i, ∃ t : ℤ,
      (((update X J x 0 i).val + (update X J x 1 i).val + (update X J x 2 i).val : ℕ) : ℤ) =
        q * (gOf (update X J x) i).val + target J X g P i + 8 * q * t := by
  have h : ∀ i : Fin (5 * 256), ∃ y : ZMod (8 * q), rnd3 8 16 (update (fun K => X K i) J y) = g i ∧
      repFrom 8 (start3 16 J (fun K => X K i)) (rem3 8 16 (update (fun K => X K i) J y)) = target J X g P i :=
    fun i => by
      obtain ⟨hb, -, hu⟩ := cover3 8 16 (.inl rfl) J (fun K => X K i)
      have t := target_range J X g P i
      rw [cell16] at hb
      push_cast at hb
      exact (hu (g i) _ (by omega) (by simp only [q]; omega)).exists
  choose x hx using h
  have e (i : Fin (5 * 256)) : (fun K => update X J x K i) = update (fun K => X K i) J (x i) := by
    funext K
    simp only [update_apply]
    split_ifs <;> rfl
  have hg : gOf (update X J x) = g := funext fun i => by
    have := (hx i).1
    rw [← e i] at this
    exact this
  refine ⟨x, hg, fun i => ?_⟩
  obtain ⟨t, ht⟩ := sum_eq_of_rep (hx i).2
  rw [← e i] at ht
  exact ⟨t, ht⟩

/-- The hidden nonce piece of `exists_hidden` puts the nonce at zero. -/
theorem nonce_zero {J : Piece} {X : Piece → NoncePiece} {g : Vec 5 (ZMod 8)} {P : Piece → AttemptPiece}
    {x : NoncePiece} (hg : gOf (update X J x) = g) (hS : ∀ i, ∃ t : ℤ,
      (((update X J x 0 i).val + (update X J x 1 i).val + (update X J x 2 i).val : ℕ) : ℤ) =
        q * (gOf (update X J x) i).val + target J X g P i + 8 * q * t) :
    nonceOf (update X J x) (update P J piece0) = 0 := funext fun i => by
  obtain ⟨t, ht⟩ := hS i
  have hU : ∑ K, (if K = J then 0 else (((X K i).val % 8 : ℕ) : ℤ)) =
      ∑ K, (if K = J then 0 else (((update X J x K i).val % 8 : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun K _ => by
      split_ifs with h
      · rfl
      · rw [update_of_ne h]
  have hT : target J X g P i = 8 * (G + maskSum (update P J piece0) i) +
      ∑ K, (if K = J then 0 else (((update X J x K i).val % 8 : ℕ) : ℤ)) - (gOf (update X J x) i).val := by
    unfold target
    rw [hU, congrFun hg i]
  rw [hT] at ht
  have H := nonce_coeff (fun K => (update X J x K i).val) J (fun K => ZMod.val_lt _) _ _ t ht
  have hm : maskSum (update P J piece0) i = maskOf (update P J piece0 0) i + maskOf (update P J piece0 1) i +
      maskOf (update P J piece0 2) i := Fin.sum_univ_three _
  have key : ∑ K, (top (update X J x K) i - maskOf (update P J piece0 K) i) -
      2 * G * ((gOf (update X J x) i).val : ℤ) - G = q * t := by
    rw [Fin.sum_univ_three]
    simp only [top]
    linarith [H.2]
  show (((∑ K, (top (update X J x K) i - maskOf (update P J piece0 K) i) -
      2 * G * ((gOf (update X J x) i).val : ℤ) - G : ℤ) : Fq) = 0)
  rw [key]
  push_cast
  rw [q_zero, zero_mul]

/-- With the nonce at zero, the test passes under every challenge whose products with the key are short. -/
theorem passes_zero {A : Mat} {s : Pair} {J : Piece} {X : Piece → NoncePiece} {g : Vec 5 (ZMod 8)}
    {P : Piece → AttemptPiece} {x : NoncePiece} (hg : gOf (update X J x) = g) (hS : ∀ i, ∃ t : ℤ,
      (((update X J x 0 i).val + (update X J x 1 i).val + (update X J x 2 i).val : ℕ) : ℤ) =
        q * (gOf (update X J x) i).val + target J X g P i + 8 * q * t)
    {c : Fin 256 → ℤ} (hc : Gyre.Online.Bounds c s (image A s)) :
    Passes (image A s) c (w1Of (commit A (update X J x) (update P J piece0)),
      psi'Of (commit A (update X J x) (update P J piece0)) c s, psiOf (update X J x) c s) := by
  have hy := nonce_zero hg hS
  unfold Passes
  dsimp only
  refine ⟨fun k => ?_, ?_, fun i => ?_⟩
  · obtain ⟨-, h1⟩ := commit_zero (A := A) hy hc.two k
    have := mask'Sum_range (update P J piece0) k
    have := dither'Sum_range (update P J piece0) k
    have := abs_le.1 (hc.two k)
    simp only [G, q] at *
    constructor <;> omega
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    obtain ⟨h0, h1⟩ := commit_zero (A := A) hy hc.two k
    have := mask'Sum_range (update P J piece0) k
    have := dither'Sum_range (update P J piece0) k
    have := abs_le.1 (hc.two k)
    have := abs_le.1 (hc.low k)
    rw [h0]
    simp only [G] at *
    omega
  · have t := target_range J X g P i
    have h := psi_of_sum (hS i) (by omega) (by simp only [q]; omega) (hc.one i)
    have := abs_le.1 (hc.one i)
    simp only [q] at *
    constructor <;> omega

/-! ## The claims -/

section Claims
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
  (P : Piece → AttemptPiece) (mu : Bytes)

/-- **Some draw passes.** For every hash, matrix, short key, hidden piece, known pieces, rounding and message, some hidden
nonce piece with the rounding `g` puts the nonce at zero, and with it (and the hidden attempt piece `piece0`) the attempt
passes its test and gives a signature. -/
theorem accepted_draw (hs : Gyre.Online.Short s) : ∃ x : NoncePiece, gOf (update X J x) = g ∧
    nonceOf (update X J x) (update P J piece0) = 0 ∧
    ∃ σ, (settleOut H A s J (update X J x) (update P J piece0) mu).2 = some σ := by
  obtain ⟨x, hg, hS⟩ := exists_hidden J X g P
  refine ⟨x, hg, nonce_zero hg hS, ?_⟩
  unfold settleOut
  dsimp only
  rw [if_pos (passes_zero (c := cOf H mu (w1Of (commit A (update X J x) (update P J piece0)))) hg hS
    (Gyre.Online.bounds _ hs _))]
  exact ⟨_, rfl⟩

/-- An attempt draws its hidden nonce piece among those that give `g`, and its hidden attempt piece uniformly. -/
theorem law_attempt : law (attempt (fixedHash H) A s J X g P mu) =
    (given (unif NoncePiece) fun x => gOf (update X J x) = g).bind fun x =>
      (unif AttemptPiece).bind fun p => PMF.pure (settleOut H A s J (update X J x) (update P J p) mu) := by
  simp only [attempt, Gyre.Online.law_bind, Gyre.Online.law_sample, settle_fixed, Gyre.Online.law_pure]

theorem mem_given {β : Type} {p : PMF β} {test : β → Prop} {x : β} (ht : test x) (hx : x ∈ p.support) :
    x ∈ (given p test).support := by
  unfold given
  rw [dif_pos ⟨x, ht, hx⟩, PMF.mem_support_filter_iff]
  exact ⟨ht, hx⟩

/-- **An accepted attempt can occur.** Under every hash, matrix, short key, hidden piece, known pieces, rounding and
message, an attempt gives a signature with a positive chance. -/
theorem accepted (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    ∃ x σ, (x, some σ) ∈ (law (attempt (fixedHash H) A s J X g P mu)).support := by
  obtain ⟨x, hg, -, σ, hσ⟩ := accepted_draw H A s J X g P mu ⟨h1, h2⟩
  refine ⟨(settleOut H A s J (update X J x) (update P J piece0) mu).1, σ, ?_⟩
  rw [law_attempt, PMF.mem_support_bind_iff]
  refine ⟨x, mem_given hg (PMF.mem_support_uniformOfFintype x), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨piece0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [PMF.mem_support_pure_iff, ← hσ]

/-- The same as a chance: an attempt is accepted with a positive probability. -/
theorem accepted_pos (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    0 < Env.closed.Pr ((fun r : Shown × Option Sig => r.2.isSome = true) <$> attempt (fixedHash H) A s J X g P mu) := by
  obtain ⟨x, σ, h⟩ := accepted H A s J X g P mu h1 h2
  rw [Gyre.Online.pr_eq_law, Gyre.Online.law_map]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨_, h, ?_⟩))
    (PMF.apply_ne_top _ _)
  simp
end Claims
end Nunatak.Witness
