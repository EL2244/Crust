import Nunatak.Proof.OneLaw.Draws
import Nunatak.Proof.OneLaw.Cover
/-! # From the stock side: a stock pass that signs and fits comes from one accepted draw

Fit rebuilds `ψ = 8 (z + m + G) + U - g` from a stock signature. Then `N = ψ - 8 c s₁` lies in the window of coverage,
and coverage gives the one hidden nonce piece with the rounding `g` and this `N`. Modulo 8 its dither is Fit's, its
nonce is the stock nonce, and the commitment of the attempt on it rounds to the stock high bits, so the attempt opens
what Fit rebuilt. -/
noncomputable section
namespace Nunatak
open Classical Function Common
open Finset hiding image
open Gyre.Online (passOut)
open scoped BigOperators

/-- The nonce on one coefficient, read backward: if the three pieces sum to `q g + N` modulo `8q` for
`N = 8 (y + m + G) + U - g`, where `U` is the sum of the dithers with `d J` in place of the hidden piece's own, then the
hidden piece's dither is `d J`, the nonce is `y` and the sum is `N` modulo `q`. -/
theorem nonce_back {J : Piece} {a d : Piece → ℕ} (hd : ∀ K, K ≠ J → d K = a K % 8) (hdJ : d J < 8) {g : ℕ}
    {N y m : ℤ} (hN : N = 8 * (y + m + G) + (∑ K, (d K : ℤ)) - g)
    (hS : ((8 * q : ℕ) : ℤ) ∣ ((∑ K, a K : ℕ) : ℤ) - q * g - N) :
    d J = a J % 8 ∧ (∃ n : ℤ, (∑ K, ((a K / 8 : ℕ) : ℤ)) - m - 2 * G * g - G = y + q * n) ∧
      ∃ n : ℤ, ((∑ K, a K : ℕ) : ℤ) = N + q * n := by
  obtain ⟨j, hj⟩ := hS
  simp only [Fin.sum_univ_three, Nat.cast_add] at hN hj ⊢
  obtain rfl | rfl | rfl := piece_cases J
  · have h1 := hd 1 (by decide); have h2 := hd 2 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨j, by omega⟩, ⟨g + 8 * j, by omega⟩⟩
  · have h1 := hd 0 (by decide); have h2 := hd 2 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨j, by omega⟩, ⟨g + 8 * j, by omega⟩⟩
  · have h1 := hd 0 (by decide); have h2 := hd 1 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨j, by omega⟩, ⟨g + 8 * j, by omega⟩⟩

/-- The commitment on one coefficient, read backward. Let the pieces be `16 W_K + u'_K` modulo `16q`, with `8G` added to
the third, and let the `W_K` sum to `G w + l + e + m'` modulo `q`. If `ψ' = 16 (l + m') + U' + 8G - w` lies in the window
of (T1) and `|e| ≤ β`, then the rounding of the three pieces is `w` and they sum to `ψ' + 16 e` modulo `q`. -/
theorem commit_back {v0 v1 v2 W0 W1 W2 u0 u1 u2 g' w : ℕ} {l e m' n N t : ℤ}
    (h0 : v0 = (16 * W0 + u0) % (16 * q)) (h1 : v1 = (16 * W1 + u1) % (16 * q))
    (h2 : v2 = (16 * W2 + u2 + 8 * G) % (16 * q)) (hW : ((W0 + W1 + W2 : ℕ) : ℤ) = G * w + l + e + m' + q * n)
    (hS : ((v0 + v1 + v2 : ℕ) : ℤ) = q * g' + N + 16 * q * t) (N0 : -512 ≤ N) (N1 : N < q + 512) (hg : g' < 16)
    (hw : w < 16) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (p0 : 3648 ≤ 16 * (l + m') + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w)
    (p1 : 16 * (l + m') + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w < q - 3648) :
    g' = w ∧ ∃ n' : ℤ, ((v0 + v1 + v2 : ℕ) : ℤ) - 16 * e = 16 * (l + m') + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w + q * n' := by
  have q0 := Nat.mod_add_div (16 * W0 + u0) (16 * q)
  have q1 := Nat.mod_add_div (16 * W1 + u1) (16 * q)
  have q2 := Nat.mod_add_div (16 * W2 + u2 + 8 * G) (16 * q)
  rw [← h0] at q0; rw [← h1] at q1; rw [← h2] at q2
  generalize (16 * W0 + u0) / (16 * q) = a0 at q0
  generalize (16 * W1 + u1) / (16 * q) = a1 at q1
  generalize (16 * W2 + u2 + 8 * G) / (16 * q) = a2 at q2
  have k0 : ((v0 + v1 + v2 : ℕ) : ℤ) = q * w + (16 * (l + m') + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w) + 16 * e +
      16 * q * (n - a0 - a1 - a2) := by
    simp only [G, q] at *; push_cast at *; linarith
  have k1 : N - (16 * (l + m') + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w + 16 * e) =
      q * ((w : ℤ) - g' + 16 * (n - a0 - a1 - a2) - 16 * t) := by
    rw [hS] at k0; linarith
  generalize (w : ℤ) - g' + 16 * (n - a0 - a1 - a2) - 16 * t = D at k1
  have hD : D = 0 := by simp only [G, q] at *; push_cast at *; omega
  subst hD
  refine ⟨by simp only [G, q] at *; push_cast at *; omega, ⟨w + 16 * (n - a0 - a1 - a2), by rw [k0]; push_cast; ring⟩⟩

theorem dither_apply (x : NoncePiece) (i : Fin (5 * 256)) : (dither x i).val = (x i).val % 8 := by
  simp only [dither, ZMod.val_natCast]

/-- The nonce, read backward on all coefficients: from `ψ = 8 (y + e + m + G) + U - g` in the window of (T3), where `U`
holds Fit's dither `u` in place of the hidden piece's, coverage gives a hidden nonce piece with the rounding `g`, the
dither `u` and the nonce `y`, whose pieces sum to `ψ - 8e` modulo `q`. -/
theorem back_nonce (hc : Covers) {J : Piece} {X : Piece → NoncePiece} {g : Vec 5 (ZMod 8)} {P : Piece → AttemptPiece}
    {y e psi : Vec 5 ℤ} {u : Vec 5 (ZMod 8)} (he : ∀ i, -196 ≤ e i ∧ e i ≤ 196)
    (hpsi : ∀ i, psi i = 8 * (y i + e i + maskSum P i + G) + ditherSum (update (fun K => dither (X K)) J u) i -
      (g i).val)
    (h3 : ∀ i, 1696 ≤ psi i ∧ psi i < q - 1696) :
    ∃ xJ : NoncePiece, gOf (update X J xJ) = g ∧ dither xJ = u ∧ nonceOf (update X J xJ) P = modq y ∧
      ∀ i, (((∑ K, (update X J xJ K i).val : ℕ) : ℤ) : Fq) + 8 * (e i : Fq) = (psi i : Fq) := by
  have hx (i : Fin (5 * 256)) : ∃ xi : ZMod (8 * q),
      rnd 8 16 (update (fun K => X K i) J xi 0) (update (fun K => X K i) J xi 1) (update (fun K => X K i) J xi 2) =
        g i ∧
      ((8 * q : ℕ) : ℤ) ∣ (((update (fun K => X K i) J xi 0).val + (update (fun K => X K i) J xi 1).val +
        (update (fun K => X K i) J xi 2).val : ℕ) : ℤ) - q * (g i).val - (psi i - 8 * e i) := by
    obtain ⟨a0, l, r, h⟩ := cover_hidden hc J (fun K => X K i)
    have := he i; have := h3 i
    exact h (g i) _ (by omega) (by omega)
  choose xJ hxg hxd using hx
  have hb (i : Fin (5 * 256)) := nonce_back (J := J) (a := fun K => (update (fun K => X K i) J (xJ i) K).val)
    (d := fun K => (update (fun K => dither (X K)) J u K i).val)
    (fun K hK => by simp only [update_of_ne hK, dither_apply])
    (by simp only [update_self]; exact ZMod.val_lt _) (N := psi i - 8 * e i) (y := y i) (m := maskSum P i)
    (by rw [hpsi i]; simp only [ditherSum]; ring) (by simpa only [Fin.sum_univ_three] using hxd i)
  have hg : gOf (update X J xJ) = g := funext fun i => by
    simp only [gOf, update_at]; exact hxg i
  refine ⟨xJ, hg, funext fun i => ?_, funext fun i => ?_, fun i => ?_⟩
  · have h := (hb i).1
    simp only [update_self] at h
    refine ZMod.val_injective 8 ?_
    rw [dither_apply, h]
  · obtain ⟨n, hn⟩ := (hb i).2.1
    have e1 : ∑ K, (top (update X J xJ K) i - maskOf (P K) i) =
        ∑ K, (((update (fun K => X K i) J (xJ i) K).val / 8 : ℕ) : ℤ) - maskSum P i := by
      rw [Finset.sum_sub_distrib]; simp only [top, update_at, maskSum]
    simp only [nonceOf, modq, hg, e1]
    rw [show ∑ K, (((update (fun K => X K i) J (xJ i) K).val / 8 : ℕ) : ℤ) - maskSum P i - 2 * G * ((g i).val : ℤ) - G =
      y i + q * n by linarith]
    push_cast
    linear_combination (n : Fq) * Common.Regularity.q_zero
  · obtain ⟨n, hn⟩ := (hb i).2.2
    simp only [update_at]
    rw [hn]
    push_cast
    linear_combination (n : Fq) * Common.Regularity.q_zero

/-- The commitment, read backward on all coefficients. If the attempt's nonce is `y`, and
`ψ' = 16 (LowBits(A y - c s₂) + m') + U' + 8G - HighBits(A y - c s₂)` lies in the window of (T1), the rounding of the
commitment is `HighBits(A y - c s₂)` and the attempt opens `ψ'`. -/
theorem back_commit {A : Mat} {s : Pair} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ}
    {y : Vec 5 ℤ} (hb : Gyre.Online.Bounds c s (image A s)) (hn : nonceOf X P = modq y) {psi' : Vec 6 ℤ}
    (hpsi' : ∀ k, psi' k = 16 * (lowBits (A.app (modq y) - scale c (modq s.2)) k + mask'Sum P k) + dither'Sum P k +
      8 * G - (highBits (A.app (modq y) - scale c (modq s.2)) k).val)
    (h1 : ∀ k, 3648 ≤ psi' k ∧ psi' k < q - 3648) :
    w1Of (commit A X P) = highBits (A.app (modq y) - scale c (modq s.2)) ∧ psi'Of (commit A X P) c s = modq psi' := by
  have key (k : Fin (6 * 256)) : (w1Of (commit A X P) k).val = (highBits (A.app (modq y) - scale c (modq s.2)) k).val ∧
      ∃ n : ℤ, (((commit A X P 0 k).val + (commit A X P 1 k).val + (commit A X P 2 k).val : ℕ) : ℤ) -
        16 * scale c s.2 k = psi' k + q * n := by
    have he := abs_le.1 (hb.two k)
    have hx (K : Piece) : commit A X P K k = x'Of K (wOf A K (gOf X) (X K) (maskImage A (P K))) (dither'Of (P K)) k :=
      rfl
    have v0 : (commit A X P 0 k).val =
        (16 * (wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val + (dither'Of (P 0) k : ℕ)) % (16 * q) := by
      rw [hx, x'Of_val, if_neg (by decide), add_zero]
    have v1 : (commit A X P 1 k).val =
        (16 * (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val + (dither'Of (P 1) k : ℕ)) % (16 * q) := by
      rw [hx, x'Of_val, if_neg (by decide), add_zero]
    have v2 : (commit A X P 2 k).val =
        (16 * (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val + (dither'Of (P 2) k : ℕ) + 8 * G) % (16 * q) := by
      rw [hx, x'Of_val, if_pos rfl]
    obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem (commit A X P 0 k) (commit A X P 1 k) (commit A X P 2 k)
    have hsum := congrFun (sum_w A X P) k
    rw [Finset.sum_apply, Fin.sum_univ_three, Pi.add_apply, hn] at hsum
    set r := A.app (modq y) - scale c (modq s.2) with hr
    have hrk : r k = (A.app (modq y)) k - ((scale c s.2 k : ℤ) : Fq) := by
      rw [hr, Pi.sub_apply, Gyre.Online.scale_modq_apply]
    have hW : ((((wOf A 0 (gOf X) (X 0) (maskImage A (P 0)) k).val +
        (wOf A 1 (gOf X) (X 1) (maskImage A (P 1)) k).val + (wOf A 2 (gOf X) (X 2) (maskImage A (P 2)) k).val : ℕ) : ℤ) :
        Fq) = ((G * ((highBits r k).val : ℤ) + lowBits r k + scale c s.2 k + mask'Sum P k : ℤ) : Fq) := by
      have hl := Common.Regularity.hi_lo (r k)
      push_cast
      simp only [ZMod.natCast_zmod_val]
      rw [hsum]
      simp only [modq, highBits_form, lowBits_form]
      rw [← Common.Regularity.hi_lo (r k), hrk]
      ring
    obtain ⟨n, hn'⟩ := Common.Regularity.dvd_of_cast hW
    have hu : dither'Sum P k = ((dither'Of (P 0) k : ℕ) : ℤ) + ((dither'Of (P 1) k : ℕ) : ℤ) +
        ((dither'Of (P 2) k : ℕ) : ℤ) := Fin.sum_univ_three _
    have hp := hpsi' k
    have hb1 := h1 k
    rw [hu] at hp
    have C := commit_back (l := lowBits r k) (e := scale c s.2 k) (m' := mask'Sum P k) (n := -n)
      (w := (highBits r k).val) v0 v1 v2 (by push_cast at hn' ⊢; linarith) hS hN0 hN1 (ZMod.val_lt _) (ZMod.val_lt _)
      he.1 he.2 (by have h := hb1.1; rw [hp] at h; push_cast at h ⊢; linarith)
      (by have h := hb1.2; rw [hp] at h; push_cast at h ⊢; linarith)
    obtain ⟨C1, n', C2⟩ := C
    refine ⟨C1, n', ?_⟩
    rw [C2, hp]; push_cast; ring
  refine ⟨funext fun k => ZMod.val_injective 16 (key k).1, funext fun k => ?_⟩
  obtain ⟨n, hn⟩ := (key k).2
  have e := congrArg (Int.cast : ℤ → Fq) hn
  push_cast at e
  simp only [psi'Of, Fin.sum_univ_three, Gyre.Online.scale_modq_apply, modq]
  linear_combination e + (n : Fq) * Common.Regularity.q_zero

/-- **Backward.** A stock pass on a nonce of the box that signs, and Fit's draws that rebuild a passing view from its
signature, come from one hidden nonce piece with the rounding `g`: its nonce is the stock nonce, its dither is Fit's, and
the attempt on it and on Fit's attempt piece shows the same and gives the same signature. -/
theorem backward (hc : Covers) {H : Bytes → Out} {A : Mat} {s : Pair} {J : Piece} {X : Piece → NoncePiece}
    {g : Vec 5 (ZMod 8)} {P : Piece → AttemptPiece} {mu : Bytes} {x : Shown} {σ : Sig} {y : Vec 5 ℤ}
    {u : Vec 5 (ZMod 8)} {p : AttemptPiece} (hs : Gyre.Online.Short s) (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288)
    (hpass : passOut H A s mu (modq y) = some σ) (hfit : fitOut H A (image A s) J X g P σ u p = some x) :
    ∃ xJ : NoncePiece, gOf (update X J xJ) = g ∧ nonceOf (update X J xJ) (update P J p) = modq y ∧ dither xJ = u ∧
      drawsSettleOut H A s J (update X J xJ) (update P J p) mu = (x, some σ) := by
  unfold passOut at hpass
  dsimp only at hpass
  rw [cOf_gyre, ctOf_gyre] at hpass
  split_ifs at hpass with hc1
  obtain rfl := Option.some.inj hpass
  obtain ⟨hz, hlow, -⟩ := hc1
  unfold fitOut at hfit
  dsimp only at hfit
  rw [show sampleInBall (H (ctOf H mu (highBits (A.app (modq y))))) = cOf H mu (highBits (A.app (modq y))) from rfl,
    Gyre.Online.rest_eq] at hfit
  split_ifs at hfit with hf
  obtain rfl := Option.some.inj hfit
  obtain ⟨hpsi, hpsi', ok⟩ := hf
  set c := cOf H mu (highBits (A.app (modq y))) with hcdef
  set P' := update P J p with hP'
  set z := modq y + scale c (modq s.1) with hzdef
  set r := A.app (modq y) - scale c (modq s.2) with hrdef
  set Uf := ditherSum (update (fun K => dither (X K)) J u) with hUf
  set Psi : Vec 5 ℤ := fun i => 8 * (centred z i + maskSum P' i + G) + Uf i - (g i).val with hPsi
  set Psi' : Vec 6 ℤ := fun k => 16 * (lowBits r k + mask'Sum P' k) + dither'Sum P' k + 8 * G - (highBits r k).val
    with hPsi'
  have hb : Gyre.Online.Bounds c s (image A s) := Gyre.Online.bounds _ hs _
  have hpr (i : Fin (5 * 256)) : 0 ≤ Psi i ∧ Psi i < q := hpsi i
  have hpr' (k : Fin (6 * 256)) : 0 ≤ Psi' k ∧ Psi' k < q := hpsi' k
  have ok' : Passes (image A s) c (highBits r, modq Psi', modq Psi) := ok
  have hv (i : Fin (5 * 256)) : ((modq Psi i).val : ℤ) = Psi i :=
    Common.Regularity.val_of_int rfl (hpr i).1 (hpr i).2
  have hv' (k : Fin (6 * 256)) : ((modq Psi' k).val : ℤ) = Psi' k :=
    Common.Regularity.val_of_int rfl (hpr' k).1 (hpr' k).2
  have hcz (i : Fin (5 * 256)) : centred z i = y i + scale c s.1 i := by
    have := hy i; have := abs_le.1 (hb.one i)
    refine Common.Regularity.centred_of ?_ (by omega) (by omega)
    rw [hzdef, Pi.add_apply, Gyre.Online.scale_modq_apply, Int.cast_add]; rfl
  have hhi : highBits r = highBits (A.app (modq y)) := funext fun k => by
    have h2 := abs_le.1 (hb.two k)
    have h3 : |Common.Regularity.lo (r k)| < 261888 - 196 := by
      have := (size_lt_iff (by norm_num)).1 hlow k
      rewrite [lowBits_form] at this
      change (Common.Regularity.lo (r k)).natAbs < _ at this
      rw [abs_lt]; omega
    change Common.Regularity.hi (r k) = Common.Regularity.hi (A.app (modq y) k)
    rw [← Common.Regularity.hi_add h3 h2.1 h2.2, hrdef, Pi.sub_apply, Gyre.Online.scale_modq_apply, sub_add_cancel]
  obtain ⟨xJ, hg, hd, hn, hsum⟩ := back_nonce hc (J := J) (X := X) (g := g) (P := P') (y := y)
    (e := fun i => scale c s.1 i) (psi := Psi) (u := u) (fun i => abs_le.1 (hb.one i))
    (fun i => by show 8 * (centred z i + maskSum P' i + G) + Uf i - (g i).val = _; rw [hcz i])
    (fun i => by have := ok'.2.2 i; have e := hv i; dsimp only at this; omega)
  obtain ⟨hw1, hpc⟩ := back_commit (X := update X J xJ) (P := P') hb hn (psi' := Psi') (fun k => rfl)
    (fun k => by have := ok'.1 k; have e := hv' k; dsimp only at this; omega)
  have hψ : psiOf (update X J xJ) c s = modq Psi := funext fun i => by
    simp only [psiOf, Gyre.Online.scale_modq_apply, modq]
    rw [← hsum i]
    push_cast
    ring
  refine ⟨xJ, hg, hn, hd, ?_⟩
  unfold drawsSettleOut
  rw [show x's A (update X J xJ) (fun K => maskImage A (P' K)) (fun K => dither'Of (P' K)) = commit A (update X J xJ) P'
    from rfl]
  dsimp only
  rw [hw1, show cOf H mu (highBits r) = c by rw [hhi],
    show ctOf H mu (highBits r) = ctOf H mu (highBits (A.app (modq y))) by rw [hhi], hpc, hψ, if_pos ok', hg]
  refine Prod.ext (Prod.ext rfl ?_) (congrArg some ?_)
  · show some (dither (update X J xJ J), P' J) = some (u, p)
    rw [update_self, hd, hP', update_self]
  · have hU : ditherSum (fun K => dither (update X J xJ K)) = Uf := by
      rw [hUf]; congr 1; funext K
      by_cases h : K = J
      · subst h; simp [hd]
      · simp [h]
    rw [hU]
    unfold signature
    dsimp only
    have hzs : (fun i => (((((modq Psi i).val : ℤ) + (g i).val - Uf i) / 8 : ℤ) : Fq) - (G : Fq) - (maskSum P' i : Fq)) =
        z := funext fun i => by
      rw [hv i]
      have e8 : Psi i + (g i).val - Uf i = 8 * (centred z i + maskSum P' i + G) := by
        show 8 * (centred z i + maskSum P' i + G) + Uf i - (g i).val + (g i).val - Uf i = _; ring
      rw [e8, Int.mul_ediv_cancel_left _ (by norm_num)]
      have := congrFun (modq_centred z) i
      simp only [modq] at this
      push_cast
      rw [this]
      ring
    rw [hzs, Gyre.Online.rounded_key, hzdef, Gyre.Online.rest_eq, ← hrdef, Gyre.Online.makeHint_eq]
end Nunatak
