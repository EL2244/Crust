import Nunatak.Band.Proof.OneLaw.Draws
import Nunatak.Proof.OneLaw.Backward
import Nunatak.Proof.Cover
/-! # From the stock side: a stock pass that signs and fits comes from one accepted draw

Fit rebuilds `ψ = 8 (z + G) + U - g` from a stock signature. If Fit's test passes, `ψ` and `ψ'` lie in the windows, so
`N = ψ - 8 c s₁` lies in the window of coverage at precision 17, and coverage gives the one hidden nonce piece with the
rounding `g` and this `N`. Modulo 8 its dither is Fit's, its nonce is the stock nonce, and the commitment of the attempt
on it and on Fit's hidden dither rounds to the stock high bits at precision 16, so the attempt opens what Fit rebuilt. -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open Nunatak (known1 known2 rnd_update val_update rep_dvd8 update_at nonce_back dither_apply piece_cases modq_val)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (passOut cOf ctOf)
open scoped BigOperators

theorem cell17 : cell 17 = 64 := by unfold cell; norm_num

/-- Coverage of a nonce with the hidden piece in place `J`, at precision 17: each rounding and each value of the window
come from a hidden piece. -/
theorem cover_hidden (J : Piece) (Y : Piece → ZMod (8 * q)) :
    ∃ a0 : ℤ, -64 ≤ a0 ∧ a0 ≤ 64 ∧ ∀ (g : ZMod 8) (N : ℤ), a0 ≤ N → N < a0 + q →
      ∃ x, rnd 8 17 (update Y J x 0) (update Y J x 1) (update Y J x 2) = g ∧
        ((8 * q : ℕ) : ℤ) ∣ (((update Y J x 0).val + (update Y J x 1).val + (update Y J x 2).val : ℕ) : ℤ) -
          q * g.val - N := by
  obtain ⟨a0, l, u, -, hu⟩ := Nunatak.covers 8 17 (known1 J Y) (known2 J Y) (by norm_num) (by norm_num)
    (by norm_num)
  rw [cell17] at l u
  refine ⟨a0, by exact_mod_cast l, by exact_mod_cast u, fun g N h0 h1 => ?_⟩
  obtain ⟨x, ⟨hx, hN⟩, -⟩ := hu g N h0 h1
  refine ⟨x, by rw [rnd_update, hx], ?_⟩
  have := rep_dvd8 (b := 17) a0 (known1 J Y) (known2 J Y) x
  rwa [hx, hN, ← val_update] at this

/-- Each rounding comes from exactly `q` hidden pieces of one coefficient of a nonce. -/
theorem card_fiber (J : Piece) (Y : Piece → ZMod (8 * q)) (g : ZMod 8) :
    #{x : ZMod (8 * q) | rnd 8 17 (update Y J x 0) (update Y J x 1) (update Y J x 2) = g} = q := by
  obtain ⟨a0, -, -, hw, hu⟩ := Nunatak.covers 8 17 (known1 J Y) (known2 J Y) (by norm_num) (by norm_num)
    (by norm_num)
  have hI : #(Finset.Ico a0 (a0 + q)) = q := by simp
  refine (Finset.card_bij (t := Finset.Ico a0 (a0 + (q : ℤ)))
    (fun x _ => repFrom 8 a0 (rem 8 17 (known1 J Y) (known2 J Y) x)) ?_ ?_ ?_).trans hI
  · intro x _
    rw [Finset.mem_Ico]
    exact ⟨by unfold repFrom; omega, hw x⟩
  · intro x1 h1 x2 h2 e
    simp only [mem_filter, mem_univ, true_and, rnd_update] at h1 h2
    exact (hu g _ (by unfold repFrom; omega) (hw x1)).unique ⟨h1, rfl⟩ ⟨h2, e.symm⟩
  · intro N hN
    rw [Finset.mem_Ico] at hN
    obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hu g N hN.1 hN.2
    exact ⟨x, by simp only [mem_filter, mem_univ, true_and, rnd_update, hx1], hx2⟩

/-- The hidden nonce pieces that give a rounding number `q^1280`. -/
theorem card_nonceFiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    #{x : NoncePiece | gOf (update X J x) = g} = q ^ 1280 := by
  have e : ({x : NoncePiece | gOf (update X J x) = g} : Finset NoncePiece) = Fintype.piFinset fun i =>
      ({a : ZMod (8 * q) | rnd 8 17 (update (fun K => X K i) J a 0) (update (fun K => X K i) J a 1)
        (update (fun K => X K i) J a 2) = g i} : Finset (ZMod (8 * q))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, gOf, update_at]
  rw [e, Fintype.card_piFinset]
  simp only [card_fiber, prod_const, card_univ, Fintype.card_fin]

/-- The commitment on one coefficient, read backward. Let the pieces be `16 W_K + u'_K` modulo `16q`, with `8G` added to
the third, and let the `W_K` sum to `G w + l + e` modulo `q`. If `ψ' = 16 l + U' + 8G - w` lies in the window and
`|e| ≤ β`, then the rounding of the three pieces at precision 16 is `w` and they sum to `ψ' + 16 e` modulo `q`. -/
theorem commit_back {v0 v1 v2 W0 W1 W2 u0 u1 u2 g' w : ℕ} {l e n N t : ℤ}
    (h0 : v0 = (16 * W0 + u0) % (16 * q)) (h1 : v1 = (16 * W1 + u1) % (16 * q))
    (h2 : v2 = (16 * W2 + u2 + 8 * G) % (16 * q)) (hW : ((W0 + W1 + W2 : ℕ) : ℤ) = G * w + l + e + q * n)
    (hS : ((v0 + v1 + v2 : ℕ) : ℤ) = q * g' + N + 16 * q * t) (N0 : -128 ≤ N) (N1 : N < q + 128) (hg : g' < 16)
    (hw : w < 16) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (p0 : 3264 ≤ 16 * l + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w)
    (p1 : 16 * l + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w < q - 3264) :
    g' = w ∧ ∃ n' : ℤ, ((v0 + v1 + v2 : ℕ) : ℤ) - 16 * e = 16 * l + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w + q * n' := by
  have q0 := Nat.mod_add_div (16 * W0 + u0) (16 * q)
  have q1 := Nat.mod_add_div (16 * W1 + u1) (16 * q)
  have q2 := Nat.mod_add_div (16 * W2 + u2 + 8 * G) (16 * q)
  rw [← h0] at q0; rw [← h1] at q1; rw [← h2] at q2
  generalize (16 * W0 + u0) / (16 * q) = a0 at q0
  generalize (16 * W1 + u1) / (16 * q) = a1 at q1
  generalize (16 * W2 + u2 + 8 * G) / (16 * q) = a2 at q2
  have k0 : ((v0 + v1 + v2 : ℕ) : ℤ) = q * w + (16 * l + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w) + 16 * e +
      16 * q * (n - a0 - a1 - a2) := by
    simp only [G, q] at *; push_cast at *; linarith
  have k1 : N - (16 * l + ((u0 + u1 + u2 : ℕ) : ℤ) + 8 * G - w + 16 * e) =
      q * ((w : ℤ) - g' + 16 * (n - a0 - a1 - a2) - 16 * t) := by
    rw [hS] at k0; linarith
  generalize (w : ℤ) - g' + 16 * (n - a0 - a1 - a2) - 16 * t = D at k1
  have hD : D = 0 := by simp only [G, q] at *; push_cast at *; omega
  subst hD
  refine ⟨by simp only [G, q] at *; push_cast at *; omega, ⟨w + 16 * (n - a0 - a1 - a2), by rw [k0]; push_cast; ring⟩⟩

/-- The nonce, read backward on all coefficients: from `ψ = 8 (y + e + G) + U - g` in the window, where `U` holds Fit's
dither `d` in place of the hidden piece's, coverage gives a hidden nonce piece with the rounding `g`, the dither `d` and
the nonce `y`, whose pieces sum to `ψ - 8e` modulo `q`. -/
theorem back_nonce {J : Piece} {X : Piece → NoncePiece} {g : Vec 5 (ZMod 8)} {y e psi : Vec 5 ℤ}
    {d : Vec 5 (ZMod 8)} (he : ∀ i, -196 ≤ e i ∧ e i ≤ 196)
    (hpsi : ∀ i, psi i = 8 * (y i + e i + G) + ditherSum (update (fun K => dither (X K)) J d) i - (g i).val)
    (h3 : ∀ i, 1632 ≤ psi i ∧ psi i < q - 1632) :
    ∃ xJ : NoncePiece, gOf (update X J xJ) = g ∧ dither xJ = d ∧ nonceOf (update X J xJ) = modq y ∧
      ∀ i, (((∑ K, (update X J xJ K i).val : ℕ) : ℤ) : Fq) + 8 * (e i : Fq) = (psi i : Fq) := by
  have hx (i : Fin (5 * 256)) : ∃ xi : ZMod (8 * q),
      rnd 8 17 (update (fun K => X K i) J xi 0) (update (fun K => X K i) J xi 1) (update (fun K => X K i) J xi 2) =
        g i ∧
      ((8 * q : ℕ) : ℤ) ∣ (((update (fun K => X K i) J xi 0).val + (update (fun K => X K i) J xi 1).val +
        (update (fun K => X K i) J xi 2).val : ℕ) : ℤ) - q * (g i).val - (psi i - 8 * e i) := by
    obtain ⟨a0, l, r, h⟩ := cover_hidden J (fun K => X K i)
    have := he i; have := h3 i
    exact h (g i) _ (by omega) (by omega)
  choose xJ hxg hxd using hx
  have hb (i : Fin (5 * 256)) := nonce_back (J := J) (a := fun K => (update (fun K => X K i) J (xJ i) K).val)
    (d := fun K => (update (fun K => dither (X K)) J d K i).val)
    (fun K hK => by simp only [update_of_ne hK, dither_apply])
    (by simp only [update_self]; exact ZMod.val_lt _) (N := psi i - 8 * e i) (y := y i) (m := 0)
    (by rw [hpsi i]; simp only [ditherSum]; ring) (by simpa only [Fin.sum_univ_three] using hxd i)
  have hg : gOf (update X J xJ) = g := funext fun i => by
    simp only [gOf, update_at]; exact hxg i
  refine ⟨xJ, hg, funext fun i => ?_, funext fun i => ?_, fun i => ?_⟩
  · have h := (hb i).1
    simp only [update_self] at h
    refine ZMod.val_injective 8 ?_
    rw [dither_apply, h]
  · obtain ⟨n, hn⟩ := (hb i).2.1
    have e1 : ∑ K, top (update X J xJ K) i = ∑ K, (((update (fun K => X K i) J (xJ i) K).val / 8 : ℕ) : ℤ) := by
      simp only [top, update_at]
    simp only [nonceOf, modq, hg, e1]
    rw [show ∑ K, (((update (fun K => X K i) J (xJ i) K).val / 8 : ℕ) : ℤ) - 2 * G * ((g i).val : ℤ) - G =
      y i + q * n by linarith]
    push_cast
    linear_combination (n : Fq) * Common.Regularity.q_zero
  · obtain ⟨n, hn⟩ := (hb i).2.2
    simp only [update_at]
    rw [hn]
    push_cast
    linear_combination (n : Fq) * Common.Regularity.q_zero

/-- The commitment, read backward on all coefficients. If the attempt's nonce is `y`, and
`ψ' = 16 LowBits(A y - c s₂) + U' + 8G - HighBits(A y - c s₂)` lies in the window, the rounding of the commitment is
`HighBits(A y - c s₂)` and the attempt opens `ψ'`. -/
theorem back_commit {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither} {c : Fin 256 → ℤ}
    {y : Vec 5 ℤ} (hb : Gyre.Online.Bounds c s (image A s)) (hn : nonceOf X = modq y) {psi' : Vec 6 ℤ}
    (hpsi' : ∀ k, psi' k = 16 * lowBits (A.app (modq y) - scale c (modq s.2)) k + dSum u k +
      8 * G - (highBits (A.app (modq y) - scale c (modq s.2)) k).val)
    (h1 : ∀ k, 3264 ≤ psi' k ∧ psi' k < q - 3264) :
    highOf A X u = highBits (A.app (modq y) - scale c (modq s.2)) ∧ psi'Of (commit A X u) c s = modq psi' := by
  have key (k : Fin (6 * 256)) : (highOf A X u k).val = (highBits (A.app (modq y) - scale c (modq s.2)) k).val ∧
      ∃ n : ℤ, (((commit A X u 0 k).val + (commit A X u 1 k).val + (commit A X u 2 k).val : ℕ) : ℤ) -
        16 * scale c s.2 k = psi' k + q * n := by
    have he := abs_le.1 (hb.two k)
    have hx (K : Piece) : commit A X u K k = x'Of K (wOf A K (gOf X) (X K) 0) (u K) k := rfl
    have v0 : (commit A X u 0 k).val = (16 * (wOf A 0 (gOf X) (X 0) 0 k).val + (u 0 k : ℕ)) % (16 * q) := by
      rw [hx, Nunatak.x'Of_val, if_neg (by decide), add_zero]
    have v1 : (commit A X u 1 k).val = (16 * (wOf A 1 (gOf X) (X 1) 0 k).val + (u 1 k : ℕ)) % (16 * q) := by
      rw [hx, Nunatak.x'Of_val, if_neg (by decide), add_zero]
    have v2 : (commit A X u 2 k).val =
        (16 * (wOf A 2 (gOf X) (X 2) 0 k).val + (u 2 k : ℕ) + 8 * G) % (16 * q) := by
      rw [hx, Nunatak.x'Of_val, if_pos rfl]
    obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem (commit A X u 0 k) (commit A X u 1 k) (commit A X u 2 k)
    have hsum := congrFun (sum_w A X) k
    rw [Finset.sum_apply, Fin.sum_univ_three, hn] at hsum
    set r := A.app (modq y) - scale c (modq s.2) with hr
    have hrk : r k = (A.app (modq y)) k - ((scale c s.2 k : ℤ) : Fq) := by
      rw [hr, Pi.sub_apply, Gyre.Online.scale_modq_apply]
    have hW : ((((wOf A 0 (gOf X) (X 0) 0 k).val + (wOf A 1 (gOf X) (X 1) 0 k).val +
        (wOf A 2 (gOf X) (X 2) 0 k).val : ℕ) : ℤ) : Fq) =
        ((G * ((highBits r k).val : ℤ) + lowBits r k + scale c s.2 k : ℤ) : Fq) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      rw [hsum]
      simp only [highBits_form, lowBits_form]
      rw [← Common.Regularity.hi_lo (r k), hrk]
      ring
    obtain ⟨n, hn'⟩ := Common.Regularity.dvd_of_cast hW
    have hu : dSum u k = ((u 0 k : ℕ) : ℤ) + ((u 1 k : ℕ) : ℤ) + ((u 2 k : ℕ) : ℤ) := by
      simp only [dSum, ditherInt, Fin.sum_univ_three]
    have hp := hpsi' k
    have hb1 := h1 k
    rw [hu] at hp
    have C := commit_back (l := lowBits r k) (e := scale c s.2 k) (n := -n)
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
/-- **Backward.** A stock pass on a nonce of the box that signs, and Fit's draws that rebuild a passing outcome from its
signature, come from one hidden nonce piece with the rounding `g`: its nonce is the stock nonce, its dither is Fit's, and
the attempt on it, with Fit's hidden dither and offsets, shows the same and gives the same signature. -/
theorem backward {H : Bytes → Out} {A : Mat} {s : Pair} {n : Named} {xs : Shown} {σ : Sig} {y : Vec 5 ℤ}
    {d : Vec 5 (ZMod 8)} {u : Dither} {ζ : Offsets} {mu : Bytes} (hs : Gyre.Online.Short s)
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288)
    (hpass : passOut H A s mu (modq y) = some σ) (hfit : fitOut H A (image A s) n σ d u ζ = some xs) :
    ∃ xJ : NoncePiece, gOf (update n.X n.J xJ) = n.g ∧ nonceOf (update n.X n.J xJ) = modq y ∧ dither xJ = d ∧
      settleOut H A s n xJ u ζ mu = (xs, some σ) := by
  unfold passOut at hpass
  dsimp only at hpass
  rw [Nunatak.cOf_gyre, Nunatak.ctOf_gyre] at hpass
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
  set u' := update n.u n.J u with hu'
  set z := modq y + scale c (modq s.1) with hzdef
  set r := A.app (modq y) - scale c (modq s.2) with hrdef
  set Uf := ditherSum (update (fun K => dither (n.X K)) n.J d) with hUf
  set Psi : Vec 5 ℤ := fun i => 8 * (centred z i + G) + Uf i - (n.g i).val with hPsi
  set Psi' : Vec 6 ℤ := fun k => 16 * lowBits r k + (∑ K, ditherInt (u' K) k) + 8 * G - (highBits r k).val
    with hPsi'
  have hb : Gyre.Online.Bounds c s (image A s) := Gyre.Online.bounds _ hs _
  have w := windows_of_accepts ok
  rw [sum_parts] at w
  dsimp only at w
  have hv (i : Fin (5 * 256)) : ((modq Psi i).val : ℤ) = Psi i :=
    Common.Regularity.val_of_int rfl (hpsi i).1 (hpsi i).2
  have hv' (k : Fin (6 * 256)) : ((modq Psi' k).val : ℤ) = Psi' k :=
    Common.Regularity.val_of_int rfl (hpsi' k).1 (hpsi' k).2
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
  obtain ⟨xJ, hg, hd, hn, hsum⟩ := back_nonce (J := n.J) (X := n.X) (g := n.g) (y := y)
    (e := fun i => scale c s.1 i) (psi := Psi) (d := d) (fun i => abs_le.1 (hb.one i))
    (fun i => by show 8 * (centred z i + G) + Uf i - (n.g i).val = _; rw [hcz i])
    (fun i => by have := w.1 i; have := hv i; omega)
  obtain ⟨hw1, hpc⟩ := back_commit (X := update n.X n.J xJ) (u := u') hb hn (psi' := Psi') (fun k => rfl)
    (fun k => by have := w.2 k; have := hv' k; omega)
  have hψ : psiOf (update n.X n.J xJ) c s = modq Psi := funext fun i => by
    simp only [psiOf, Gyre.Online.scale_modq_apply, modq]
    rw [← hsum i]
    push_cast
    ring
  refine ⟨xJ, hg, hn, hd, ?_⟩
  have hU : ditherSum (fun K => dither (update n.X n.J xJ K)) = Uf := by
    rw [hUf, ← hd, dither_update]
  obtain ⟨pv, hpv⟩ := Option.ne_none_iff_exists'.mp ok
  unfold settleOut
  dsimp only
  rw [hw1, show cOf H mu (highBits r) = c by rw [hhi],
    show ctOf H mu (highBits r) = ctOf H mu (highBits (A.app (modq y))) by rw [hhi], hpc, hψ, hg, hU]
  refine Prod.ext rfl ?_
  dsimp only
  rw [hpv, Option.map_some]
  refine congrArg some ?_
  unfold signature
  dsimp only
  have hzs : (fun i => (((((modq Psi i).val : ℤ) + (n.g i).val - Uf i) / 8 : ℤ) : Fq) - (G : Fq) -
      ((0 : Vec 5 ℤ) i : Fq)) = z := funext fun i => by
    rw [hv i]
    have e8 : Psi i + (n.g i).val - Uf i = 8 * (centred z i + G) := by
      show 8 * (centred z i + G) + Uf i - (n.g i).val + (n.g i).val - Uf i = _; ring
    rw [e8, Int.mul_ediv_cancel_left _ (by norm_num)]
    have := congrFun (modq_centred z) i
    simp only [modq] at this
    push_cast
    rw [this]
    simp
  rw [hzs, Gyre.Online.rounded_key, hzdef, Gyre.Online.rest_eq, ← hrdef, Gyre.Online.makeHint_eq]
end Nunatak.Band
