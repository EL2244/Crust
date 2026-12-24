import Stateless.Proof.Fit.Count
import Stateless.Proof.Fit.Arith
import Stateless.Proof.Uniform
/-! # From the stock side: a stock pass that signs and fits comes from one accepted draw

Fit rebuilds `ψ = 8 (z + m + G) + U - g` from a stock signature. Then `N = ψ - 8 c s₁` lies in the window of coverage,
and coverage gives the one lacking nonce piece with the rounding `g` and this `N`. Modulo 8 its dither is Fit's, its
nonce is the stock nonce, and the commitment of the attempt on it rounds to the stock high bits, so the attempt opens what
Fit rebuilt. -/
noncomputable section
namespace Stateless
open Classical Function Common
open Finset hiding image
open Nunatak (G NoncePiece View top dither dither_apply ctOf cOf signature cOf_gyre ctOf_gyre)
open Gyre.Online (passOut)
open scoped BigOperators

section Cover
/- Coverage of the nonce, read backward (in `Proof.Cover`): each rounding and each value of the window come from a lacking
piece. -/
variable (hcb : ∀ (J : Party) (X : Party → ZMod (8 * q)), ∃ a0 : ℤ, -63 ≤ a0 ∧ a0 ≤ 128 ∧
  ∀ (g : ZMod 8) (N : ℤ), a0 ≤ N → N < a0 + q → ∃ x, roundNonce (update X J x) = g ∧
    ((8 * q : ℕ) : ℤ) ∣ ((∑ j, (update X J x j).val : ℕ) : ℤ) - q * g.val - N)
include hcb

/-- The nonce, read backward on all coefficients: from `ψ = 8 (y + e + m + G) + U - g` in the window of (T3), where `U`
holds Fit's dither `u` in place of the lacking piece's, coverage gives a lacking nonce piece with the rounding `g`, the
dither `u` and the nonce `y`, whose pieces sum to `ψ - 8e` modulo `q`. -/
theorem back_nonce {J : Party} {X : Party → NoncePiece} {g : Vec 5 (ZMod 8)} {P : Party → AttemptPiece}
    {y e psi : Vec 5 ℤ} {u : Vec 5 (ZMod 8)} (he : ∀ i, -196 ≤ e i ∧ e i ≤ 196)
    (hpsi : ∀ i, psi i = 8 * (y i + e i + maskSum P i + G) + ditherSum (update (fun j => dither (X j)) J u) i -
      (g i).val)
    (h3 : ∀ i, 1696 ≤ psi i ∧ psi i < q - 1632) :
    ∃ xJ : NoncePiece, gOf (update X J xJ) = g ∧ dither xJ = u ∧ nonceOf (update X J xJ) P = modq y ∧
      ∀ i, (((∑ j, (update X J xJ j i).val : ℕ) : ℤ) : Fq) + 8 * (e i : Fq) = (psi i : Fq) := by
  have hx (i : Fin (5 * 256)) : ∃ xi : ZMod (8 * q), roundNonce (update (fun j => X j i) J xi) = g i ∧
      ((8 * q : ℕ) : ℤ) ∣ ((∑ j, (update (fun j => X j i) J xi j).val : ℕ) : ℤ) - q * (g i).val - (psi i - 8 * e i) := by
    obtain ⟨a0, l, r, h⟩ := hcb J (fun j => X j i)
    have := he i; have := h3 i
    exact h (g i) _ (by omega) (by simp only [q] at *; omega)
  choose xJ hxg hxd using hx
  have hb (i : Fin (5 * 256)) := nonce_back (J := J) (a := fun j => (update (fun j => X j i) J (xJ i) j).val)
    (d := fun j => (update (fun j => dither (X j)) J u j i).val)
    (fun j hj => by simp only [update_of_ne hj, dither_apply])
    (by simp only [update_self]; exact ZMod.val_lt _) (N := psi i - 8 * e i) (y := y i) (m := maskSum P i)
    (by rw [hpsi i]; simp only [ditherSum]; ring) (hxd i)
  have hg : gOf (update X J xJ) = g := funext fun i => by
    rw [gOf_update]; exact hxg i
  refine ⟨xJ, hg, funext fun i => ?_, funext fun i => ?_, fun i => ?_⟩
  · have h := (hb i).1
    simp only [update_self] at h
    refine ZMod.val_injective 8 ?_
    rw [dither_apply, h]
  · obtain ⟨n, hn⟩ := (hb i).2.1
    have e1 : ∑ j, (top (update X J xJ j) i - maskOf (P j) i) =
        ∑ j, (((update (fun j => X j i) J (xJ i) j).val / 8 : ℕ) : ℤ) - maskSum P i := by
      rw [Finset.sum_sub_distrib]; simp only [top, update_at, maskSum]
    simp only [nonceOf, modq, hg, e1]
    rw [show ∑ j, (((update (fun j => X j i) J (xJ i) j).val / 8 : ℕ) : ℤ) - maskSum P i - 2 * G * ((g i).val : ℤ) - G =
      y i + q * n by linarith]
    push_cast
    linear_combination (n : Fq) * Common.Regularity.q_zero
  · obtain ⟨n, hn⟩ := (hb i).2.2
    simp only [update_at]
    rw [hn]
    push_cast
    linear_combination (n : Fq) * Common.Regularity.q_zero
end Cover

/-- The commitment, read backward on all coefficients. If the attempt's nonce is `y`, and
`ψ' = 16 (LowBits(A y - c s₂) + m') + U' + 8G - HighBits(A y - c s₂)` lies in the window of (T1), the rounding of the
commitment is `HighBits(A y - c s₂)` and the attempt opens `ψ'`. -/
theorem back_commit {A : Mat} {s : Pair} {X : Party → NoncePiece} {P : Party → AttemptPiece} {c : Fin 256 → ℤ}
    {y : Vec 5 ℤ} (hb : Gyre.Online.Bounds c s (image A s)) (hn : nonceOf X P = modq y) {psi' : Vec 6 ℤ}
    (hpsi' : ∀ k, psi' k = 16 * (lowBits (A.app (modq y) - scale c (modq s.2)) k + mask'Sum P k) + dither'Sum P k +
      8 * G - (highBits (A.app (modq y) - scale c (modq s.2)) k).val)
    (h1 : ∀ k, 3728 ≤ psi' k ∧ psi' k < q - 3728) :
    w1At A X P = highBits (A.app (modq y) - scale c (modq s.2)) ∧ psi'At A X P c s = modq psi' := by
  have key (k : Fin (6 * 256)) : (w1At A X P k).val = (highBits (A.app (modq y) - scale c (modq s.2)) k).val ∧
      ∃ n : ℤ, (((shiftOf A (gOf X) k).val + ∑ j, (commitOf A X P j k).val : ℕ) : ℤ) - 16 * scale c s.2 k =
        psi' k + q * n := by
    have he := abs_le.1 (hb.two k)
    obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem (shiftOf A (gOf X) k) fun j => commitOf A X P j k
    have hsum := congrFun (sum_w A X P) k
    rw [Pi.add_apply, Finset.sum_apply, Pi.add_apply, hn] at hsum
    set r := A.app (modq y) - scale c (modq s.2) with hr
    have hrk : r k = (A.app (modq y)) k - ((scale c s.2 k : ℤ) : Fq) := by
      rw [hr, Pi.sub_apply, Gyre.Online.scale_modq_apply]
    have hW : (((((-A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G)) k).val +
        (∑ j, ((A.app (modq (top (X j))) - maskImage A (P j)) k).val) : ℕ) : ℤ) : Fq) =
        ((G * ((highBits r k).val : ℤ) + lowBits r k + scale c s.2 k + mask'Sum P k : ℤ) : Fq) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      push_cast at hsum
      rw [hsum]
      simp only [modq, highBits_form, lowBits_form]
      rw [← Common.Regularity.hi_lo (r k), hrk]
      ring
    obtain ⟨n, hn'⟩ := Common.Regularity.dvd_of_cast hW
    have hp := hpsi' k
    have hb1 := h1 k
    have C := commit_back (v := fun j => (commitOf A X P j k).val)
      (W := fun j => ((A.app (modq (top (X j))) - maskImage A (P j)) k).val) (u := fun j => ((P j).2.2 k : ℕ))
      (v0 := (shiftOf A (gOf X) k).val) (W0 := ((-A.app (modq fun i => 2 * G * ((gOf X i).val : ℤ) + G)) k).val)
      (l := lowBits r k) (e := scale c s.2 k) (m' := mask'Sum P k) (n := -n) (w := (highBits r k).val)
      (fun j => commit_val A X P j k) (shift_val A (gOf X) k) (by push_cast at hn' ⊢; linarith) hS hN0 hN1
      (ZMod.val_lt _) (ZMod.val_lt _) he.1 he.2
      (by have h := hb1.1; rw [hp] at h; simp only [dither'Sum] at h; push_cast at h ⊢; linarith)
      (by have h := hb1.2; rw [hp] at h; simp only [dither'Sum] at h; push_cast at h ⊢; linarith)
    obtain ⟨C1, n', C2⟩ := C
    refine ⟨C1, n', ?_⟩
    rw [C2, hp]; simp only [dither'Sum]; push_cast; ring
  refine ⟨funext fun k => ZMod.val_injective 16 (key k).1, funext fun k => ?_⟩
  obtain ⟨n, hn⟩ := (key k).2
  have e := congrArg (Int.cast : ℤ → Fq) hn
  push_cast at e
  simp only [psi'At, Gyre.Online.scale_modq_apply, modq]
  linear_combination e + (n : Fq) * Common.Regularity.q_zero

section Cover
variable (hcb : ∀ (J : Party) (X : Party → ZMod (8 * q)), ∃ a0 : ℤ, -63 ≤ a0 ∧ a0 ≤ 128 ∧
  ∀ (g : ZMod 8) (N : ℤ), a0 ≤ N → N < a0 + q → ∃ x, roundNonce (update X J x) = g ∧
    ((8 * q : ℕ) : ℤ) ∣ ((∑ j, (update X J x j).val : ℕ) : ℤ) - q * g.val - N)
include hcb

/-- **Backward.** A stock pass on a nonce of the box that signs, and Fit's draws that rebuild a passing view from its
signature, come from one lacking nonce piece with the rounding `g`: its nonce is the stock nonce, its dither is Fit's, and the
attempt on it and on Fit's attempt piece shows the same and gives the same signature. -/
theorem backward_of : Backward := by
  intro H A s J X g P mu x σ y u p hs hy hpass hfit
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
  set Uf := ditherSum (update (fun j => dither (X j)) J u) with hUf
  set Psi : Vec 5 ℤ := fun i => 8 * (centred z i + maskSum P' i + G) + Uf i - (g i).val with hPsi
  set Psi' : Vec 6 ℤ := fun k => 16 * (lowBits r k + ∑ j, mask'Of (P' j) k) + (∑ j, (((P' j).2.2 k : ℕ) : ℤ)) + 8 * G -
    (highBits r k).val with hPsi'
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
  obtain ⟨xJ, hg, hd, hn, hsum⟩ := back_nonce hcb (J := J) (X := X) (g := g) (P := P') (y := y)
    (e := fun i => scale c s.1 i) (psi := Psi) (u := u) (fun i => abs_le.1 (hb.one i))
    (fun i => by show 8 * (centred z i + maskSum P' i + G) + Uf i - (g i).val = _; rw [hcz i])
    (fun i => by have := ok'.2 i; have e := hv i; simp only [InResponseWindow] at this; omega)
  obtain ⟨hw1, hpc⟩ := back_commit (X := update X J xJ) (P := P') hb hn (psi' := Psi') (fun k => rfl)
    (fun k => by have := ok'.1.1 k; have e := hv' k; simp only [InLowWindow] at this; omega)
  have hψ : psiAt (update X J xJ) c s = modq Psi := funext fun i => by
    simp only [psiAt, Gyre.Online.scale_modq_apply, modq]
    rw [← hsum i]
    push_cast
    ring
  refine ⟨xJ, hg, hn, hd, ?_⟩
  rw [settle_eq, hw1, show cOf H mu (highBits r) = c by rw [hhi],
    show ctOf H mu (highBits r) = ctOf H mu (highBits (A.app (modq y))) by rw [hhi], hpc, hψ, if_pos ok', hg]
  refine Prod.ext (Prod.ext rfl ?_) (congrArg some ?_)
  · show some (dither (update X J xJ J), P' J) = some (u, p)
    rw [update_self, hd, hP', update_self]
  · have hU : ditherSum (fun j => dither (update X J xJ j)) = Uf := by
      rw [hUf]; congr 1; funext j
      by_cases h : j = J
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
end Cover
end Stateless
