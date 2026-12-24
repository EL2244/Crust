import Nunatak.Proof.Rate.Defs
import Nunatak.Proof.Rate.Early
import Nunatak.Proof.OneLaw.Count
import Nunatak.Proof.Cover
/-! # A nonce that fits gives a draw that passes

Fix the three attempt pieces and two nonce pieces. For a nonce `y` that fits the windows, and for every rounding `g` and dither
`u`, coverage gives a hidden nonce piece with that rounding, dither and nonce, and its view is roomy. The three values are
read from the piece, so there are at least `8^1280 · 8^1280` passing pieces for each nonce that fits, among `(8q)^1280`. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Function Common Common.Regularity
open Finset hiding image
open scoped BigOperators

/-- The windows of an attempt with the attempt pieces `P`. -/
def windows (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (P : Piece → AttemptPiece) : Windows where
  good a := Whole (cOf H mu a) ∧ CalmChallenge (image A s) (cOf H mu a)
  z a i := -523563 - maskSum P i - scale (cOf H mu a) s.1 i
  r a k := -261651 - mask'Sum P k + scale (cOf H mu a) s.2 k
  m a k := (scale (cOf H mu a) (low (image A s)) k).natAbs
  up a k := 0 ≤ scale (cOf H mu a) (low (image A s)) k

theorem maskSum_range (P : Piece → AttemptPiece) (i : Fin (5 * 256)) : -513 ≤ maskSum P i ∧ maskSum P i ≤ 510 := by
  have hm : maskSum P i = maskOf (P 0) i + maskOf (P 1) i + maskOf (P 2) i := Fin.sum_univ_three _
  have m0 := mask_range (P 0) i
  have m1 := mask_range (P 1) i
  have m2 := mask_range (P 2) i
  omega

theorem ditherSum_range (d : Piece → Vec 5 (ZMod 8)) (i : Fin (5 * 256)) : 0 ≤ ditherSum d i ∧ ditherSum d i ≤ 21 := by
  have hm : ditherSum d i = ((d 0 i).val : ℤ) + ((d 1 i).val : ℤ) + ((d 2 i).val : ℤ) := Fin.sum_univ_three _
  have m0 := ZMod.val_lt (d 0 i)
  have m1 := ZMod.val_lt (d 1 i)
  have m2 := ZMod.val_lt (d 2 i)
  omega

variable {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {P : Piece → AttemptPiece}

theorem windows_valid (hs : Gyre.Online.Short s) : (windows H A s mu P).Valid := by
  have hb (a : Vec 6 (ZMod 16)) : Gyre.Online.Bounds (cOf H mu a) s (image A s) := Gyre.Online.bounds _ hs _
  refine ⟨⟨fun a i => ?_, fun a k => ?_, fun a k => ?_⟩, fun a ha => ?_⟩
  · have := maskSum_range P i; have := abs_le.1 ((hb a).one i)
    simp only [windows]; omega
  · have := Witness.mask'Sum_range P k; have := abs_le.1 ((hb a).two k)
    simp only [windows]; omega
  · have := abs_le.1 ((hb a).low k)
    simp only [windows]; omega
  · have h : ∑ k, |scale (cOf H mu a) (low (image A s)) k| ≤ 21504000 := ha.2
    have e : ((∑ k, (scale (cOf H mu a) (low (image A s)) k).natAbs : ℕ) : ℤ) =
        ∑ k, |scale (cOf H mu a) (low (image A s)) k| := by
      rw [Nat.cast_sum]; exact sum_congr rfl fun k _ => Int.natCast_natAbs _
    rw [← e] at h
    simp only [windows]
    generalize ∑ k, (scale (cOf H mu a) (low (image A s)) k).natAbs = S at h ⊢
    omega

/-- What a passing draw meets: a whole challenge, a roomy view and (T3). -/
def Good (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : Prop :=
  Whole (cOf H mu (w1Of (commit A X P))) ∧
    Roomy (image A s) (cOf H mu (w1Of (commit A X P))) (w1Of (commit A X P))
      (psi'Of (commit A X P) (cOf H mu (w1Of (commit A X P))) s) ∧
    ∀ i, 1696 ≤ (psiOf X (cOf H mu (w1Of (commit A X P))) s i).val ∧
      (psiOf X (cOf H mu (w1Of (commit A X P))) s i).val < q - 1696

/-- The same for a challenge `c` and high bits `a` given in advance. -/
theorem draw_core {c : Fin 256 → ℤ} (hb : Gyre.Online.Bounds c s (image A s)) (J : Piece) (X : Piece → NoncePiece)
    (g u : Vec 5 (ZMod 8)) {y : Vec 5 Fq} {a : Vec 6 (ZMod 16)}
    (hz : ∀ i, y i ∈ span (-523563 - maskSum P i - scale c s.1 i) 1047125)
    (hr : ∀ k, A.app y k ∈ span (523776 * ((a k).val : ℤ) + (-261651 - mask'Sum P k + scale c s.2 k)) 523301)
    {Z : Finset (Fin (6 * 256))} (hcount : #Z ≤ 55)
    (hZ : ∀ k, A.app y k ∈ endSpan (523776 * ((a k).val : ℤ) + (-261651 - mask'Sum P k + scale c s.2 k))
      (scale c (low (image A s)) k).natAbs (decide (0 ≤ scale c (low (image A s)) k)) → k ∈ Z) :
    ∃ x, gOf (update X J x) = g ∧ dither x = u ∧ nonceOf (update X J x) P = y ∧ w1Of (commit A (update X J x) P) = a ∧
      Roomy (image A s) c a (psi'Of (commit A (update X J x) P) c s) ∧
      ∀ i, 1696 ≤ (psiOf (update X J x) c s i).val ∧ (psiOf (update X J x) c s i).val < q - 1696 := by
  choose j j0 j1 je using fun i => mem_span.1 (hz i)
  choose l l0 l1 le using fun k => mem_span.1 (hr k)
  obtain rfl : y = modq j := funext je
  have hlow (k : Fin (6 * 256)) : (A.app (modq j) - scale c (modq s.2)) k =
      523776 * ((a k).val : Fq) + ((l k - 523776 * (a k).val - scale c s.2 k : ℤ) : Fq) := by
    rw [Pi.sub_apply, Gyre.Online.scale_modq_apply, le k]; push_cast; ring
  have range (k : Fin (6 * 256)) : -261651 - mask'Sum P k ≤ l k - 523776 * (a k).val - scale c s.2 k ∧
      l k - 523776 * (a k).val - scale c s.2 k ≤ 261649 - mask'Sum P k := by
    have := l0 k; have := l1 k; push_cast at *; omega
  have hhi : highBits (A.app (modq j) - scale c (modq s.2)) = a := funext fun k => by
    have := range k; have := Witness.mask'Sum_range P k
    rewrite [highBits_form]; exact hi_of (hlow k) (by omega) (by omega)
  have hlo (k : Fin (6 * 256)) : lowBits (A.app (modq j) - scale c (modq s.2)) k =
      l k - 523776 * (a k).val - scale c s.2 k := by
    have := range k; have := Witness.mask'Sum_range P k
    rewrite [lowBits_form]; exact lo_of (hlow k) (by omega) (by omega)
  let psi : Vec 5 ℤ := fun i => 8 * (j i + scale c s.1 i + maskSum P i + G) +
    ditherSum (update (fun K => dither (X K)) J u) i - (g i).val
  have h3 (i : Fin (5 * 256)) : 1696 ≤ psi i ∧ psi i < q - 1696 := by
    have := j0 i; have := j1 i; have := ditherSum_range (update (fun K => dither (X K)) J u) i
    have := ZMod.val_lt (g i)
    simp only [psi, G, q] at *
    push_cast at *
    omega
  obtain ⟨x, hg, hd, hn, hsum⟩ := back_nonce covers (J := J) (X := X) (g := g) (P := P) (y := j)
    (e := fun i => scale c s.1 i) (psi := psi) (u := u) (fun i => abs_le.1 (hb.one i)) (fun i => rfl) h3
  let psi' : Vec 6 ℤ := fun k => 16 * (l k - 523776 * (a k).val - scale c s.2 k + mask'Sum P k) + dither'Sum P k +
    8 * G - (a k).val
  have h1 (k : Fin (6 * 256)) : 3775 ≤ psi' k ∧ psi' k < q - 3775 := by
    have := range k; have := Witness.dither'Sum_range P k; have := ZMod.val_lt (a k)
    simp only [psi', G, q] at *
    push_cast at *
    omega
  obtain ⟨hw1, hpc⟩ := back_commit (X := update X J x) (P := P) hb hn (psi' := psi') (fun k => by rw [hlo, hhi])
    (fun k => by have := h1 k; omega)
  rw [hhi] at hw1
  have hψ : psiOf (update X J x) c s = modq psi := funext fun i => by
    simp only [psiOf, Gyre.Online.scale_modq_apply, modq]
    rw [← hsum i]
    push_cast
    ring
  have hv (i : Fin (5 * 256)) : ((modq psi i).val : ℤ) = psi i := by
    have := h3 i
    exact Regularity.val_of_int rfl (by omega) (by simp only [q] at this; push_cast at this; omega)
  have hv' (k : Fin (6 * 256)) : ((modq psi' k).val : ℤ) = psi' k := by
    have := h1 k
    exact Regularity.val_of_int rfl (by omega) (by simp only [q] at this; push_cast at this; omega)
  refine ⟨x, hg, hd, hn, hw1, ?_⟩
  rw [hpc, hψ]
  refine ⟨⟨fun k => ?_, le_trans (card_le_card fun k hk => ?_) hcount⟩, fun i => ?_⟩
  · have := h1 k; have := hv' k; simp only [q] at *; push_cast at *; omega
  · rw [mem_filter] at hk
    refine hZ k ?_
    have h2 := hk.2
    rw [hv' k] at h2
    have := range k; have := Witness.dither'Sum_range P k
    rw [le k, endSpan]
    simp only [psi', G] at h2
    push_cast at h2
    split_ifs with hup
    · rw [decide_eq_true_eq] at hup
      exact mem_span.2 ⟨l k, by omega, by omega, rfl⟩
    · rw [decide_eq_true_eq] at hup
      exact mem_span.2 ⟨l k, by omega, by omega, rfl⟩
  · have := h3 i; have := hv i; simp only [q] at *; push_cast at *; omega

theorem Windows.Fits.ends {V : Windows} {y : Vec 5 Fq} {w : Vec 6 Fq} (h : V.Fits y w) :
    ∃ Z : Finset (Fin (6 * 256)), #Z ≤ 55 ∧
      ∀ k, w k ∈ endSpan (V.start (highBits w) k) (V.m (highBits w) k) (V.up (highBits w) k) → k ∈ Z :=
  ⟨_, h.2.2.2, fun k hk => by rw [mem_filter]; exact ⟨mem_univ _, hk⟩⟩

set_option linter.constructorNameAsVariable false in
/-- **A nonce that fits gives a draw that passes**, for every rounding and dither. -/
theorem draw_of_fits (hs : Gyre.Online.Short s) (J : Piece) (X : Piece → NoncePiece) (g u : Vec 5 (ZMod 8)) {y : Vec 5 Fq}
    (hf : (windows H A s mu P).Fits y (A.app y)) :
    ∃ x, gOf (update X J x) = g ∧ dither x = u ∧ nonceOf (update X J x) P = y ∧ Good H A s mu (update X J x) P := by
  obtain ⟨Z, hcount, hZ⟩ := hf.ends
  obtain ⟨hgood, hz, hr, -⟩ := hf
  generalize highBits (A.app y) = a at hgood hz hr hZ
  simp only [windows, Windows.start] at hgood hz hr hZ
  have hb : Gyre.Online.Bounds (cOf H mu a) s (image A s) := Gyre.Online.bounds _ hs _
  obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := draw_core hb J X g u hz hr hcount hZ
  refine ⟨x, h1, h2, h3, ?_⟩
  unfold Good
  rw [h4]
  exact ⟨hgood.1, h5, h6⟩

theorem card_mul_le {α β γ : Type} [Fintype α] [Fintype β] (B : Finset γ) (F : γ → Prop) [DecidablePred F]
    (Gd : α → Prop) [DecidablePred Gd] (φ₁ φ₂ : α → β) (φ₃ : α → γ)
    (h : ∀ g u y, F y → ∃ x, φ₁ x = g ∧ φ₂ x = u ∧ φ₃ x = y ∧ Gd x) :
    Fintype.card β * (Fintype.card β * #{y ∈ B | F y}) ≤ #{x | Gd x} := by
  rw [← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_surjOn (fun x => (φ₁ x, φ₂ x, φ₃ x)) ?_
  rintro ⟨g, u, y⟩ hy
  obtain ⟨x, h1, h2, h3, h4⟩ := h g u y (mem_filter.1 (mem_product.1 (mem_product.1 (mem_coe.1 hy)).2).2).2
  exact ⟨x, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h4⟩), by simp only [h1, h2, h3]⟩

set_option linter.constructorNameAsVariable false in
/-- If each nonce with the property `Q` gives a draw that passes, for every rounding and dither, a uniform hidden nonce piece
passes at least `κ` times as often as a nonce of the stock range has `Q`. -/
theorem count_of_draws (J : Piece) (X : Piece → NoncePiece) (Q : Vec 5 Fq → Prop)
    (h : ∀ g u y, Q y → ∃ x, gOf (update X J x) = g ∧ dither x = u ∧ nonceOf (update X J x) P = y ∧
      Good H A s mu (update X J x) P) :
    Gyre.Online.kappa * (𝔼 y ∈ box, if Q y then (1 : ℝ) else 0) ≤
      𝔼 x : NoncePiece, if Good H A s mu (update X J x) P then (1 : ℝ) else 0 := by
  have key := card_mul_le box Q (fun x => Good H A s mu (update X J x) P)
    (fun x => gOf (update X J x)) dither (fun x => nonceOf (update X J x) P) h
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at key
  have cb : (#box : ℝ) = 1048576 ^ (5 * 256) := by
    rw [Fintype.card_piFinset, prod_const, card_span _ (by norm_num [q]), card_univ, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  have cx : (#(univ : Finset NoncePiece) : ℝ) = (8 * q) ^ (5 * 256) := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, sum_boole, sum_boole, cb, cx]
  have key' := (Nat.cast_le (α := ℝ)).2 key
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at key'
  generalize (#{y ∈ box | Q y} : ℝ) = F at key' ⊢
  generalize (#{x : NoncePiece | Good H A s mu (update X J x) P} : ℝ) = S at key' ⊢
  have hq : (0 : ℝ) < q := by norm_num [q]
  rw [Gyre.Online.kappa, show 1280 = 5 * 256 from rfl]
  generalize 5 * 256 = n at key' ⊢
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) key'
  have e : ((2 : ℝ) ^ 23 / q) ^ n * (8 * q) ^ n = 8 ^ n * 8 ^ n * 1048576 ^ n := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp; norm_num
  calc ((2 : ℝ) ^ 23 / q) ^ n * (F / 1048576 ^ n) * (8 * q) ^ n
      = (((2 : ℝ) ^ 23 / q) ^ n * (8 * q) ^ n) * F / 1048576 ^ n := by ring
    _ = 8 ^ n * (8 ^ n * F) := by rw [e]; field_simp

/-- **The count.** A uniform hidden nonce piece passes at least `κ` times as often as a nonce of the stock range fits. -/
theorem count_good (hs : Gyre.Online.Short s) (J : Piece) (X : Piece → NoncePiece) :
    Gyre.Online.kappa * (𝔼 y ∈ box, if (windows H A s mu P).Fits y (A.app y) then (1 : ℝ) else 0) ≤
      𝔼 x : NoncePiece, if Good H A s mu (update X J x) P then (1 : ℝ) else 0 :=
  count_of_draws J X (fun y => (windows H A s mu P).Fits y (A.app y)) fun g u _ hy => draw_of_fits hs J X g u hy
end Nunatak.Protocol.RateProof
