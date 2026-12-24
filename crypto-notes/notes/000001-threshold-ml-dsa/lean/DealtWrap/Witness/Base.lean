import DealtWrap.Witness.Statement
import DealtWrap.Proof.LawCount
import Gyre.Online.Witness.Controls
/-! # Draws with a chosen nonce and no digit, for which each value can be computed -/
noncomputable section
namespace DealtWrap.Witness
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal
open Gyre.Online (pass_eq mem_boxInt mem_masks)

variable {H : Bytes → Out} {A : Mat} {s m : Pair} {c : Fin 256 → ℤ} {xi psi : Vec 5 (ZMod M)} {b t V : Vec 6 Fq} {y n : Vec 5 ℤ}
  {w1 : Vec 6 (ZMod 16)} {mu : Bytes} {j : Fin (6 * 256)}
theorem cast_eq {a b : ℤ} (h : a % 8380417 = b % 8380417) : (a : Fq) = b := (ZMod.intCast_eq_intCast_iff' a b q).2 h
/-- The range in which `n + y₀` lies in `[0, M)`. -/
def Fits (n : Vec 5 ℤ) : Prop := ∀ i, -524000 ≤ n i ∧ n i ≤ 523996
/-- The wide value of the integer vector `n`. -/
def wide (n : Vec 5 ℤ) : Vec 5 (ZMod M) := fun i => ((n i + 524000 : ℤ) : ZMod M)
theorem wide_val (h : Fits n) (i) : ((wide n i).val : ℤ) = n i + 524000 :=
  val_M (by have := h i; omega) (by have := h i; omega)
theorem nonce_wide (h : Fits n) : nonceOf (wide n) 0 = n := funext fun i => by
  have := wide_val h i; simp only [nonceOf, Pi.zero_apply]; omega
/-- A small value does not wrap, and passes test (a). -/
theorem psi_small {i} {e : ℤ} (h : Fits n) (hn : |n i| ≤ 2000) (he : |e| ≤ 196) :
    ((wide n i + (e : ZMod M)).val : ℤ) = n i + e + 524000 := by
  have := add_val (wide n i) e; have := wide_val h i; have := abs_le.1 hn; have := abs_le.1 he
  omega
theorem w1_val {X : ℤ} (hx : (Drawn.of A b xi 0).x j = X) (h0 : 0 ≤ X) (h1 : X < 8380417) :
    (((Drawn.of A b xi 0).w1 j).val : ℤ) = (-X) % 16 := by
  have := digit_val (u := 0) (w := (Drawn.of A b xi 0).w1 j) (x := (Drawn.of A b xi 0).x j) rfl
  rw [val_of_int hx h0 h1, ZMod.val_zero] at this
  omega
theorem V_eq (hA : A.app (modq m.1) = 0) (j) : (Drawn.of A (maskSample A m) xi 0).V j = (16 * m.2 j : ℤ) := by
  change (((0 : ZMod 16)).val : Fq) - 16 * (A.app (modq m.1) j + ((-m.2 j : ℤ) : Fq)) = _
  rw [hA, ZMod.val_zero, Pi.zero_apply]; push_cast; ring
theorem x_const {W a : ℤ} {m' : Vec 6 ℤ} (h : Fits n) (hW : A.app (modq n) j = W) (ha : m' j = a) :
    (Drawn.of A (maskSample A (0, m')) (wide n) 0).x j = (16 * (W + a + 261880) : ℤ) := by
  rw [x_eq (m := (0, m')), nonce_wide h, hW, show ((0 : Vec 5 ℤ), m').2 j = a from ha]; simp
theorem vAt_eq {W S P l w : ℤ} (hψ : ∀ i, ((psi i).val : ℤ) = n i + scale c s.1 i + 524000) (hS : scale c s.2 j = S)
    (hW : A.app (modq n) j = W) (hV : V j = P) (p0 : 0 ≤ P) (p1 : P < 8380417)
    (hl : l % 8380417 = (16 * (W - S + 261880) + 16 * (P / 16)) % 8380417) (l0 : 0 ≤ l) (l1 : l < 8380417)
    (hw : ((w1 j).val : ℤ) = w) : vAt A (image A s) c w1 psi V j = (l + w) / 16 - 261880 := by
  have e0 := val_of_int hV p0 p1
  have e1 : (((V j).val / 16 : ℕ) : Fq) = ((P / 16 : ℤ) : Fq) := by
    rw [← Int.cast_natCast]; congr 1; omega
  have e2 : ((lowAt A (image A s) c psi V j).val : ℤ) = l := by
    refine val_of_int ?_ l0 l1
    rw [cast_eq hl, lowAt, raised_of hψ, hW, hS, e1]; push_cast; ring
  unfold vAt; omega

/-- What each signature of a stock pass meets. -/
theorem of_pass {σ : Sig} (h : law (Stock.attempt (fixedHash H) 55 A s mu) (some σ) ≠ 0) : size (centred σ.z) < 524288 - 196 ∧
    size (lowBits (A.app σ.z - scale (sampleInBall (H σ.ct)) (image A s))) < 261888 - 196 ∧ weight σ.h ≤ 55 := by
  have h' : some σ ∈ (pass H A s mu).support := (PMF.mem_support_iff _ _).2 h
  rw [pass_eq, PMF.mem_support_bind_iff] at h'
  obtain ⟨y, -, e⟩ := h'
  have e := ((PMF.mem_support_pure_iff _ _).1 e).symm
  unfold passOut at e
  dsimp only at e
  split_ifs at e with hc
  obtain rfl := Option.some.inj e
  obtain ⟨c1, c2, -, c4⟩ := hc
  dsimp only
  rw [show sampleInBall (H (ctOf H mu (highBits (A.app (modq y))))) = cOf H mu (highBits (A.app (modq y))) from rfl, rest_eq]
  exact ⟨c1, c2, c4⟩
theorem z_eq {v : View} {ct} (hψ : ∀ i, ((v.2.1 i).val : ℤ) = n i + scale c s.1 i + 524000) :
    (signature A t ct c v 0).z = modq n + scale c (modq s.1) := funext fun i => by
  change ((v.2.1 i).val : Fq) - 524000 - ((0 : Vec 5 ℤ) i : ℤ) = _
  rw [← Int.cast_natCast, hψ, Pi.add_apply, scale_modq_apply, modq]; simp
theorem h_eq {v : View} {ct} (hψ : ∀ i, ((v.2.1 i).val : ℤ) = n i + scale c s.1 i + 524000) (j) :
    (signature A (image A s) ct c v 0).h j = true ↔ hi (A.app (modq n) j - (scale c s.2 j : ℤ) +
      (scale c (low (image A s)) j : ℤ)) ≠ v.1 j := by
  have e := z_eq (A := A) (t := image A s) (ct := ct) hψ
  unfold signature at e ⊢
  dsimp only at e ⊢
  rw [e, rounded_key, rest_eq, ← scale_modq_apply, ← scale_modq_apply, decide_eq_true_iff]
  simp only [highBits_form, hi, Pi.add_apply, Pi.sub_apply]
theorem passesWith_iff {κ k A t c} {v : View} : PassesWith κ k A t c v ↔
    (∀ i, κ.below ≤ (v.2.1 i).val ∧ (v.2.1 i).val < M - κ.above) ∧
    (∀ j, κ.least ≤ vAt A t c v.1 v.2.1 (stored k A t c v) j ∧ vAt A t c v.1 v.2.1 (stored k A t c v) j ≤ κ.most) ∧
    #{j | 261888 < vAt A t c v.1 v.2.1 (stored k A t c v) j + κ.up + scale c (low t) j ∨
      vAt A t c v.1 v.2.1 (stored k A t c v) j - κ.down + scale c (low t) j ≤ -261888} ≤ κ.hints := Iff.rfl

/-- The draw with the nonce 0 passes. -/
theorem zero_passes (k : Kind) (hb : Bounds c s (image A s)) :
    Passes k A (image A s) c ((Drawn.of A (maskSample A (0, 0)) (wide 0) 0).view k s c) := by
  have h0 : Fits 0 := fun i => by simp
  have hA (j) : A.app (modq 0) j = (0 : ℤ) := by rw [modq_zero, app_zero]; simp
  set d := Drawn.of A (maskSample A (0, 0)) (wide 0) 0 with hd
  have hψ (i) : (((d.view k s c).2.1 i).val : ℤ) = (0 : Vec 5 ℤ) i + scale c s.1 i + 524000 := psi_small h0 (by simp) (hb.one i)
  have hst : stored k A (image A s) c (d.view k s c) = d.V := stored_view fun i => by rw [hψ, wide_val h0]; ring
  have hv (j) : vAt A (image A s) c (d.view k s c).1 (d.view k s c).2.1 d.V j = -scale c s.2 j := by
    have := abs_le.1 (hb.two j)
    rw [vAt_eq (l := 16 * (261880 - scale c s.2 j)) (P := 0) (w := 0) hψ rfl (hA j)
      ((V_eq (m := (0, 0)) (by rw [modq_zero, app_zero]) j).trans (by simp)) le_rfl (by norm_num) (by congr 1; ring) (by omega)
      (by omega) (w1_val (x_const h0 (hA j) rfl) (by norm_num) (by norm_num))]
    omega
  refine passes_iff.2 ⟨fun i => ?_, fun j => ?_, ?_⟩
  · have := hψ i; have := abs_le.1 (hb.one i); simp only [Pi.zero_apply] at *; unfold M; omega
  · have := abs_le.1 (hb.two j); rw [hst, hv]; omega
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => ?_)).trans_le (Nat.zero_le _)
    have := abs_le.1 (hb.two j); have := abs_le.1 (hb.low j); rw [hst, hv]; omega
attribute [local irreducible] Passes
theorem zero_accepted (H : Bytes → Out) (A : Mat) (hs : Short s) (k : Kind) (mu : Bytes) :
    ∃ x σ, tryOut H A s k mu (0, 0) (wide 0) 0 = (x, some σ) := ⟨_, _, if_pos (zero_passes k (bounds _ hs _))⟩
end DealtWrap.Witness
