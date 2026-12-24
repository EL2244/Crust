import Gyre.Band.Proof.Plan
import Gyre.Online.Proof.LawView
/-! # The public verdict is the verdict on the unmasked values

On the band the mask is removed. Outside it, the classes at the least and the greatest mask agree, and so do all between. -/
noncomputable section
namespace Gyre.Band
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add parts)
open Gyre.Online (offset View Short pass cOf ctOf kappa viewOf lowOf passOut Bounds bounds Facts scaled rounded offset_range lift_eq
  scale_modq_apply law_bind law_sample law_pure law_map law_draw challengeOf_fixed)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The low part that an unmasked value names. -/
def lowPart (w : ZMod 16) (x : ℤ) : ℤ := (x + w.val) / 16 - 261880
/-- The rule for a hint. -/
def Hints (w : ZMod 16) (a : ℤ) : Prop := 261888 < a ∨ a < if w = 0 then -261888 else -261887
theorem verdict_some {d w e x b} : verdict d w e x = some b ↔
    (offset d + 16 * 196 ≤ x ∧ x < offset d + q - 16 * 196 ∧ |lowPart w x| < 261888 - 196) ∧
      (b = true ↔ Hints w (lowPart w x + e)) := by
  unfold verdict lowPart Hints
  dsimp only
  split_ifs with h h' h' <;> simp only [Option.some.injEq, h, and_self, true_and, false_and] <;>
    cases b <;> simp
/-- Between two values of one class, no more than a mask apart, each value has that class. -/
theorem verdict_between {d w e b} {x y z : ℤ} (hx : verdict d w e x = some b) (hz : verdict d w e z = some b) (h1 : x ≤ y)
    (h2 : y ≤ z) (h3 : z - x ≤ 16 * 8191) : verdict d w e y = some b := by
  rw [verdict_some] at *
  obtain ⟨⟨a1, -, a3⟩, a4⟩ := hx
  obtain ⟨⟨-, c2, c3⟩, c4⟩ := hz
  rw [abs_lt] at *
  unfold lowPart Hints at *
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  cases b <;> simp only [Bool.false_eq_true, false_iff, true_iff, not_or] at * <;> split_ifs at * <;> omega

/-- All tests pass on the unmasked view. -/
def Clear (d : Vec 6 Fq) (e : Vec 6 ℤ) (v : View) : Prop :=
  (∀ i, Inside (v.2.1 i).val) ∧ (∀ k, verdict (d k) (v.1 k) (e k) (v.2.2 k).val ≠ none) ∧
    #{k | verdict (d k) (v.1 k) (e k) (v.2.2 k).val = some true} ≤ 55

theorem val_sub_mask {x y : Fq} {n : ℕ} (h : y = x + (n : Fq)) (hn : (n : ℤ) ≤ y.val) : (x.val : ℤ) = y.val - n := by
  have : y.val < 8380417 := ZMod.val_lt y
  refine val_of_int ?_ (by omega) (by omega)
  push_cast; rw [ZMod.natCast_zmod_val, h]; ring

variable {d : Vec 6 Fq} {e : Vec 6 ℤ} {v : View} {m : Masks}
theorem inside_of_not_mem {i} (h : i ∉ bandZ (cover v m)) : Inside (v.2.1 i).val := by
  have h : Inside (((cover v m).2.1 i).val - 8 * 32767) ∧ Inside ((cover v m).2.1 i).val :=
    by_contra fun c => h (mem_filter.2 ⟨mem_univ _, c⟩)
  unfold Inside at h
  have hm := (m.1 i).2
  have := val_sub_mask (x := v.2.1 i) (y := (cover v m).2.1 i) (n := 8 * (m.1 i).val) (by simp [cover]) (by push_cast; omega)
  unfold Inside; push_cast at this; omega
theorem verdict_of_not_mem {k} (h : k ∉ bandR d e (cover v m)) :
    verdict (d k) (v.1 k) (e k) ((cover v m).2.2 k).val = verdict (d k) (v.1 k) (e k) (v.2.2 k).val := by
  simp only [bandR, mem_filter, mem_univ, true_and, not_not] at h
  obtain ⟨b, h1, h2⟩ := h
  have hm := (m.2 k).2
  have ho := offset_range (d k)
  have l := (verdict_some.1 h1).1.1
  have := val_sub_mask (x := v.2.2 k) (y := (cover v m).2.2 k) (n := 16 * (m.2 k).val) (by simp [cover]) (by push_cast; omega)
  push_cast at this
  exact h2.trans (verdict_between h1 h2 (by omega) (by omega) (by omega)).symm

/-- An accepted attempt passes all tests on its unmasked values. -/
theorem clear_of_accepts (h : ∃ o ∈ opened d e (cover v m) m, Accepts d e (cover v m) o) : Clear d e v := by
  obtain ⟨o, ho, h1, h2⟩ := h
  unfold opened at ho
  split_ifs at ho
  swap; · cases ho
  obtain rfl := Option.some.inj ho
  have low (k) : verdict (d k) ((cover v m).1 k) (e k) ((cover v m).2.2 k - 16 *
      (((if k ∈ bandR d e (cover v m) then some (m.2 k) else none).getD 0).val : Fq)).val =
      verdict (d k) (v.1 k) (e k) (v.2.2 k).val := by
    split_ifs with hk
    · simp [cover]
    · rw [Option.getD_none, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]; exact verdict_of_not_mem hk
  simp only [low] at h2
  refine ⟨fun i => ?_, h2⟩
  have := h1 i
  dsimp only at this
  split_ifs at this with hi'
  · simpa [cover] using this
  · exact inside_of_not_mem hi'

theorem shown_cases (t : Vec 6 Fq) (c : Fin 256 → ℤ) (d : Vec 6 Fq) (v : View) (m : Masks) :
    (shown t c d (cover v m) m).2.2 = none ∨
      (shown t c d (cover v m) m).2.2 = some m.1 ∧ Clear d (scale c (low t)) v := by
  unfold shown
  dsimp only
  split_ifs with h
  exacts [.inr ⟨rfl, clear_of_accepts h⟩, .inl rfl]
/-- The signature reads the unmasked view. -/
theorem signature_eq {t : Vec 6 Fq} {c : Fin 256 → ℤ} (A : Mat) (ct : Bytes) (h : (shown t c d (cover v m) m).2.2 = some m.1) :
    signature A t ct c (shown t c d (cover v m) m) = some (Online.signature A t ct c v 0) := by
  unfold signature
  rw [h, Option.map_some]
  simp [Online.signature, shown, cover]

/-- The high part stays where no hint is set. -/
theorem hi_cell {r : Fq} {w : ZMod 16} {a : ℤ} (h : r = 523776 * (w.val : Fq) + a) (no : ¬ Hints w a) : hi r = w := by
  unfold Hints at no
  by_cases c : -261888 < a
  · exact hi_of h c (by omega)
  split_ifs at no with h0
  swap; · omega
  subst h0
  have hv : (r.val : ℤ) = 8118529 := by
    refine val_of_int ?_ (by norm_num) (by norm_num)
    rw [h, show a = -261888 by omega, ZMod.val_zero]; push_cast; linear_combination -q_zero
  obtain ⟨j, j0, j1, hj, hp, l0, l1⟩ := parts r
  rw [hj, show j = 0 by omega]; rfl

/-! ## The results on drawn values -/
def tryOut (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (m : Masks) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) : Shown × Option Sig :=
  let w1 := rounded d (scaled A xi 0 u) u
  let x := shown (image A s) (cOf H mu w1) d (cover (viewOf A s 0 d xi u (cOf H mu w1)) m) m
  (x, signature A (image A s) (ctOf H mu w1) (cOf H mu w1) x)
def fitOut (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (σ : Sig) (m : Masks) (l : Vec 5 ℤ) (u : Vec 6 (ZMod 16)) :
    Option Shown :=
  let c := sampleInBall (H σ.ct)
  let r := A.app σ.z - scale c t
  let phi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + 523776) + l i
  let v : View := (highBits r, modq phi,
    fun k => 16 * (lowBits r k + 261880) + ((u k).val : Fq) - ((highBits r k).val : Fq))
  let x := shown t c d (cover v m) m
  if (∀ i, 0 ≤ phi i ∧ phi i < q) ∧ x.2.2 ≠ none then some x else none
theorem law_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    law (attempt (fixedHash H) A s d mu) = (unif Masks).bind fun m => (unif (Vec 5 Fq)).bind fun xi =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (tryOut H A s d mu m xi u) := by
  simp only [attempt, law_bind, law_sample, Online.law_view, law_pure, PMF.bind_bind, PMF.pure_bind]
  rfl
theorem law_fit (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (σ : Sig) :
    law (fit (fixedHash H) A t d σ) = (unif Masks).bind fun m => (boxInt 5 0 7).bind fun l =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (fitOut H A t d σ m l u) := by
  simp only [fit, fixedHash, law_bind, law_sample, law_pure, PMF.pure_bind]
  rfl
end Gyre.Band
