import DealtWrap.Proof.Plan
import Gyre.Online.Proof.LawForward
/-! # One coefficient of an attempt, and the results on drawn values -/
noncomputable section
namespace DealtWrap
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal

theorem val_lt_M (y : ZMod M) : (y.val : ℤ) < 1047997 := by exact_mod_cast ZMod.val_lt y
theorem val_lt_q (x : Fq) : (x.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt x
theorem val_M {n : ℤ} (h0 : 0 ≤ n) (h1 : n < 1047997) : (((n : ZMod M)).val : ℤ) = n := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
theorem add_val (x : ZMod M) (e : ℤ) : ((x + (e : ZMod M)).val : ℤ) = (x.val + e) % 1047997 := by
  have h : x + (e : ZMod M) = ((x.val + e : ℤ) : ZMod M) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]; rfl
/-- A value inside the window has not wrapped. -/
theorem inside {x : ZMod M} {e : ℤ} (he : |e| ≤ 196) (l : 196 ≤ (x + (e : ZMod M)).val) (h : (x + (e : ZMod M)).val < M - 196) :
    ((x + (e : ZMod M)).val : ℤ) = x.val + e := by
  have := add_val x e; have := abs_le.1 he; have := val_lt_M x
  unfold M at h
  omega
theorem top_eq (V : Fq) : 16 * ((V.val / 16 : ℕ) : Fq) = V - ((V.val % 16 : ℕ) : Fq) := by
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [← ZMod.natCast_zmod_val V, ← Nat.div_add_mod V.val 16]
  push_cast; rfl
/-- The value `l + r`, for `l` in the window of test (b) and `r < 16`, has not wrapped. -/
theorem carry_val {l : Fq} {w : ZMod 16} {r : ℕ} (hr : r < 16) (h : (((l.val + w.val) / 16 : ℕ) : ℤ) - 261880 ≤ 261683) :
    ((l + r).val : ℤ) = l.val + r :=
  val_of_int (by push_cast; rw [ZMod.natCast_zmod_val]) (by omega) (by omega)
theorem digit_val {u w : ZMod 16} {x : Fq} (hw : w = u - (x.val : ZMod 16)) : ((u.val : ℤ) - x.val) % 16 = w.val := by
  rw [← cast16, hw]; simp
/-- If `l = p - r` lies in the window, for `p = x - 16 s`, then `p + w` is `16 (V + v₀) + u` over the integers, with `V` the tested value or
the next one, and `W` is `2γ₂ w + V`. -/
theorem low_val {x l W : Fq} {u w : ZMod 16} {r : ℕ} {s a : ℤ} (hr : r < 16) (hx : x = l + r + 16 * (s : Fq)) (hs : |s| ≤ 196)
    (hw : w = u - (x.val : ZMod 16)) (hW : l + r = 16 * (W + 261880) + (u.val : Fq))
    (ha : a = ((l.val + w.val) / 16 : ℕ) - 261880) (h1 : -261683 ≤ a) (h2 : a ≤ 261681) : ∃ V : ℤ, a ≤ V ∧ V ≤ a + 1 ∧
    l + r = 16 * ((V : Fq) + 261880) + (u.val : Fq) - (w.val : Fq) ∧ W = 523776 * (w.val : Fq) + V := by
  have hu : u.val < 16 := ZMod.val_lt u
  have hw16 : w.val < 16 := ZMod.val_lt w
  have := abs_le.1 hs
  have hp : ((l + r).val : ℤ) = l.val + r := carry_val (w := w) hr (by omega)
  have hl : (x.val : ℤ) = l.val + r + 16 * s :=
    val_of_int (by rw [hx]; push_cast; rw [ZMod.natCast_zmod_val]) (by omega) (by omega)
  have hm := digit_val hw
  refine ⟨((l.val + r + w.val) / 16 : ℕ) - 261880, by omega, by omega, ?_⟩
  generalize hV : (((l.val + r + w.val) / 16 : ℕ) : ℤ) - 261880 = V
  have e : ((l + r).val : ℤ) = 16 * (V + 261880) + u.val - w.val := by omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  exact ⟨e', by linear_combination 523776 * hW - 523776 * e' + (W - V) * q_zero⟩
/-- From the stock side: if the rebuilt value less `r` lies in the window, the digit gives the stock high part. -/
theorem high_back {x l v : Fq} {u : ZMod 16} {r : ℕ} {a s : ℤ} (hr : r < 16) (ha : -9 ≤ a ∧ a ≤ 8) (hs : |s| ≤ 196)
    (hlo : |lo v| < 261888 - 196) (hp : l + r = 16 * ((lo v : Fq) + a + 261880) + (u.val : Fq) - ((hi v).val : Fq))
    (hx : x = l + r + 16 * (s : Fq)) (h1 : -261683 ≤ (((l.val + (hi v).val) / 16 : ℕ) : ℤ) - 261880)
    (h2 : (((l.val + (hi v).val) / 16 : ℕ) : ℤ) - 261880 ≤ 261681) : u - (x.val : ZMod 16) = hi v := by
  generalize hi v = w at *
  generalize lo v = L at *
  have hu : u.val < 16 := ZMod.val_lt u
  have hw : w.val < 16 := ZMod.val_lt w
  have := abs_le.1 hs; have := abs_lt.1 hlo
  have e1 : ((l + r).val : ℤ) = l.val + r := carry_val (w := w) hr (by omega)
  have e2 : ((l + r).val : ℤ) = 16 * (L + a + 261880) + u.val - w.val :=
    val_of_int (by rw [hp]; push_cast; rfl) (by omega) (by omega)
  have e3 : (x.val : ℤ) = 16 * (L + a + 261880 + s) + u.val - w.val :=
    val_of_int (by rw [hx, hp]; push_cast; ring) (by omega) (by omega)
  rw [← Int.cast_natCast x.val, e3, Int.cast_sub, Int.cast_add, Int.cast_mul, show ((16 : ℤ) : ZMod 16) = 0 from rfl,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-! ## The test, with names for its parts -/
section Parts
variable (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (psi : Vec 5 (ZMod M)) (V : Vec 6 Fq)
/-- The value that test (b) reads before the division by 16. -/
def lowAt (j : Fin (6 * 256)) : Fq := (raised A psi - 16 • scale c t) j + 16 * (((V j).val / 16 : ℕ) : Fq)
/-- The value `v` of tests (b) and (c). -/
def vAt (j : Fin (6 * 256)) : ℤ := (((lowAt A t c psi V j).val + (w1 j).val) / 16 : ℕ) - 261880
theorem lowAt_add (j) : lowAt A t c psi V j + ((V j).val % 16 : ℕ) = (raised A psi - 16 • scale c t) j + V j := by
  rw [lowAt, top_eq]; ring
end Parts
theorem passes_iff {k A t c} {v : View} : Passes k A t c v ↔ (∀ i, 196 ≤ (v.2.1 i).val ∧ (v.2.1 i).val < M - 196) ∧
    (∀ j, -261683 ≤ vAt A t c v.1 v.2.1 (stored k A t c v) j ∧ vAt A t c v.1 v.2.1 (stored k A t c v) j ≤ 261681) ∧
    #{j | 261888 < vAt A t c v.1 v.2.1 (stored k A t c v) j + 10 + scale c (low t) j ∨
      vAt A t c v.1 v.2.1 (stored k A t c v) j - 8 + scale c (low t) j ≤ -261888} ≤ 55 := Iff.rfl

variable {A : Mat} {s m : Pair} {c : Fin 256 → ℤ} {b : Vec 6 Fq} {xi psi : Vec 5 (ZMod M)} {u : Vec 6 (ZMod 16)} {k : Kind}
theorem raised_int {n : Vec 5 ℤ} (h : ∀ i, ((psi i).val : ℤ) = n i + 524000) (j) :
    raised A psi j = 16 * (A.app (modq n) j + 261880) := by
  have e : (fun i => ((psi i).val : Fq) - 524000) = modq n := funext fun i => by
    rw [← Int.cast_natCast, h, modq]; push_cast; ring
  rw [raised, e]
/-- If `ψ - y₀` is `n + c s₁` over the integers, the public part of the low value is `16 (A n - c s₂ + v₀)`. -/
theorem raised_of {n : Vec 5 ℤ} (h : ∀ i, ((psi i).val : ℤ) = n i + scale c s.1 i + 524000) (j) :
    (raised A psi - 16 • scale c (image A s)) j = 16 * (A.app (modq n) j - (scale c s.2 j : ℤ) + 261880) := by
  have e := congrFun (rest_eq (A := A) (s := s) (y := modq n) (c := c)) j
  rw [Pi.sub_apply, raised_int (n := n + scale c s.1) h, modq_add, modq_scale, Pi.smul_apply, nsmul_eq_mul]
  rw [Pi.sub_apply, Pi.sub_apply, scale_modq_apply c s.2] at e
  push_cast; linear_combination 16 * e
theorem raised_xi (j) : raised A xi j = 16 * (A.app (modq fun i => ((xi i).val : ℤ) - 524000) j + 261880) :=
  raised_int (fun _ => by ring) j
/-- Where no place of `ψ` has wrapped, the test reads the stored value in both kinds, and its public part is `x - V - 16 c s₂`. -/
theorem unwrapped {v : View} (h : ∀ i, ((v.2.1 i).val : ℤ) = (xi i).val + scale c s.1 i) (j) :
    (raised A v.2.1 - 16 • scale c (image A s)) j + (Drawn.of A b xi u).V j = (Drawn.of A b xi u).x j - 16 * (scale c s.2 j : ℤ) := by
  rw [raised_of (n := fun i => ((xi i).val : ℤ) - 524000) fun i => by rw [h]; ring]
  simp only [Drawn.of, Pi.add_apply, raised_xi]; ring
theorem low_part (d : Drawn) (j) : (d.view .L s c).2.2 j = d.x j - 16 * (scale c s.2 j : ℤ) := by
  simp only [Drawn.view, Pi.sub_apply, Pi.smul_apply, scale_modq_apply]
  rw [nsmul_eq_mul]; rfl
theorem stored_view (h : ∀ i, ((((Drawn.of A b xi u).view k s c).2.1 i).val : ℤ) = (xi i).val + scale c s.1 i) :
    stored k A (image A s) c ((Drawn.of A b xi u).view k s c) = (Drawn.of A b xi u).V := by
  cases k
  · rfl
  · funext j
    have := unwrapped (A := A) (b := b) (u := u) h j
    rw [← low_part] at this
    simp only [stored, Pi.sub_apply] at this ⊢
    linear_combination -this

theorem sameStored : SameStored := by
  intro A s o b xi u hs d c h
  refine stored_view fun i => inside ?_ (h i).1 (h i).2
  exact (abs_scale_challenge o s.1 4 (by exact_mod_cast size_le_iff_abs.1 hs) i).trans (by norm_num)

/-! ## The results on drawn values -/
/-- The nonce `y = ξ - y₀ - m`. -/
def nonceOf (xi : Vec 5 (ZMod M)) (m : Vec 5 ℤ) : Vec 5 ℤ := fun i => ((xi i).val : ℤ) - 524000 - m i
theorem x_eq (j) : (Drawn.of A (maskSample A m) xi u).x j =
    16 * (A.app (modq (nonceOf xi m.1)) j + (m.2 j : ℤ) + 261880) + ((u j).val : Fq) := by
  have e : modq (nonceOf xi m.1) = modq (fun i => ((xi i).val : ℤ) - 524000) - modq m.1 := by
    funext i; simp only [modq, nonceOf, Pi.sub_apply]; push_cast; rfl
  simp only [Drawn.of, Pi.add_apply, raised_xi]
  rw [e, app_sub, maskSample, image]
  simp only [modq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  push_cast; ring
/-- The result of Sign on drawn values. -/
def tryOut (H : Bytes → Out) (A : Mat) (s : Pair) (k : Kind) (mu : Bytes) (m : Pair) (xi : Vec 5 (ZMod M))
    (u : Vec 6 (ZMod 16)) : Shown × Option Sig :=
  let d := Drawn.of A (maskSample A m) xi u
  let v := d.view k s (cOf H mu d.w1)
  if Passes k A (image A s) (cOf H mu d.w1) v then
    ((v, some m.1), some (signature A (image A s) (ctOf H mu d.w1) (cOf H mu d.w1) v m.1)) else ((v, none), none)
/-- The view that Fit rebuilds, from `z` and `r = A z - c t`. -/
def rebuilt (A : Mat) (k : Kind) (z : Vec 5 Fq) (r : Vec 6 Fq) (m : Pair) (u : Vec 6 (ZMod 16)) : View :=
  (highBits r, fun i => ((centred z i + m.1 i + 524000 : ℤ) : ZMod M), match k with
    | .V => fun j => ((u j).val : Fq) - 16 * maskSample A m j
    | .L => fun j => 16 * (lowBits r j + m.2 j + 261880) + ((u j).val : Fq) - ((highBits r j).val : Fq))
/-- The result of Fit on drawn values. -/
def fitOut (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (k : Kind) (σ : Sig) (m : Pair) (u : Vec 6 (ZMod 16)) : Option Shown :=
  let c := sampleInBall (H σ.ct)
  let v := rebuilt A k σ.z (A.app σ.z - scale c t) m u
  if (∀ i, 0 ≤ centred σ.z i + m.1 i + 524000 ∧ centred σ.z i + m.1 i + 524000 < M) ∧ Passes k A t c v then some (v, some m.1)
  else none
theorem draw_eq (A : Mat) (b : Vec 6 Fq) : draw A b = (unif (Vec 5 (ZMod M))).bind fun xi =>
    (unif (Vec 6 (ZMod 16))).bind fun u => .pure (.of A b xi u) := rfl
attribute [local irreducible] Passes
theorem law_sign (H : Bytes → Out) (A : Mat) (s : Pair) (k : Kind) (mu : Bytes) :
    law (sign (fixedHash H) A s k mu) = masks.bind fun m => (unif (Vec 5 (ZMod M))).bind fun xi =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (tryOut H A s k mu m xi u) := by
  simp only [sign, view, draw_eq, law_bind, law_sample, challengeOf_fixed, law_pure, PMF.bind_bind, PMF.pure_bind, tryOut]
theorem law_fit (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (k : Kind) (σ : Sig) :
    law (fit (fixedHash H) A t k σ) = masks.bind fun m => (unif (Vec 6 (ZMod 16))).bind fun u => .pure (fitOut H A t k σ m u) := by
  simp only [fit, fixedHash, law_bind, law_sample, law_pure, PMF.pure_bind]
  rfl
end DealtWrap
