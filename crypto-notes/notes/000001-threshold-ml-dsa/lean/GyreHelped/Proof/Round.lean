import GyreHelped.Statement.Attempt
import Gyre.Online.Proof.LawCount
/-! # One coefficient of an attempt of helped Gyre

The window of the rounding, and what the public test gives on one coefficient, read from either side. The offset `o` of the
opened value `D` lies in `[-511, 512]`, so the window `[o, o + q)` may start above zero. Clause (T1) of the test keeps `ψ'`
`16β` inside the window, so that `ψ' + 16 c s₂` is the lift of `x` whatever `o` is. In Gyre, whose offset lies in `(-256, 0]`,
clause (T2) alone gives this. Gyre's lemmas on `ψ` carry over unchanged. -/
noncomputable section
namespace GyreHelped
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown signature kappa cOf ctOf nonceOf lowOf passOut law_bind law_sample law_pure
  challengeOf_fixed)
open scoped BigOperators ENNReal

/-! ## The lift -/
theorem offset_range (d : Fq) : -511 ≤ offset d ∧ offset d ≤ 512 := by
  have hd : d.val < 8380417 := ZMod.val_lt d
  unfold offset q
  omega
theorem lift_cast (d x : Fq) : ((lift d x : ℤ) : Fq) = x := by
  rw [lift, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
theorem lift_range (d x : Fq) : offset d ≤ lift d x ∧ lift d x < offset d + q := by
  have := ZMod.val_lt (x - (offset d : Fq))
  unfold lift; omega
/-- The lift of `x` is the one integer of its class in `[o, o + q)`. -/
theorem lift_eq {d x : Fq} {m : ℤ} (hm : (m : Fq) = x) (h1 : offset d ≤ m) (h2 : m < offset d + q) : lift d x = m := by
  have hc : ((lift d x : ℤ) : Fq) = (m : Fq) := by rw [lift_cast, hm]
  obtain ⟨k, hk⟩ := dvd_of_cast hc
  have := lift_range d x
  unfold q at *
  omega

/-! ## From the attempt -/
/-- If `ψ' = x - 16 s` keeps `16β` inside the window (T1), the lift of `x` is `ψ' + 16 s`. So `ψ' + w₁` is
`16 (V + 261888) + u` over the integers, and `W` is `523776 w₁ + V`. -/
theorem psi'_val {d x psi' W : Fq} {u w : ZMod 16} {s V : ℤ} (hx : x = psi' + 16 * (s : Fq)) (s0 : -196 ≤ s)
    (s1 : s ≤ 196) (hw : w = u - (lift d x : ℤ)) (hW : psi' = 16 * (W + 261888) + (u.val : Fq))
    (hV : V = ((psi'.val + w.val) / 16 : ℕ) - 261888) (t1 : offset d + 16 * 196 ≤ (psi'.val : ℤ))
    (t2 : (psi'.val : ℤ) < offset d + q - 16 * 196) :
    psi' = 16 * ((V : Fq) + 261888) + (u.val : Fq) - (w.val : Fq) ∧ W = 523776 * (w.val : Fq) + V := by
  have hu : u.val < 16 := ZMod.val_lt u
  have hw16 : w.val < 16 := ZMod.val_lt w
  have hl : lift d x = psi'.val + 16 * s :=
    lift_eq (by rw [hx]; push_cast; rw [ZMod.natCast_zmod_val]) (by omega) (by omega)
  have hm : ((u.val : ℤ) - (psi'.val + 16 * s)) % 16 = w.val := by
    rw [← cast16, hw, hl]; simp
  have e : (psi'.val : ℤ) = 16 * (V + 261888) + u.val - w.val := by omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  exact ⟨e', by linear_combination 523776 * hW - 523776 * e' + (W - V) * q_zero⟩

/-! ## From the stock side -/
/-- If the rebuilt value `p` passes (T1) and (T2), the rounding reads the stock high part from the lift of `p + 16 s`. -/
theorem w1_back {d x p v : Fq} {u : ZMod 16} {a s : ℤ} (a0 : -8 ≤ a) (a1 : a ≤ 9) (s0 : -196 ≤ s) (s1 : s ≤ 196)
    (hp : p = 16 * ((lo v : Fq) - a + 261888) + (u.val : Fq) - ((hi v).val : Fq)) (hx : x = p + 16 * s)
    (l : -261683 ≤ (((p.val + (hi v).val) / 16 : ℕ) : ℤ) - 261888)
    (h : (((p.val + (hi v).val) / 16 : ℕ) : ℤ) - 261888 ≤ 261682)
    (t1 : offset d + 16 * 196 ≤ (p.val : ℤ)) (t2 : (p.val : ℤ) < offset d + q - 16 * 196) :
    u - ((lift d x : ℤ) : ZMod 16) = hi v := by
  obtain ⟨l0, l1⟩ := lo_range v
  generalize hi v = w at *
  generalize lo v = L at *
  have hu : u.val < 16 := ZMod.val_lt u
  have hw : w.val < 16 := ZMod.val_lt w
  have hP : p = ((16 * (L - a + 261888) + u.val - w.val : ℤ) : Fq) := by rw [hp]; push_cast; rfl
  have hval : (p.val : ℤ) = (16 * (L - a + 261888) + u.val - w.val) % 8380417 := by
    rw [hP]; exact ZMod.val_intCast _
  have hk : (16 * (L - a + 261888) + u.val - w.val) / 8380417 = -1 ∨
      (16 * (L - a + 261888) + u.val - w.val) / 8380417 = 0 ∨ (16 * (L - a + 261888) + u.val - w.val) / 8380417 = 1 := by
    omega
  have hin : (p.val : ℤ) = 16 * (L - a + 261888) + u.val - w.val := by
    rcases hk with h | h | h <;> omega
  rw [lift_eq (m := 16 * (L - a + 261888 + s) + u.val - w.val) (by rw [hx, hP]; push_cast; ring) (by omega)
    (by omega), Int.cast_sub, Int.cast_add, Int.cast_mul, show ((16 : ℤ) : ZMod 16) = 0 from rfl,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-! ## The results on drawn values -/
/-- The view on drawn values, for the challenge `c`. -/
def viewOf (A : Mat) (s : Pair) (b d : Vec 6 Fq) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ) : View :=
  (rounded d (scaled A xi b u) u, xi + 8 • scale c (modq s.1), scaled A xi b u - 16 • scale c (modq s.2))
/-- The result of `attempt` on drawn values, for the masks `e = (m, -m')`. -/
def tryOut (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (e : Pair) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) : Shown × Option Sig :=
  let w1 := rounded d (scaled A xi (image A e) u) u
  let v := viewOf A s (image A e) d xi u (cOf H mu w1)
  if Passes d (image A s) (cOf H mu w1) v then
    ((v, some e.1), some (signature A (image A s) (ctOf H mu w1) (cOf H mu w1) v e.1)) else ((v, none), none)
/-- The result of `fit` on drawn values. -/
def fitOut (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (σ : Sig) (e : Pair) (l : Vec 5 ℤ) (u : Vec 6 (ZMod 16)) :
    Option Shown :=
  let c := sampleInBall (H σ.ct)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + e.1 i + 523776) + l i
  let v : View := (highBits r, modq psi,
    fun k => 16 * (lowBits r k - e.2 k + 261888) + ((u k).val : Fq) - ((highBits r k).val : Fq))
  if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ Passes d t c v then some (v, some e.1) else none
/-- The ranges of the masks `e = (m, -m')`. -/
def InRange (e : Pair) : Prop := (∀ i, -292 ≤ e.1 i ∧ e.1 i ≤ 283) ∧ ∀ k, -8 ≤ e.2 k ∧ e.2 k ≤ 9

theorem law_view (H : Bytes → Out) (A : Mat) (s : Pair) (b d : Vec 6 Fq) (mu : Bytes) :
    law (view (fixedHash H) A s b d mu) = (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun u =>
      let w1 := rounded d (scaled A xi b u) u
      .pure (viewOf A s b d xi u (cOf H mu w1), ctOf H mu w1, cOf H mu w1) := by
  simp only [view, law_bind, law_sample, challengeOf_fixed, law_pure, PMF.pure_bind]
  rfl
theorem law_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    law (attempt (fixedHash H) A s d mu) = maskKey.bind fun e => (unif (Vec 5 Fq)).bind fun xi =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (tryOut H A s d mu e xi u) := by
  simp only [attempt, law_bind, law_sample, law_view, law_pure, PMF.bind_bind, PMF.pure_bind]
  rfl
theorem law_fit (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (σ : Sig) :
    law (fit (fixedHash H) A t d σ) = maskKey.bind fun e => (boxInt 5 0 7).bind fun l =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (fitOut H A t d σ e l u) := by
  simp only [fit, fixedHash, law_bind, law_sample, law_pure, PMF.pure_bind]
  rfl
theorem inRange_of_mem {e : Pair} (h : e ∈ maskKey.support) : InRange e := by
  simp only [maskKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨fun i => by have := boxInt_range ha i; dsimp only; omega, fun k => by have := boxInt_range hb k; dsimp only; omega⟩
end GyreHelped
