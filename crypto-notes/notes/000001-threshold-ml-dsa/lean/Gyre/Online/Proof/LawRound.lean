import Gyre.Online.Proof.Plan
import Common.Tools.Rounding
import Common.Tools.Challenge
import Common.Regularity.Proof.CellsRound
/-! # One coefficient of an attempt

The lift in cells of `2^8`, and what the public test gives on one coefficient, read from either side. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## The lift -/
theorem offset_range (d : Fq) : -256 < offset d ∧ offset d ≤ 0 := by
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
/-- An accepted `ψ` is `ξ + 8 e` over the integers. -/
theorem psi_val {xi psi : Fq} {e : ℤ} (h : psi = xi + 8 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 8 * 196 ≤ psi.val) (u : psi.val < q - 8 * 196) : (psi.val : ℤ) = xi.val + 8 * e := by
  have hx : (xi.val : ℤ) = psi.val - 8 * e := by
    refine val_of_int ?_ (by omega) (by unfold q at u; omega)
    push_cast; rw [ZMod.natCast_zmod_val, h]; ring
  omega
/-- If `ψ' = x - 16 s` lies in its window, the lift of `x` is `ψ' + 16 s`. So `ψ' + w` is `16 (V + 261880) + u` over the
integers, and `W` is `523776 w + V`. -/
theorem psi'_val {d x psi' W : Fq} {u w : ZMod 16} {s V : ℤ} (hx : x = psi' + 16 * (s : Fq)) (s0 : -196 ≤ s)
    (s1 : s ≤ 196) (hw : w = u - (lift d x : ℤ)) (hW : psi' = 16 * (W + 261880) + (u.val : Fq))
    (hV : V = ((psi'.val + w.val) / 16 : ℕ) - 261880) (l : -261683 ≤ V) (h : V ≤ 261682) :
    psi' = 16 * ((V : Fq) + 261880) + (u.val : Fq) - (w.val : Fq) ∧ W = 523776 * (w.val : Fq) + V := by
  have ho := offset_range d
  have hu : u.val < 16 := ZMod.val_lt u
  have hw16 : w.val < 16 := ZMod.val_lt w
  have hl : lift d x = psi'.val + 16 * s :=
    lift_eq (by rw [hx]; push_cast; rw [ZMod.natCast_zmod_val]) (by omega) (by unfold q; omega)
  have hm : ((u.val : ℤ) - (psi'.val + 16 * s)) % 16 = w.val := by
    rw [← cast16, hw, hl]; simp
  have e : (psi'.val : ℤ) = 16 * (V + 261880) + u.val - w.val := by omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  exact ⟨e', by linear_combination 523776 * hW - 523776 * e' + (W - V) * q_zero⟩

/-! ## From the stock side -/
/-- Sixteen times a value is sixteen times its low part less its high part, since `16 · 523776 = q - 1`. -/
theorem sixteen (v : Fq) : 16 * v = 16 * (lo v : Fq) - ((hi v).val : Fq) := by
  linear_combination 16 * hi_lo v + ((hi v).val : Fq) * q_zero
/-- If the rebuilt value `p` lies in the window, the rounding reads the stock high part from the lift of `p + 16 s`. -/
theorem w1_back {d x p v : Fq} {u : ZMod 16} {a s : ℤ} (a0 : -9 ≤ a) (a1 : a ≤ 8) (s0 : -196 ≤ s) (s1 : s ≤ 196)
    (hp : p = 16 * ((lo v : Fq) + a + 261880) + (u.val : Fq) - ((hi v).val : Fq)) (hx : x = p + 16 * s)
    (l : -261683 ≤ (((p.val + (hi v).val) / 16 : ℕ) : ℤ) - 261880)
    (h : (((p.val + (hi v).val) / 16 : ℕ) : ℤ) - 261880 ≤ 261682) :
    u - ((lift d x : ℤ) : ZMod 16) = hi v := by
  obtain ⟨l0, l1⟩ := lo_range v
  have ho := offset_range d
  generalize hi v = w at *
  generalize lo v = L at *
  have hu : u.val < 16 := ZMod.val_lt u
  have hw : w.val < 16 := ZMod.val_lt w
  have hP : p = ((16 * (L + a + 261880) + u.val - w.val : ℤ) : Fq) := by rw [hp]; push_cast; rfl
  have hval : (p.val : ℤ) = (16 * (L + a + 261880) + u.val - w.val) % 8380417 := by
    rw [hP]; exact ZMod.val_intCast _
  have hk : (16 * (L + a + 261880) + u.val - w.val) / 8380417 = -1 ∨
      (16 * (L + a + 261880) + u.val - w.val) / 8380417 = 0 ∨ (16 * (L + a + 261880) + u.val - w.val) / 8380417 = 1 := by
    omega
  have hin : 3137 ≤ 16 * (L + a + 261880) + u.val - w.val ∧ 16 * (L + a + 261880) + u.val - w.val ≤ 8377007 := by
    rcases hk with h | h | h <;> omega
  rw [lift_eq (m := 16 * (L + a + 261880 + s) + u.val - w.val) (by rw [hx, hP]; push_cast; ring) (by omega)
    (by unfold q; omega), Int.cast_sub, Int.cast_add, Int.cast_mul, show ((16 : ℤ) : ZMod 16) = 0 from rfl,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring
/-- If the rebuilt value `p = 8 (n + 523776) + l` lies in the window, then `ξ = p - 8 s` gives back `n - s` and `l`, and `p`
gives back `n`. -/
theorem xi_back {p xi : Fq} {l n s : ℤ} (l0 : 0 ≤ l) (l1 : l ≤ 7) (s0 : -196 ≤ s) (s1 : s ≤ 196)
    (hp : p = ((8 * (n + 523776) + l : ℤ) : Fq)) (p0 : 0 ≤ 8 * (n + 523776) + l)
    (p1 : 8 * (n + 523776) + l < (q : ℤ)) (lo' : 8 * 196 ≤ p.val) (hi' : p.val < q - 8 * 196) (hx : xi = p - 8 * s) :
    ((xi.val / 8 : ℕ) : ℤ) - 523776 = n - s ∧ ((xi.val % 8 : ℕ) : ℤ) = l ∧ ((p.val / 8 : ℕ) : Fq) - 523776 = n := by
  simp only [q, Nat.cast_ofNat] at p1 hi'
  have hv : (p.val : ℤ) = 8 * (n + 523776) + l := val_of_int hp p0 p1
  have hxi : (xi.val : ℤ) = 8 * (n + 523776) + l - 8 * s :=
    val_of_int (by rw [hx, hp]; push_cast; rfl) (by omega) (by omega)
  have e2 := congrArg (Int.cast : ℤ → Fq) (show ((p.val / 8 : ℕ) : ℤ) = n + 523776 by omega)
  rw [Int.cast_natCast] at e2
  exact ⟨by omega, by omega, by rw [e2]; push_cast; ring⟩

/-! ## The results on drawn values -/
/-- The nonce `y - m` of the draw `ξ`, and its three low bits. -/
def nonceOf (xi : Vec 5 Fq) (m : Vec 5 ℤ) : Vec 5 ℤ := fun i => (((xi i).val / 8 : ℕ) : ℤ) - 523776 - m i
def lowOf (xi : Vec 5 Fq) : Vec 5 ℤ := fun i => (((xi i).val % 8 : ℕ) : ℤ)
/-- The view on drawn values, for the challenge `c`. -/
def viewOf (A : Mat) (s : Pair) (b d : Vec 6 Fq) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ) : View :=
  (rounded d (scaled A xi b u) u, xi + 8 • scale c (modq s.1), scaled A xi b u - 16 • scale c (modq s.2))
/-- The result of `attempt` on drawn values. -/
def tryOut (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (m : Pair) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) : Shown × Option Sig :=
  let w1 := rounded d (scaled A xi (maskSample A m) u) u
  let v := viewOf A s (maskSample A m) d xi u (cOf H mu w1)
  if Passes (image A s) (cOf H mu w1) v then
    ((v, some m.1), some (signature A (image A s) (ctOf H mu w1) (cOf H mu w1) v m.1)) else ((v, none), none)
/-- The result of a stock pass on the nonce `y`. -/
def passOut (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) : Option Sig :=
  let c := cOf H mu (highBits (A.app y))
  let z := y + scale c (modq s.1)
  let r := A.app y - scale c (modq s.2)
  let ct0 := scale c (modq (low (image A s)))
  let h := makeHint (-ct0) (r + ct0)
  if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧ weight h ≤ 55
    then some ⟨ctOf H mu (highBits (A.app y)), z, h⟩ else none
/-- The result of `fit` on drawn values. -/
def fitOut (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (σ : Sig) (m : Pair) (l : Vec 5 ℤ) (u : Vec 6 (ZMod 16)) :
    Option Shown :=
  let c := sampleInBall (H σ.ct)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + m.1 i + 523776) + l i
  let v : View := (highBits r, modq psi,
    fun k => 16 * (lowBits r k + m.2 k + 261880) + ((u k).val : Fq) - ((highBits r k).val : Fq))
  if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ Passes t c v then some (v, some m.1) else none
/-- The ranges of the masks. -/
def InRange (m : Pair) : Prop := (∀ i, -288 ≤ m.1 i ∧ m.1 i ≤ 287) ∧ ∀ k, -9 ≤ m.2 k ∧ m.2 k ≤ 8

theorem law_view (H : Bytes → Out) (A : Mat) (s : Pair) (b d : Vec 6 Fq) (mu : Bytes) :
    law (view (fixedHash H) A s b d mu) = (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun u =>
      let w1 := rounded d (scaled A xi b u) u
      .pure (viewOf A s b d xi u (cOf H mu w1), ctOf H mu w1, cOf H mu w1) := by
  simp only [view, law_bind, law_sample, challengeOf_fixed, law_pure, PMF.pure_bind]
  rfl
theorem law_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    law (attempt (fixedHash H) A s d mu) = masks.bind fun m => (unif (Vec 5 Fq)).bind fun xi =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (tryOut H A s d mu m xi u) := by
  simp only [attempt, law_bind, law_sample, law_view, law_pure, PMF.bind_bind, PMF.pure_bind]
  rfl
theorem pass_eq (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) :
    pass H A s mu = (boxInt 5 (-524287) 1048575).bind fun y => .pure (passOut H A s mu (modq y)) := by
  simp only [pass, Stock.attempt, law_bind, law_sample, challengeOf_fixed, law_pure, PMF.pure_bind]
  rfl
theorem law_fit (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (σ : Sig) :
    law (fit (fixedHash H) A t σ) = masks.bind fun m => (boxInt 5 0 7).bind fun l =>
      (unif (Vec 6 (ZMod 16))).bind fun u => .pure (fitOut H A t σ m l u) := by
  simp only [fit, fixedHash, law_bind, law_sample, law_pure, PMF.pure_bind]
  rfl
theorem inRange_of_mem {m : Pair} (h : m ∈ masks.support) : InRange m := by
  simp only [masks, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨fun i => by have := boxInt_range ha i; dsimp only; omega, fun k => by have := boxInt_range hb k; dsimp only; omega⟩
end Gyre.Online
