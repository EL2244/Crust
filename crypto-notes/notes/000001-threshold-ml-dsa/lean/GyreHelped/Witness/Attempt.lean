import GyreHelped.Proof.Count
import GyreHelped.Proof.Wrapped
import Gyre.Online.Witness.Base
/-! # An attempt can pass

The four premises that `Wrapped` asks of a preprocessing (Masks, Uniform, Fit and Rare) do not ask that an attempt
can pass, and `Wrapped` leaves that fact to each instance. This file gives it for helped Gyre: under every
hash, matrix, short key, opened value `D` and `μ`, one attempt is accepted with a positive chance (`attempt_accepted`).
So `Signs` and `OneLaw` speak of an event that occurs, and a slip in one constant of the public test that emptied it would
show here.

The draw that passes takes `y = 0` (so `ξ = 8 · 523776`), zero masks and a zero dither. Then `x = 16 γ₂`, the high bits
`w₁` are zero for every `D`, and the view at the challenge `c` is `ψ = 8 (523776 + c s₁)` and `ψ' = 16 (γ₂ - c s₂)`. Each
clause of the test holds because every coefficient of `c s₁` and `c s₂` lies in `[-196, 196]` and every coefficient of
`c t₀` in `[-200704, 200704]`, so that no coefficient takes a hint.

**Control.** The preprocessing `never` is this one with a public test that never passes. It meets all four premises and the
bound of `GyreHelped.Unforgeable` word for word (`never_unforgeable`), and no attempt of it is ever accepted
(`never_accepts`). So the premises and the bound alone do not show that a signer signs; the witness above does.

The rate of acceptance (about 0.18, measured in the rows accept of `benchmarks/designs/gyre-helped.md`) is no claim of these files. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Function
open Finset hiding image
open Common hiding law
open Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown signature kappa cOf Short Bounds bounds scale_modq_apply wide nonceOf_wide mem_boxInt)
open scoped BigOperators ENNReal

/-- The draw with `y = 0`, zero masks and a zero dither is accepted, for every hash, matrix, short key, `D` and `μ`. -/
theorem attempt_zero_accepted (H : Bytes → Out) (A : Mat) {s : Pair} (hs : Short s) (d : Vec 6 Fq) (mu : Bytes) :
    ∃ x σ, tryOut H A s d mu (0, 0) (wide 0) 0 = (x, some σ) := by
  have hb (w) : Bounds (cOf H mu w) s (image A s) := bounds _ hs _
  have hy (i) : |(0 : Vec 5 ℤ) i| ≤ 1000 := by simp
  have hx (k) : scaled A (wide 0) (image A (0, 0)) 0 k = ((16 * 261888 : ℤ) : Fq) := by
    rw [scaled_eq (e := (0, 0))]
    change 16 * (A.app (modq (Gyre.Online.nonceOf (wide 0) 0)) k - ((0 : ℤ) : Fq) + 261888) + (((0 : ZMod 16)).val : Fq) = _
    rw [nonceOf_wide hy, modq_zero, Common.app_zero]; simp; norm_num
  have hw : rounded d (scaled A (wide 0) (image A (0, 0)) 0) 0 = 0 := funext fun k => by
    have := offset_range (d k)
    rw [rounded, lift_eq (hx k).symm (by omega) (by unfold q; omega), Int.cast_mul,
      show ((16 : ℤ) : ZMod 16) = 0 from rfl]
    simp
  unfold tryOut
  dsimp only
  rw [hw]
  generalize hc : cOf H mu 0 = c
  have hb : Bounds c s (image A s) := hc ▸ hb 0
  have e2 (k) : (((viewOf A s (image A (0, 0)) d (wide 0) 0 c).2.2 k).val : ℤ) = 16 * (261888 - scale c s.2 k) := by
    have := abs_le.1 (hb.two k)
    refine Common.val_of_int ?_ (by omega) (by omega)
    simp only [viewOf, Pi.sub_apply, Pi.smul_apply, hx, scale_modq_apply]
    rw [nsmul_eq_mul]; push_cast; ring
  have e1 (k) : ((viewOf A s (image A (0, 0)) d (wide 0) 0 c).1 k).val = 0 := by
    rw [show (viewOf A s (image A (0, 0)) d (wide 0) 0 c).1 = _ from hw]; rfl
  have e3 (i) : (((viewOf A s (image A (0, 0)) d (wide 0) 0 c).2.1 i).val : ℤ) = 8 * (523776 + scale c s.1 i) := by
    have := abs_le.1 (hb.one i)
    refine Common.val_of_int ?_ (by omega) (by omega)
    simp only [viewOf, wide, modq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
    rw [nsmul_eq_mul, scale_modq_apply]; push_cast; ring
  have hv (k) : vOf (viewOf A s (image A (0, 0)) d (wide 0) 0 c) k = - scale c s.2 k := by
    have := e2 k; have := e1 k; have := abs_le.1 (hb.two k)
    unfold vOf; omega
  refine ⟨_, _, if_pos ⟨fun k => ?_, fun k => ?_, ?_, fun i => ?_⟩⟩
  · have := e2 k; have := abs_le.1 (hb.two k); have := offset_range (d k)
    unfold q; omega
  · have := hv k; have := abs_le.1 (hb.two k)
    change -261683 ≤ vOf _ k ∧ vOf _ k ≤ 261682
    omega
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    have := abs_le.1 (hb.two k); have := abs_le.1 (hb.low k); have := hv k
    change ¬ (261888 < vOf _ k + 9 + _ ∨ vOf _ k - 8 + _ ≤ -261888)
    omega
  · have := e3 i; have := abs_le.1 (hb.one i)
    unfold q; omega

/-- **An attempt can pass.** Under every hash, matrix, short key, opened value `D` and `μ`, some accepted outcome of an
attempt has a positive chance. -/
theorem attempt_accepted (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) : ∃ x σ, (x, some σ) ∈ (law (attempt (fixedHash H) A s d mu)).support := by
  obtain ⟨x, σ, h⟩ := attempt_zero_accepted H A ⟨h1, h2⟩ d mu
  refine ⟨x, σ, ?_⟩
  simp only [law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨(0, 0), ?_, _, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, h.symm⟩
  simp only [maskKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_boxInt fun i => by simp, 0, mem_boxInt fun k => by simp, rfl⟩

/-! ## Control: a test that never passes -/

/-- helped Gyre, with its own masks and view, and a public test that never passes: every attempt is rejected and shows
its view alone. -/
abbrev never : Wrapped.Prep where
  Kn := Vec 6 Fq
  Pub := Unit
  Arg := Unit
  View := View
  Rel := Vec 5 ℤ
  Early := Vec 6 (ZMod 16)
  Late := Vec 5 Fq × Vec 6 Fq
  pub _ := PMF.pure ()
  zero := 0
  early v := v.1
  late v := v.2
  high v := v.1
  Passes _ _ _ _ _ := False
  masks := maskKey
  view := prep.view
  real H A s d g a mu := (maskKey.bind fun e => prep.view H A s d g a mu (image A e)).map fun v => ((v, none), none)
  fit _ _ _ _ _ _ _ := PMF.pure none

/-- The preprocessing that never signs meets Masks, Uniform, Fit and Rare. -/
theorem never_premises : never.Masks ∧ never.Uniform ∧ never.Fit ∧ never.Rare := by
  refine ⟨fun H A s k g a mu => ⟨?_, ?_⟩, prep_uniform, fun H A s k g a mu x σ _ _ => ?_, fun k g t cf => ?_⟩
  · simp only [PMF.map_comp]; congr 1; funext v; simp
  · intro r hr _
    simp only [PMF.support_map, Set.mem_image] at hr
    obtain ⟨v, -, rfl⟩ := hr; rfl
  · simp [PMF.pure_apply, PMF.map_apply]
  · simp

/-- **Control.** No attempt of the preprocessing that never signs is accepted. -/
theorem never_accepts (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    ¬ ∃ x σ, (x, some σ) ∈ (never.real H A s d () () mu).support := by
  rintro ⟨x, σ, h⟩
  simp only [PMF.support_map, Set.mem_image] at h
  obtain ⟨v, -, h⟩ := h
  cases congrArg Prod.snd h

/-- **Control.** The bound of `GyreHelped.Unforgeable` holds, word for word, for the preprocessing that never signs. -/
theorem never_unforgeable (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : never.Forger H expandA)
    (hN : never.Starts H expandA B N) (hL : 6 ≤ L) :
    let W : World := .plain H expandA
    W.Pr (never.game H expandA B) ≤ W.euf65 true L (never.toStock H expandA L B) +
      ∑ τ ∈ range N, W.mlwe maskKey (never.test H expandA L B τ) +
      N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 :=
  Wrapped.claim never never_premises.1 never_premises.2.1 never_premises.2.2.1 never_premises.2.2.2 H expandA N L B hN hL

end GyreHelped.Witness
