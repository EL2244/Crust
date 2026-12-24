import Moulin.Model.Window.Claims
/-! # The numeric facts of the acceptance test -/

open scoped ENNReal BigOperators Classical

namespace Moulin.Proof.Window

variable {τ : Ty} (P : Par τ) (k : Cst)

/-- The step `h = 2^31` of the rejection coin. -/
noncomputable def hU : ℝ := 2 ^ 31
noncomputable def WU : ℝ := 3 * 2 ^ 42

/-- The rate of the exponential coin, in integer units. -/
noncomputable def Cst.lam : ℝ := 1 / k.nat

/-- The ideal probability that binary digit `i` of the coin is one. -/
noncomputable def pI (i : Fin 11) : ℝ := 1 / (1 + Real.exp (k.lam * 2 ^ (31 + i.val)))
/-- The ratio between two values of the top digit. -/
noncomputable def xI : ℝ := Real.exp (-(k.lam * 2 ^ 42))
/-- The ideal distribution of the top digit, proportional to `1, x, x²`. -/
noncomputable def tI (t : Fin 3) : ℝ := xI k ^ t.val / (1 + xI k + xI k ^ 2)

noncomputable def pR (i : Fin 11) : ℝ := (P.cdig i : ℝ) / 2 ^ 46
noncomputable def tR (t : Fin 3) : ℝ :=
  ![1 - (P.ctop.1 : ℝ) / 2 ^ 46, ((P.ctop.1 : ℝ) - P.ctop.2) / 2 ^ 46, (P.ctop.2 : ℝ) / 2 ^ 46] t

/-- The ideal probability that all digits are zero, so that the value `e` has probability `C exp(-λ h e)`. -/
noncomputable def Cdig : ℝ := (∏ i, (1 - pI k i)) * tI k 0

/-- The exponential moment of the sum of four uniform 31-bit values. -/
noncomputable def fh0 : ℝ := ((∑ u : Fin (2 ^ 31), Real.exp (k.lam * u.val)) / hU) ^ 4

/-- The constant of the ideal density of the coin. -/
noncomputable def Cid : ℝ := Cdig k * fh0 k / hU

noncomputable def Psi (j : ℤ) : ℝ :=
  (∑ ns : Fin 4 → Fin (2 ^ 31),
    if (∑ a, (ns a : ℤ)) ≡ j [ZMOD 2 ^ 31] then Real.exp (k.lam * ∑ a, ((ns a).val : ℝ)) else 0) / hU ^ 4

noncomputable def ripB : ℝ := 2 * (4 / 3) * ((Real.exp k.lam - 1) * hU / 4) ^ 4

def Ripple (eF : ℝ) : Prop := ∀ j : ℤ, |Psi k j - fh0 k / hU| ≤ eF * (fh0 k / hU)

noncomputable def epsP (τ : Ty) : ℝ := 1 / ((τ.Pm : ℝ) - 1)
noncomputable def gcT : ℝ := k.Cp * Real.exp (-(k.lam * P.Th)) / (1 - Real.exp (-k.lam))
noncomputable def gsup : ℝ :=
  k.Cp * (Real.exp (-(k.lam * P.Th)) - Real.exp (-(k.lam * P.ThM))) / (1 - Real.exp (-k.lam))

structure GateNum where
  δb : Fin 11 → ℝ
  δt : ℝ
  δ : ℝ
  eF : ℝ
  η0 : ℝ
  Dc_pos : 0 < P.Dc
  cells : P.Th + 2 * P.Dc < P.ThM
  ne : ∀ l : ZMod τ.Pm, ∃ lam, P.Dc * lam < τ.Pm ∧ P.cell l lam
  ThM_le : P.ThM ≤ τ.Pm
  P_ge : 3 ≤ τ.Pm
  dig_le : ∀ i, P.cdig i ≤ 2 ^ 46
  top_le : P.ctop.2 ≤ P.ctop.1 ∧ P.ctop.1 ≤ 2 ^ 46
  δb_nn : ∀ i, 0 ≤ δb i
  δt_nn : 0 ≤ δt
  δb_le : ∀ i, δb i ≤ 1
  δt_le : δt ≤ 1
  dig1 : ∀ i, |pR P i - pI k i| ≤ δb i * pI k i
  dig0 : ∀ i, |(1 - pR P i) - (1 - pI k i)| ≤ δb i * (1 - pI k i)
  top : ∀ t, |tR P t - tI k t| ≤ δt * tI k t
  δ_lt : δ < 1
  eF_lt : eF < 1
  δ_hi : (∏ i, (1 + δb i)) * (1 + δt) ≤ 1 + δ
  δ_lo : 1 - δ ≤ (∏ i, (1 - δb i)) * (1 - δt)
  rip : ripB k ≤ eF
  η_nn : 0 ≤ η0
  η_hi : (epsP τ * k.cap + (epsP τ + epsP τ ^ 2) * k.b ^ 2 / 2) / (1 - epsP τ) ≤ η0
  ρ_hi : (1 + δ) * (1 + eF) * Real.exp η0 ≤ 1 + k.ρ0
  ρ_lo : 1 - k.ρ0 ≤ (1 - δ) * (1 - eF) * Real.exp (-η0)
  ρ0_lt : k.ρ0 < 1
  Cp_eq : k.Cp = Cid k
  Smax_nn : 0 ≤ k.Smax
  Smax_b : (1 + epsP τ) * k.b ^ 2 / 2 ≤ k.Smax
  Th_lo : k.Smax * k.nat + 4 * hU ≤ P.Th
  Th_lo2 : (k.Smax + η0) * k.nat + 4 * hU < P.Th + 1
  ThM_hi : (P.ThM : ℝ) + (k.cap + η0) * k.nat < WU + 1
  P_hi : WU + 4 * hU + (k.cap + η0) * k.nat ≤ τ.Pm
  gb : gcT P k ≤ (1 - δ) * (1 - eF) * k.gb
  cb : gsup P k * Real.exp k.Smax ≤ k.cb
  cb_le : k.cb ≤ 1

end Moulin.Proof.Window
