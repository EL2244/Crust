import Moulin.Proof.Renyi.AdSpec

open Finset

namespace MoulinTracked.Proof.Closing

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

lemma exp_ge {κ b bb E : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ κ * b) (h : b ≤ bb) (hE : E ≤ ∑ i ∈ range 12, (κ * b) ^ i / i.factorial) :
    E * (1 + κ * (bb - b)) ≤ Real.exp (κ * bb) := by
  have h1 := hE.trans (Real.sum_le_exp_of_nonneg hb 12)
  have h2 := Real.add_one_le_exp (κ * (bb - b))
  have h3 : 0 ≤ κ * (bb - b) := mul_nonneg hκ (sub_nonneg.2 h)
  rw [show κ * bb = κ * b + κ * (bb - b) by ring, Real.exp_add]
  exact mul_le_mul h1 (by linarith) (by linarith) (Real.exp_pos _).le

lemma gam_lin {x bb L cb Γ : ℝ} (h0 : 0 < x) (h1 : x < 1) (hL : 0 < L) (hx : x * L ≤ cb) (hbb : 0 ≤ bb) (hΓ : 0 ≤ Γ)
    (h : cb * (bb + Γ) ≤ Γ * L) : x * bb / (1 - x) ≤ Γ := by
  rw [div_le_iff₀ (by linarith)]
  have : x * (bb + Γ) * L ≤ Γ * L := by nlinarith [mul_le_mul_of_nonneg_right hx (add_nonneg hbb hΓ)]
  linarith [le_of_mul_le_mul_right this hL]

lemma StepOK.odds {ι J V : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {Y : Layout ι J}
    {ρ Smax cap gb ρ0 gam : ℝ} {A : Acts Y V} {c : StepC} (h : StepOK ρ Smax cap gb ρ0 A c)
    (hg : ∀ j b, A.g j b / (1 - A.g j b) ≤ gam) : StepOK ρ Smax cap gb ρ0 A { c with gam := gam } :=
  ⟨h.vt_le, hg, h.one_le, h.W_l2, h.ψ_nonneg, h.ψ_l2, h.W_mean, h.clip, h.rho, h.cap⟩

end MoulinTracked.Proof.Closing
