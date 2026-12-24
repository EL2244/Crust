import Moulin.Proof.Window.GateIg
import Moulin.Proof.Window.GateRip

open scoped ENNReal BigOperators Classical
open Finset

namespace Moulin.Proof.Window

variable {τ : Ty} {P : Par τ} {k : Cst}

lemma nat_pos (k : Cst) : 0 < k.nat := by unfold Cst.nat; linarith [k.α_pos]
lemma lam_pos (k : Cst) : 0 < k.lam := by unfold Cst.lam; exact div_pos one_pos (nat_pos k)

lemma fh0_nn (k : Cst) : 0 ≤ fh0 k / hU := by unfold fh0 hU; positivity

lemma δ_nn (G : GateNum P k) : 0 ≤ G.δ := by
  have h1 : 1 ≤ (∏ i, (1 + G.δb i)) * (1 + G.δt) :=
    one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun i _ => by linarith [G.δb_nn i])
      (by linarith [G.δt_nn])
  linarith [G.δ_hi]

lemma eF_nn (G : GateNum P k) : 0 ≤ G.eF := by
  refine le_trans ?_ G.rip
  unfold ripB
  have : 0 ≤ Real.exp k.lam - 1 := by linarith [Real.add_one_le_exp k.lam, lam_pos k]
  unfold hU; positivity

lemma Psi_le (G : GateNum P k) (z : ℤ) : Psi k z ≤ (1 + G.eF) * (fh0 k / hU) := by
  have h := (abs_le.1 (ripple k z)).2
  have := mul_le_mul_of_nonneg_right G.rip (fh0_nn k)
  linarith

lemma Psi_ge (G : GateNum P k) (z : ℤ) : (1 - G.eF) * (fh0 k / hU) ≤ Psi k z := by
  have h := (abs_le.1 (ripple k z)).1
  have := mul_le_mul_of_nonneg_right G.rip (fh0_nn k)
  linarith

lemma Qz_nn (z : ℤ) : 0 ≤ Qz k z := by
  unfold Qz; apply div_nonneg _ (by unfold hU; positivity)
  exact sum_nonneg fun w _ => by split_ifs <;> positivity

lemma exp_vY (v Y : ℤ) : Real.exp (-(k.lam * ((v - Y : ℤ) : ℝ))) =
    Real.exp (-(v : ℝ) / k.nat) * Real.exp ((Y : ℝ) / k.nat) := by
  rw [← Real.exp_add]; congr 1; unfold Cst.lam; push_cast; field_simp; ring

lemma gl_eq (l : ZMod τ.Pm) (Y : ℤ) :
    k.Cp * ∑ v ∈ P.A l, Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) =
      P.gl k l * Real.exp ((Y : ℝ) / k.nat) := by
  unfold Par.gl
  rw [mul_assoc, sum_mul]
  refine congrArg (fun x => k.Cp * x) (sum_congr rfl fun v _ => ?_)
  rw [exp_vY]; push_cast; ring_nf

variable (P)

lemma Cp_eq_Cid (G : GateNum P k) : Cdig k * (fh0 k / hU) = k.Cp := by
  rw [G.Cp_eq]; unfold Cid; ring

lemma Cdig_nn : 0 ≤ Cdig k := by
  unfold Cdig
  exact mul_nonneg (prod_nonneg fun i _ => sub_nonneg.2 (pI_lt k i).le) (tI_pos k 0).le

variable {P}

theorem gate_up (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) (hY1 : (P.ThM : ℤ) - τ.Pm < Y)
    (hY2 : Y + 3 * 2 ^ 42 + 3 * 2 ^ 31 ≤ τ.Pm + P.Th) :
    P.gate l Y ≤ (1 + G.δ) * (1 + G.eF) * (P.gl k l * Real.exp ((Y : ℝ) / k.nat)) := by
  refine (gate_Ig G l Y).2.trans ?_
  rw [Ig_eq (k := k) G.Dc_pos G.ThM_le l Y hY1 hY2, ← gl_eq, ← Cp_eq_Cid P G, mul_sum, mul_sum, mul_sum,
    mul_sum]
  refine sum_le_sum fun v _ => ?_
  have e0 := Real.exp_pos (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))
  have hq := Psi_le G (((v.val : ℕ) : ℤ) - Y)
  have hq' := Qz_le_Psi k (((v.val : ℕ) : ℤ) - Y)
  have hc := Cdig_nn (k := k)
  have hd := δ_nn G
  have : Cdig k * (Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) *
      Qz k (((v.val : ℕ) : ℤ) - Y)) ≤
      (1 + G.eF) * (Cdig k * (fh0 k / hU) * Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))) := by
    have := mul_le_mul_of_nonneg_left (hq'.trans hq) (mul_nonneg hc e0.le)
    nlinarith
  nlinarith

theorem gate_lo_win (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) (hY1 : (P.ThM : ℤ) - τ.Pm < Y)
    (hY2 : Y + 3 * 2 ^ 42 + 3 * 2 ^ 31 ≤ τ.Pm + P.Th)
    (hw : ∀ v ∈ P.A l, 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y ∧ ((v.val : ℕ) : ℤ) - Y < 3 * 2 ^ 42) :
    (1 - G.δ) * (1 - G.eF) * (P.gl k l * Real.exp ((Y : ℝ) / k.nat)) ≤ P.gate l Y := by
  refine le_trans ?_ (gate_Ig G l Y).1
  rw [Ig_eq (k := k) G.Dc_pos G.ThM_le l Y hY1 hY2, ← gl_eq, ← Cp_eq_Cid P G, mul_sum, mul_sum, mul_sum,
    mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨h1, h2⟩ := hw v hv
  rw [Qz_eq_Psi k _ h1 h2]
  have e0 := Real.exp_pos (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))
  have hq := Psi_ge G (((v.val : ℕ) : ℤ) - Y)
  have hc := Cdig_nn (k := k)
  have hd : 0 ≤ 1 - G.δ := by linarith [G.δ_lt]
  have : (1 - G.eF) * (Cdig k * (fh0 k / hU) * Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))) ≤
      Cdig k * (Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) *
        Psi k (((v.val : ℕ) : ℤ) - Y)) := by
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg hc e0.le)
    nlinarith
  nlinarith

theorem gate_lo_ab (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) (hY1 : (P.ThM : ℤ) - τ.Pm < Y)
    (hY2 : Y + 3 * 2 ^ 42 + 3 * 2 ^ 31 ≤ τ.Pm + P.Th)
    (hw : ∀ v ∈ P.A l, ((v.val : ℕ) : ℤ) - Y < 3 * 2 ^ 42) :
    (1 - G.δ) * (1 - G.eF) * (k.Cp * ∑ v ∈ (P.A l).filter (fun v => 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y),
      Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))) ≤ P.gate l Y := by
  refine le_trans ?_ (gate_Ig G l Y).1
  rw [Ig_eq (k := k) G.Dc_pos G.ThM_le l Y hY1 hY2, ← Cp_eq_Cid P G]
  have hd : 0 ≤ 1 - G.δ := by linarith [G.δ_lt]
  have he : 0 ≤ 1 - G.eF := by linarith [G.eF_lt]
  have hc := Cdig_nn (k := k)
  have step : (1 - G.eF) * (Cdig k * (fh0 k / hU) * ∑ v ∈ (P.A l).filter
        (fun v => 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y), Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))) ≤
      Cdig k * ∑ v ∈ P.A l, Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) *
        Qz k (((v.val : ℕ) : ℤ) - Y) := by
    rw [mul_sum, mul_sum, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun v : ZMod τ.Pm => 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y) (P.A l)) fun v _ _ =>
      mul_nonneg hc (mul_nonneg (Real.exp_pos _).le (Qz_nn _)))
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hvA, h1⟩ := mem_filter.1 hv
    rw [Qz_eq_Psi k _ h1 (hw v hvA)]
    have e0 := Real.exp_pos (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))
    have := mul_le_mul_of_nonneg_left (Psi_ge G (((v.val : ℕ) : ℤ) - Y)) (mul_nonneg hc e0.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left step hd
  nlinarith

lemma geom_exp (lam : ℝ) (hl : 0 < lam) (a b : ℕ) (hab : a ≤ b) :
    ∑ m ∈ Ico a b, Real.exp (-(lam * m)) =
      (Real.exp (-(lam * a)) - Real.exp (-(lam * b))) / (1 - Real.exp (-lam)) := by
  have hx : Real.exp (-lam) ≠ 1 := by
    intro h
    have := Real.exp_lt_exp.2 (show -lam < 0 by linarith)
    rw [Real.exp_zero] at this; linarith
  have e : ∀ m : ℕ, Real.exp (-(lam * m)) = Real.exp (-lam) ^ m := fun m => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp only [e]
  rw [geom_sum_Ico hx hab]
  have : Real.exp (-lam) - 1 ≠ 0 := sub_ne_zero.2 hx
  have : 1 - Real.exp (-lam) ≠ 0 := fun h => hx (by linarith)
  field_simp
  ring

theorem missing (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) (hY : (P.Th : ℤ) - 4 * 2 ^ 31 < Y) :
    k.Cp * ∑ v ∈ (P.A l).filter (fun v => ¬ 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y),
      Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) ≤
      gcT P k * (Real.exp ((Y : ℝ) / k.nat) - Real.exp k.Smax) := by
  set F := (P.A l).filter (fun v => ¬ 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y) with hF
  have hl := lam_pos k
  have hn := nat_pos k
  have hTh0 : (0 : ℤ) ≤ Y + 4 * 2 ^ 31 := by omega
  set N := (Y + 4 * 2 ^ 31).toNat with hN
  have hNz : (N : ℤ) = Y + 4 * 2 ^ 31 := Int.toNat_of_nonneg hTh0
  have hThN : P.Th ≤ N := by omega
  have hx : ∀ v ∈ F, Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) =
      Real.exp ((Y : ℝ) / k.nat) * Real.exp (-(k.lam * ((v.val : ℕ) : ℝ))) := by
    intro v _
    rw [← Real.exp_add]; congr 1; unfold Cst.lam; push_cast; field_simp; ring
  have himg : F.image (fun v => v.val) ⊆ Ico P.Th N := by
    intro m hm
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hm
    obtain ⟨hvA, h1⟩ := mem_filter.1 hv
    have := A_val P G.Dc_pos hvA
    rw [mem_Ico]; constructor
    · exact this.1
    · omega
  have hsum : ∑ v ∈ F, Real.exp (-(k.lam * ((v.val : ℕ) : ℝ))) ≤
      ∑ m ∈ Ico P.Th N, Real.exp (-(k.lam * (m : ℝ))) := by
    rw [← sum_image (f := fun m : ℕ => Real.exp (-(k.lam * (m : ℝ)))) (fun a _ b _ h => ZMod.val_injective _ h)]
    exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => (Real.exp_pos _).le
  rw [geom_exp k.lam hl P.Th N hThN] at hsum
  rw [sum_congr rfl hx, ← mul_sum]
  have hden : 0 < 1 - Real.exp (-k.lam) := by
    have := Real.exp_lt_exp.2 (show -k.lam < 0 by linarith)
    rw [Real.exp_zero] at this; linarith
  have hCp : 0 ≤ k.Cp := by
    rw [G.Cp_eq]; unfold Cid; rw [mul_div_assoc]
    exact mul_nonneg Cdig_nn (fh0_nn k)
  have key : Real.exp (-(k.lam * P.Th)) * Real.exp k.Smax ≤
      Real.exp ((Y : ℝ) / k.nat) * Real.exp (-(k.lam * N)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hN' : (N : ℝ) = (Y : ℝ) + 4 * 2 ^ 31 := by exact_mod_cast hNz
    rw [hN']
    have hs : k.Smax ≤ ((P.Th : ℝ) - 4 * 2 ^ 31) / k.nat := by
      rw [le_div_iff₀ hn]; have := G.Th_lo; unfold hU at this; linarith
    have e1 : (Y : ℝ) / k.nat + -(k.lam * ((Y : ℝ) + 4 * 2 ^ 31)) = -(4 * 2 ^ 31 / k.nat) := by
      unfold Cst.lam; field_simp; ring
    have e2 : ((P.Th : ℝ) - 4 * 2 ^ 31) / k.nat = P.Th / k.nat - 4 * 2 ^ 31 / k.nat := by ring
    have e3 : k.lam * (P.Th : ℝ) = P.Th / k.nat := by unfold Cst.lam; ring
    linarith
  have eY := Real.exp_pos ((Y : ℝ) / k.nat)
  calc k.Cp * (Real.exp ((Y : ℝ) / k.nat) * ∑ v ∈ F, Real.exp (-(k.lam * ((v.val : ℕ) : ℝ))))
      ≤ k.Cp * (Real.exp ((Y : ℝ) / k.nat) *
          ((Real.exp (-(k.lam * P.Th)) - Real.exp (-(k.lam * N))) / (1 - Real.exp (-k.lam)))) := by
        gcongr
    _ = (k.Cp / (1 - Real.exp (-k.lam))) * (Real.exp ((Y : ℝ) / k.nat) * Real.exp (-(k.lam * P.Th)) -
          Real.exp ((Y : ℝ) / k.nat) * Real.exp (-(k.lam * N))) := by ring
    _ ≤ (k.Cp / (1 - Real.exp (-k.lam))) * (Real.exp ((Y : ℝ) / k.nat) * Real.exp (-(k.lam * P.Th)) -
          Real.exp (-(k.lam * P.Th)) * Real.exp k.Smax) := by
        gcongr
    _ = gcT P k * (Real.exp ((Y : ℝ) / k.nat) - Real.exp k.Smax) := by unfold gcT; ring

theorem gl_le_gsup (G : GateNum P k) (l : ZMod τ.Pm) : P.gl k l ≤ gsup P k := by
  have hl := lam_pos k
  have hCp : 0 ≤ k.Cp := by
    rw [G.Cp_eq]; unfold Cid; rw [mul_div_assoc]
    exact mul_nonneg Cdig_nn (fh0_nn k)
  have himg : (P.A l).image (fun v => v.val) ⊆ Ico P.Th P.ThM := by
    intro m hm
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hm
    have := A_val P G.Dc_pos hv
    rw [mem_Ico]; exact this
  have hsum : ∑ v ∈ P.A l, Real.exp (-(k.lam * ((v.val : ℕ) : ℝ))) ≤
      ∑ m ∈ Ico P.Th P.ThM, Real.exp (-(k.lam * (m : ℝ))) := by
    rw [← sum_image (f := fun m : ℕ => Real.exp (-(k.lam * (m : ℝ)))) (fun a _ b _ h => ZMod.val_injective _ h)]
    exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => (Real.exp_pos _).le
  rw [geom_exp k.lam hl P.Th P.ThM (by have := G.cells; omega)] at hsum
  unfold Par.gl gsup
  have e : ∀ v : ZMod τ.Pm, Real.exp (-((v.val : ℕ) : ℝ) / k.nat) = Real.exp (-(k.lam * ((v.val : ℕ) : ℝ))) := by
    intro v; congr 1; unfold Cst.lam; ring
  simp only [e]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsum hCp

lemma Cp_nn (G : GateNum P k) : 0 ≤ k.Cp := by
  rw [G.Cp_eq]; unfold Cid; rw [mul_div_assoc]
  exact mul_nonneg Cdig_nn (fh0_nn k)

lemma den_pos (k : Cst) : 0 < 1 - Real.exp (-k.lam) := by
  have := Real.exp_lt_exp.2 (show -k.lam < 0 by linarith [lam_pos k])
  rw [Real.exp_zero] at this; linarith

theorem gsup_le_gcT (G : GateNum P k) : gsup P k ≤ gcT P k := by
  unfold gsup gcT
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.exp_pos _).le) (Cp_nn G)) (den_pos k).le

lemma fh0_pos (k : Cst) : 0 < fh0 k / hU := by
  unfold fh0 hU
  have : 0 < ∑ u : Fin (2 ^ 31), Real.exp (k.lam * u.val) :=
    sum_pos (fun u _ => Real.exp_pos _) univ_nonempty
  positivity

lemma Cp_pos (G : GateNum P k) : 0 < k.Cp := by
  rw [G.Cp_eq]; unfold Cid; rw [mul_div_assoc]
  refine mul_pos ?_ (fh0_pos k)
  unfold Cdig
  exact mul_pos (prod_pos fun i _ => sub_pos.2 (pI_lt k i)) (tI_pos k 0)

theorem gl_pos (G : GateNum P k) (l : ZMod τ.Pm) : 0 < P.gl k l := by
  obtain ⟨lam, hlt, hc⟩ := G.ne l
  have hm := adm_of_cell P G.Dc_pos l lam hlt hc
  unfold Par.gl
  exact mul_pos (Cp_pos G) (sum_pos' (fun v _ => (Real.exp_pos _).le) ⟨_, hm, Real.exp_pos _⟩)

end Moulin.Proof.Window
