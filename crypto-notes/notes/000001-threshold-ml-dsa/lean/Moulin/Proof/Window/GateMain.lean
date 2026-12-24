import Moulin.Proof.Window.GateB
import Moulin.Proof.Window.GateScl
open Moulin.Proof.Renyi

open scoped ENNReal BigOperators Classical
open Finset

namespace Moulin.Proof.Window

variable {τ : Ty} {P : Par τ} {k : Cst}

lemma rangeY (G : GateNum P k) (Y : ℤ) (hY : |(Y : ℝ) / k.nat| ≤ k.cap + G.η0) :
    (P.ThM : ℤ) - τ.Pm < Y ∧ Y + 3 * 2 ^ 42 + 3 * 2 ^ 31 ≤ τ.Pm + P.Th := by
  have hn := nat_pos k
  have h1 := (abs_le.1 hY).1
  have h2 := (abs_le.1 hY).2
  rw [le_div_iff₀ hn] at h1
  rw [div_le_iff₀ hn] at h2
  have hP := G.P_hi
  have hM := G.ThM_hi
  unfold WU hU at hP
  unfold WU at hM
  constructor
  · have : ((P.ThM : ℤ) - τ.Pm : ℝ) < (Y : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((Y : ℝ) + 3 * 2 ^ 42 + 3 * 2 ^ 31) ≤ (τ.Pm : ℝ) + P.Th := by
      have : (0 : ℝ) ≤ P.Th := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this

lemma hw_up (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) (hlo : -(k.cap + G.η0) ≤ (Y : ℝ) / k.nat) :
    ∀ v ∈ P.A l, ((v.val : ℕ) : ℤ) - Y < 3 * 2 ^ 42 := by
  intro v hv
  have hn := nat_pos k
  have hA := A_val P G.Dc_pos hv
  rw [le_div_iff₀ hn] at hlo
  have hM := G.ThM_hi
  unfold WU at hM
  have : ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ) < 3 * 2 ^ 42 := by
    push_cast
    have : ((v.val : ℕ) : ℝ) + 1 ≤ P.ThM := by exact_mod_cast hA.2
    nlinarith
  exact_mod_cast this

lemma hw_win (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) (hlo : -(k.cap + G.η0) ≤ (Y : ℝ) / k.nat)
    (hup : (Y : ℝ) / k.nat ≤ k.Smax + G.η0) :
    ∀ v ∈ P.A l, 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y ∧ ((v.val : ℕ) : ℤ) - Y < 3 * 2 ^ 42 := by
  intro v hv
  refine ⟨?_, hw_up G l Y hlo v hv⟩
  have hn := nat_pos k
  have hA := A_val P G.Dc_pos hv
  rw [div_le_iff₀ hn] at hup
  have hT := G.Th_lo2
  unfold hU at hT
  have : (Y : ℝ) < ((P.Th : ℤ) - 4 * 2 ^ 31 + 1 : ℤ) := by push_cast; nlinarith
  have hY : Y < (P.Th : ℤ) - 4 * 2 ^ 31 + 1 := by exact_mod_cast this
  omega

lemma r_facts (G : GateNum P k) :
    0 ≤ (1 - G.δ) * (1 - G.eF) ∧ (1 - G.δ) * (1 - G.eF) ≤ 1 ∧ 1 ≤ (1 + G.δ) * (1 + G.eF) := by
  have h1 := δ_nn G; have h2 := eF_nn G; have h3 := G.δ_lt; have h4 := G.eF_lt
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma g_le_gb (G : GateNum P k) (l : ZMod τ.Pm) : P.gl k l ≤ k.gb := by
  have h1 := gl_le_gsup G l
  have h2 := gsup_le_gcT (P := P) G
  have h3 := G.gb
  have ⟨r0, r1, _⟩ := r_facts G
  have hgb : 0 ≤ k.gb := by
    by_contra h; rw [not_le] at h
    have : 0 < P.gl k l := gl_pos G l
    nlinarith
  nlinarith

theorem real_gate (G : GateNum P k) (j : τ.J) (s : τ.Z) {c : τ.Ch} (hc : P.adm c) (X : τ.ι → ℤ)
    (hb : ∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α) (l : ZMod τ.Pm)
    (hcap : |P.Sx k j s c X| ≤ k.cap) :
    (P.Sx k j s c X ≤ k.Smax →
      |P.gate l (P.Y s c (P.sl j X)) - P.gl k l * Real.exp (P.Sx k j s c X)| ≤
        k.ρ0 * (P.gl k l * Real.exp (P.Sx k j s c X))) ∧
    (k.Smax < P.Sx k j s c X →
      P.gate l (P.Y s c (P.sl j X)) ≤ P.gl k l * Real.exp (P.Sx k j s c X) * (1 + k.ρ0)) ∧
    (k.Smax < P.Sx k j s c X →
      P.gl k l * Real.exp (P.Sx k j s c X) - k.gb * (Real.exp (P.Sx k j s c X) - Real.exp k.Smax) -
        k.ρ0 * (P.gl k l * Real.exp k.Smax) ≤ P.gate l (P.Y s c (P.sl j X))) := by
  set Y := P.Y s c (P.sl j X) with hYdef
  set S := P.Sx k j s c X with hSdef
  have hSp : P.Sp k j s c X = (Y : ℝ) / k.nat := rfl
  have hnear : |S - (Y : ℝ) / k.nat| ≤ G.η0 :=
    (hSp ▸ S_near P k G.P_ge j hc s X hb hcap).trans G.η_hi
  have hS' : |(Y : ℝ) / k.nat| ≤ k.cap + G.η0 := by
    have := abs_sub_abs_le_abs_sub ((Y : ℝ) / k.nat) S
    rw [abs_sub_comm] at this; linarith
  obtain ⟨hY1, hY2⟩ := rangeY G Y hS'
  have hlo : -(k.cap + G.η0) ≤ (Y : ℝ) / k.nat := (abs_le.1 hS').1
  set g := P.gl k l
  have hg : 0 < g := gl_pos G l
  have hgb : g ≤ k.gb := g_le_gb G l
  set E := Real.exp S
  set E' := Real.exp ((Y : ℝ) / k.nat)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E' ≤ E * Real.exp G.η0 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hnear).1])
  have hE2 : E * Real.exp (-G.η0) ≤ E' := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hnear).2])
  obtain ⟨r0, r1, R1⟩ := r_facts G
  have up := gate_up G l Y hY1 hY2
  have hρhi := G.ρ_hi
  have hρlo := G.ρ_lo
  have hρ1 := G.ρ0_lt
  have upE : P.gate l Y ≤ g * E * (1 + k.ρ0) := by
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg (by linarith : (0:ℝ) ≤ (1 + G.δ) * (1 + G.eF)) hg.le)
    have e0 : (1 + G.δ) * (1 + G.eF) * (g * (E * Real.exp G.η0)) =
        (1 + G.δ) * (1 + G.eF) * Real.exp G.η0 * (g * E) := by ring
    nlinarith [mul_le_mul_of_nonneg_right hρhi (mul_pos hg hE).le]
  refine ⟨fun hup => ?_, fun _ => upE, fun habove => ?_⟩
  ·
    have hup' : (Y : ℝ) / k.nat ≤ k.Smax + G.η0 := by linarith [(abs_le.1 hnear).1]
    have lo := gate_lo_win G l Y hY1 hY2 (hw_win G l Y hlo hup')
    have loE : g * E * (1 - k.ρ0) ≤ P.gate l Y := by
      have := mul_le_mul_of_nonneg_left hE2 (mul_nonneg r0 hg.le)
      nlinarith [mul_le_mul_of_nonneg_right hρlo (mul_pos hg hE).le]
    rw [abs_le]; constructor <;> nlinarith
  ·
    have hF : 0 < Real.exp k.Smax := Real.exp_pos _
    have hEF : Real.exp k.Smax < E := Real.exp_lt_exp.2 habove
    have hη := G.η_nn
    have hexp1 : Real.exp (-G.η0) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    have h1r : 1 - (1 - G.δ) * (1 - G.eF) ≤ k.ρ0 := by
      have := mul_le_mul_of_nonneg_left hexp1 r0
      linarith
    have hρ0g : k.ρ0 * g ≤ k.gb := by nlinarith
    by_cases hcase : Y ≤ (P.Th : ℤ) - 4 * 2 ^ 31
    · have hw : ∀ v ∈ P.A l, 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y ∧ ((v.val : ℕ) : ℤ) - Y < 3 * 2 ^ 42 := by
        intro v hv
        refine ⟨?_, hw_up G l Y hlo v hv⟩
        have := (A_val P G.Dc_pos hv).1
        omega
      have lo := gate_lo_win G l Y hY1 hY2 hw
      have loE : g * E * (1 - k.ρ0) ≤ P.gate l Y := by
        have := mul_le_mul_of_nonneg_left hE2 (mul_nonneg r0 hg.le)
        nlinarith [mul_le_mul_of_nonneg_right hρlo (mul_pos hg hE).le]
      nlinarith [mul_le_mul_of_nonneg_right hρ0g (sub_nonneg.2 hEF.le)]
    · rw [not_le] at hcase
      have hT := G.Th_lo2
      have hn := nat_pos k
      unfold hU at hT
      have hYr : ((P.Th : ℤ) - 4 * 2 ^ 31 + 1 : ℤ) ≤ (Y : ℝ) := by exact_mod_cast hcase
      push_cast at hYr
      have hSp_gt : k.Smax + G.η0 < (Y : ℝ) / k.nat := by
        rw [lt_div_iff₀ hn]; linarith only [hT, hYr]
      have hSpS : (Y : ℝ) / k.nat ≤ S :=
        S_ge P k G.P_ge j hc s X hb (by rw [hSp]; linarith only [G.Smax_b, hSp_gt, hη])
      have hE'E : E' ≤ E := Real.exp_le_exp.2 hSpS
      have lo := gate_lo_ab G l Y hY1 hY2 (hw_up G l Y hlo)
      have ms := missing G l Y (by omega)
      have split := gl_eq (P := P) (k := k) l Y
      rw [← sum_filter_add_sum_filter_not (P.A l) (fun v : ZMod τ.Pm => 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y),
        mul_add] at split
      set Mf := k.Cp * ∑ v ∈ (P.A l).filter (fun v => 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y),
        Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))
      set Mn := k.Cp * ∑ v ∈ (P.A l).filter (fun v => ¬ 4 * 2 ^ 31 ≤ ((v.val : ℕ) : ℤ) - Y),
        Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ)))
      have hMn : 0 ≤ Mn := mul_nonneg (Cp_nn G) (sum_nonneg fun v _ => (Real.exp_pos _).le)
      have hgc : g ≤ gcT P k := (gl_le_gsup G l).trans (gsup_le_gcT G)
      have hgcb := G.gb
      have hgcT0 : 0 ≤ gcT P k := hg.le.trans hgc
      set r := (1 - G.δ) * (1 - G.eF) with hr
      have e1 : r * (g * E') = r * Mf + r * Mn := by rw [← split]; ring
      have hrMn : r * Mn ≤ Mn := mul_le_of_le_one_left hMn r1
      have step1 : r * (g * E') - Mn ≤ P.gate l Y := by linarith only [lo, e1, hrMn]
      have hrg : r * g ≤ gcT P k := (mul_le_of_le_one_left hg.le r1).trans hgc
      have hmono : (gcT P k - r * g) * E' ≤ (gcT P k - r * g) * E :=
        mul_le_mul_of_nonneg_left hE'E (sub_nonneg.2 hrg)
      have step2 : r * g * E - gcT P k * (E - Real.exp k.Smax) ≤ P.gate l Y := by
        have : r * (g * E') - gcT P k * (E' - Real.exp k.Smax) ≤ P.gate l Y := by
          linarith only [step1, ms]
        linarith only [this, hmono]
      have h1g : (1 - r) * g ≤ k.gb - gcT P k := by
        have := mul_le_mul_of_nonneg_left hgb (by linarith only [r1] : (0 : ℝ) ≤ 1 - r)
        have h2 : gcT P k ≤ r * k.gb := hgcb
        linarith only [this, h2]
      have ha := mul_le_mul_of_nonneg_right h1g (sub_nonneg.2 hEF.le)
      have hb' := mul_le_mul_of_nonneg_right h1r (mul_pos hg hF).le
      linarith only [step2, ha, hb']

lemma ρ0_nn (G : GateNum P k) : 0 ≤ k.ρ0 := by
  have h1 := δ_nn G; have h2 := eF_nn G
  have h3 : 1 ≤ Real.exp G.η0 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 G.η_nn
  have : 1 ≤ (1 + G.δ) * (1 + G.eF) * Real.exp G.η0 := by
    have : 1 ≤ (1 + G.δ) * (1 + G.eF) := by nlinarith
    nlinarith
  linarith [G.ρ_hi]

lemma gate_nn (l : ZMod τ.Pm) (Y : ℤ) : 0 ≤ P.gate l Y := ENNReal.toReal_nonneg

lemma gate_le_one (l : ZMod τ.Pm) (Y : ℤ) : P.gate l Y ≤ 1 := by
  unfold Par.gate
  have h : ∀ (S : Set ℤ), P.y0law.toOuterMeasure S ≤ 1 := fun S => by
    rw [PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans (le_of_eq (PMF.tsum_coe _))
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact h _)

lemma g_exp_le (G : GateNum P k) (l : ZMod τ.Pm) : P.gl k l * Real.exp k.Smax ≤ k.cb :=
  (mul_le_mul_of_nonneg_right (gl_le_gsup G l) (Real.exp_pos _).le).trans G.cb

lemma g_le_one (G : GateNum P k) (l : ZMod τ.Pm) : P.gl k l ≤ 1 := by
  have h1 : 1 ≤ Real.exp k.Smax := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 G.Smax_nn
  have := g_exp_le G l
  have := gl_pos G l
  nlinarith [G.cb_le]

theorem lemG (G : GateNum P k) (hB : KeyB P k) (k0 : τ.κ) :
    ∀ key ∈ P.Kg.support, key.ok →
      Ad.Gate k.ρ (k.b / (1 - 1 / (τ.Pm : ℝ))) k.Smax k.cap k.gb k.cb k.ρ0 (P.acts k k0 key.s) := by
  intro key hkey hok
  have hb : ∀ c, P.adm c → ∑ kk, ((P.vX key.s c kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α := by
    intro c hc
    have := hB key hkey hok c hc
    simpa [Par.vX, hc] using this
  have hρ0 := ρ0_nn G
  have hv0 : ∀ (j : τ.J) (a : ZMod τ.Pm × τ.Ch), ¬ P.adm a.2 → (P.acts k k0 key.s).v j a = 0 := by
    intro j a ha
    funext i
    simp [Par.acts, Par.place, Par.vX, ha]
  have hS0 : ∀ j a x, ¬ P.adm a.2 → (P.acts k k0 key.s).S k.ρ j a x = 0 := by
    intro j a x ha
    simp only [Ad.Acts.S, hv0 j a ha, Sst, dotProduct_zero, Renyi.sq]
    simp
  have hp : ∀ j a x, (P.acts k k0 key.s).p j a x =
      if ¬ P.adm a.2 then P.gl k a.1
      else if ∀ i, ((⌊x i / k.sc⌋ : ℤ) : ℝ) = x i / k.sc then
        P.gate a.1 (P.Y key.s a.2 (P.sl j fun i => ⌊x i / k.sc⌋))
      else min (P.gl k a.1 * Real.exp ((P.acts k k0 key.s).S k.ρ j a x))
        (P.gl k a.1 * Real.exp k.Smax) := fun j a x => rfl
  have hg : ∀ j a, (P.acts k k0 key.s).g j a = P.gl k a.1 := fun j a => rfl
  have hX : ∀ (j : τ.J) (a : ZMod τ.Pm × τ.Ch) (x : τ.ι → ℝ),
      (∀ i, ((⌊x i / k.sc⌋ : ℤ) : ℝ) = x i / k.sc) →
      (P.acts k k0 key.s).S k.ρ j a x = P.Sx k j key.s a.2 (fun i => ⌊x i / k.sc⌋) := by
    intro j a x hx
    have hsc := (Cst.sc_pos k).ne'
    have hxe : x = fun i => k.sc * ((⌊x i / k.sc⌋ : ℤ) : ℝ) := by
      funext i; rw [hx i]; field_simp
    unfold Par.Sx Ad.Acts.S
    conv_lhs => rw [hxe]
    rfl
  have hgp : ∀ l : ZMod τ.Pm, 0 < P.gl k l := gl_pos G
  refine ⟨fun j a => v_le P k G.P_ge j key.s a.2 (fun hc => hB key hkey hok a.2 hc),
    fun j a => gl_pos G a.1, fun j a => g_le_gb G a.1, fun j a => g_exp_le G a.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a x
    rw [hp]
    split_ifs
    · exact gate_nn _ _
    · exact le_min (mul_pos (hgp _) (Real.exp_pos _)).le (mul_pos (hgp _) (Real.exp_pos _)).le
    · exact (hgp _).le
  · intro j a x
    rw [hp]
    split_ifs
    · exact gate_le_one _ _
    · exact (min_le_right _ _).trans ((g_exp_le G _).trans G.cb_le)
    · exact g_le_one G _
  · intro j a x hcap hS
    rw [hp, hg]
    by_cases ha : P.adm a.2
    · rw [if_neg (not_not.2 ha)]
      by_cases hx : ∀ i, ((⌊x i / k.sc⌋ : ℤ) : ℝ) = x i / k.sc
      · rw [if_pos hx]
        rw [hX j a x hx] at hcap hS ⊢
        exact (real_gate G j key.s ha _ (hb _ ha) a.1 hcap).1 hS
      · rw [if_neg hx, min_eq_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hS) (hgp _).le),
          sub_self, abs_zero]
        exact mul_nonneg hρ0 (mul_pos (hgp _) (Real.exp_pos _)).le
    · rw [if_pos ha, hS0 j a x ha]
      simp only [Real.exp_zero, mul_one, sub_self, abs_zero]
      exact mul_nonneg hρ0 (hgp _).le
  · intro j a x hcap hS
    rw [hp, hg]
    by_cases ha : P.adm a.2
    · rw [if_neg (not_not.2 ha)]
      by_cases hx : ∀ i, ((⌊x i / k.sc⌋ : ℤ) : ℝ) = x i / k.sc
      · rw [if_pos hx]
        rw [hX j a x hx] at hcap hS ⊢
        exact (real_gate G j key.s ha _ (hb _ ha) a.1 hcap).2.1 hS
      · rw [if_neg hx]
        have hE := Real.exp_le_exp.2 hS.le
        have := hgp a.1
        refine (min_le_left _ _).trans ?_
        nlinarith [mul_nonneg (mul_pos this (Real.exp_pos ((P.acts k k0 key.s).S k.ρ j a x))).le hρ0]
    · exfalso; rw [hS0 j a x ha] at hS; linarith [G.Smax_nn]
  · intro j a x hcap hS
    rw [hp, hg]
    by_cases ha : P.adm a.2
    · rw [if_neg (not_not.2 ha)]
      by_cases hx : ∀ i, ((⌊x i / k.sc⌋ : ℤ) : ℝ) = x i / k.sc
      · rw [if_pos hx]
        rw [hX j a x hx] at hcap hS ⊢
        exact (real_gate G j key.s ha _ (hb _ ha) a.1 hcap).2.2 hS
      · rw [if_neg hx, min_eq_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hS.le) (hgp _).le)]
        have hgb := g_le_gb G a.1
        have hEF := Real.exp_le_exp.2 hS.le
        have := mul_le_mul_of_nonneg_right hgb (sub_nonneg.2 hEF)
        nlinarith [mul_nonneg hρ0 (mul_pos (hgp a.1) (Real.exp_pos k.Smax)).le]
    · exfalso; rw [hS0 j a x ha] at hS; linarith [G.Smax_nn]

end Moulin.Proof.Window
