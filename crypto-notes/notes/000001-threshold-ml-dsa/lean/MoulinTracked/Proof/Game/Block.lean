import MoulinTracked.Proof.Signs.BlkDefs
import Moulin.Proof.Renyi.AdAsm2
import Moulin.Proof.Renyi.AdRho
import Moulin.Proof.Renyi.AdX
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace MoulinTracked.Proof.Closing
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Asm MoulinTracked.Proof.Signs
variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type}

open Classical in
set_option maxHeartbeats 1600000 in
theorem blockR (Y : Layout ι J) (S : Src Ξ ι) {ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ}
    {A : Acts Y V} {c : StepC} {P : Type} [Fintype P] {np : NormP P} {n a2 : ℕ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hρ0 : 0 ≤ ρ0) (hn : Fintype.card J ≤ n)
    (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hS : StepOK ρ Smax cap gb ρ0 A c)
    (G : P → (ι → ℝ) → ℝ) (hGt : ∀ π, Tame (G π)) (hF : ∀ y, S.F ρ y = 1 + ∑ π, G π y)
    (hGN : ∀ i π, ∫ y, G π y ^ (2 * np.q i π) ∂(γ ι) ≤ np.N i π ^ (2 * np.q i π))
    (hGc : ∀ π, ∫ y, G π y ^ (2 * np.qc π) ∂(γ ι) ≤ np.Nc π ^ (2 * np.qc π))
    (T : Finset ℕ) (Hg : ℕ → (ι → ℝ) → ℝ) (hHt : ∀ k ∈ T, Tame (Hg k)) (ξ : ℕ → ℝ)
    (hξ0 : ∀ k ∈ T, 0 < ξ k)
    (hH : ∀ k ∈ T, Pot A (fun s => (PP ρ Smax gb A (Hg k) s - QQ Y (Hg k) s) ^ 2) (ξ k ^ 2))
    (hxs : ∑ k ∈ T, ξ k ≤ np.xs)
    (hNA : ∫ y, (S.F ρ y - 1 - ∑ k ∈ T, Hg k y) ^ 2 ∂(γ ι) ≤ np.NA ^ 2)
    (C : Close2G n a2 gb cb ρ0 c np s0 σ eps) :
    ∃ (Cs : St ι J V → Prop) (Ψ : St ι J V → ℝ) (e1 : ℝ),
      (∀ dd, MeasurableSet {y | Cs (dd, y)}) ∧ (∀ s, 0 ≤ Ψ s) ∧
      (∀ s, Cs s → RR S ρ Smax cap gb ρ0 A s ^ (a2 + 2) / Rp S ρ A.sim s ^ (a2 + 2 - 1) ≤ Ψ s) ∧
      SupG A σ Ψ ∧ Ψ (init ι J V) ≤ s0 ∧
      Pot A (fun s => if Cs s then 0 else RR S ρ Smax cap gb ρ0 A s) e1 ∧
      e1 + n * ((1 + C.η) * (c.m1t * (1 + C.μ + ∑ π, C.tt π) + c.m2t * zOf (ncOf np.qt np.Nt) C.ω C.eb C.tt)) ≤
        eps := by
  have hI : SpecIdealA Ξ ι J V := specIdealA
  have hP : SpecPot ι J V := specPot
  have hT : SpecTame Ξ ι J V := specTame Ξ ι J V
  have hPr : SpecPrim ι J V := specPrim ι J V
  have hX : SpecX Ξ ι J V :=
    specX specLik specIdealA specPot (specTame Ξ ι J V) (specPrim ι J V) (specPair ι J V)
  have hR : SpecRhoInc Ξ ι J V := specRhoInc
  classical
  obtain ⟨sβ, sgam, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, sNA, ssW, sμ, sα1, sα2, sα3⟩ := C.signs
  obtain ⟨e1, e2, e3, e4⟩ := C.hη1
  have hg1 : ∀ j b, A.g j b < 1 := fun j b => (hG.g_le j b).trans_lt C.gb_lt
  have hB : Base ρ Smax gb A :=
    ⟨h0, h1, hG.g_pos, hG.g_le, C.gb_lt, fun j b => (hG.c_le j b).trans C.cb_lt.le⟩
  have K : Calc A := calc_of hP (fun j b => (hG.g_pos j b).le) fun j b => (hg1 j b).le
  have hn' : (Fintype.card J : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hω : c.ω1 ^ Fintype.card J ≤ C.ω := (pow_le_pow_right₀ hS.one_le hn).trans C.hω
  have hω1 : 1 ≤ C.ω := (one_le_pow₀ hS.one_le).trans C.hω
  have heb : Real.exp (Fintype.card J * c.β) ≤ C.eb :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn' sβ)).trans C.heb
  have heb0 : 0 ≤ C.eb := (Real.exp_pos _).le.trans heb
  have hη1 : 0 ≤ C.η1 := hρ0.trans e1
  have hη0 : 0 ≤ C.η := by have := one_le_pow₀ (n := n) (by linarith : 1 ≤ 1 + C.η1); linarith
  have hnm : 0 ≤ n * C.mc := by positivity
  have hμ' : (1 + c.μ1) ^ Fintype.card J ≤ 1 + C.μ :=
    (pow_le_pow_right₀ (by linarith) hn).trans C.hμ
  have R := prim_of hPr K hB sβ hS.vt_le hS.one_le hS.W_l2 hω heb
  have X := hX Y S ρ bb Smax cap gb cb ρ0 C.η1 C.η C.μ C.ω C.eb C.mc A c P (ncOf np.qc np.Nc) G C.tc C.tt h0 h1
    C.gb_lt C.cb_lt hρ0 hG hS hGt hF C.qc_pos C.Nc_pos hGc e1 e2
    ((pow_le_pow_right₀ (by linarith) hn).trans e3) (by linarith) sμ1 hμ' hω sβ heb s1c s2c s1r s2r
    s1t s2t C.tc_pos C.tt_pos C.tc_lt smc C.hmc
  dsimp only at X
  obtain ⟨x1, x2, -, -, x5, -, x7, x8, xc, -, -⟩ := X
  obtain ⟨Xr, Xm, Xi, Xs, Xd, X0⟩ := hR Y S ρ bb Smax cap gb cb ρ0 C.η1 C.η C.μ C.ω C.eb C.mc A c P (ncOf np.qc np.Nc)
    G C.tc C.tt h0 h1 C.gb_lt C.cb_lt hρ0 hG hS hGt hF C.qc_pos C.Nc_pos hGc e1 e2
    ((pow_le_pow_right₀ (by linarith) hn).trans e3) (by linarith) sμ1 hμ' hω sβ heb s1c s2c s1r s2r
    s1t s2t C.tc_pos C.tt_pos C.tc_lt smc C.hmc
  obtain ⟨-, i2, i3, -⟩ := hI Y S ρ Smax gb A h0 h1 hG.g_pos hg1
  obtain ⟨-, tF, tS, t4⟩ := hT
  obtain ⟨-, -, lin, mPQ, mell, hEW⟩ := t4 Y ρ Smax gb A hB
  set Pf := PP ρ Smax gb A (S.F ρ) with hPf
  set Rr := RR S ρ Smax cap gb ρ0 A with hRr
  set Q := Rp S ρ A.sim with hQ
  let E : St ι J V → ℝ := fun s => EWd ρ Smax gb A s.1
  have hE : ∀ s, 1 ≤ E s ∧ E s ≤ 1 + C.μ := fun s =>
    ⟨(hEW c.μ1 sμ1 hS.W_mean s.1).1, (hEW c.μ1 sμ1 hS.W_mean s.1).2.trans hμ'⟩
  have eF : S.F ρ = fun y => 1 + ∑ π ∈ univ, G π y := funext hF
  have dP : ∀ s, Pf s = E s + ∑ π, PP ρ Smax gb A (G π) s := fun s => by
    rw [hPf, eF]; exact (lin univ G (fun π _ => hGt π) s).1
  have dQ : ∀ s, Q s = 1 + ∑ π, QQ Y (G π) s := fun s => by
    rw [i2, eF]; exact (lin univ G (fun π _ => hGt π) s).2
  let Cs : ℕ → St ι J V → Prop := fun i => Sh ρ Smax gb A G (C.t i) (C.Wc i)
  let τ : ℕ → ℝ := fun i => ∑ π, C.t i π
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => sum_nonneg fun π _ => (C.t_pos i π).le
  have hτn : ∀ i ≤ C.ns, τ i ≤ τ C.ns := fun i hi => sum_le_sum fun π _ => C.t_mono π hi
  have hτlt : τ C.ns < 1 / 2 := C.tau_lt
  have hτ00 : τ 0 < 1 / 2 := (hτn 0 (Nat.zero_le _)).trans_lt hτlt
  have hW1 : ∀ i, 1 ≤ C.Wc i := fun i => C.W_one.trans (C.W_mono (Nat.zero_le i))
  have cP : ∀ i s, Cs i s → |Pf s - E s| ≤ τ i := fun i s h => by
    rw [dP, add_sub_cancel_left]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => (h.2 π).1)
  have cQ : ∀ i s, Cs i s → |Q s - 1| ≤ τ i := fun i s h => by
    rw [dQ, add_sub_cancel_left]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => (h.2 π).2)
  have pind := fun i (hi : i ≤ C.ns) =>
    pot_ind K R hGt (C.q_pos i) (hGN i) (C.t_pos i) (hW1 i) heb0 (C.hdel i hi)
  have pcQ := pot_cutQ K R hGt (C.q_pos C.ns) (hGN C.ns) (C.t_pos C.ns) (hW1 _) heb0 (C.hdel _ le_rfl) dQ
  have pcP := pot_cutP K R hGt (C.q_pos C.ns) (hGN C.ns) (C.t_pos C.ns) (hW1 _) heb0 (C.hdel _ le_rfl)
    (Pf := Pf) sμ.le fun s => by rw [dP]; linarith [(hE s).2]
  let Rt : St ι J V → ℝ := fun s => Rr s / (1 + C.mc) ^ nused s.1
  have hk : ∀ s : St ι J V, (nused s.1 : ℝ) ≤ n := fun s => by
    have := K.total s.1
    exact_mod_cast (by omega : nused s.1 ≤ n)
  have pk : ∀ s : St ι J V, 1 ≤ (1 + C.mc) ^ nused s.1 := fun s => one_le_pow₀ (by linarith)
  have R0 : ∀ s, 0 ≤ Rr s := fun s => (x5 s).1.trans (x5 s).2.1
  have Rt0 : ∀ s, 0 ≤ Rt s := fun s => div_nonneg (R0 s) (by linarith [pk s])
  have RtU : ∀ s, Rt s ≤ Rr s := fun s => div_le_self (R0 s) (pk s)
  have RtL : ∀ s, (1 - n * C.mc) * Rr s ≤ Rt s := fun s => by
    rw [le_div_iff₀ (by linarith [pk s])]
    have b1 := bern smc (nused s.1)
    have b2 : (1 - n * C.mc) * (1 + C.mc) ^ nused s.1 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by nlinarith [hk s]) (by linarith [pk s])).trans b1
    nlinarith [R0 s]
  let D : ℕ → ℝ := fun i => Dsh (τ i) C.μ (C.η + n * C.mc)
  have hD0 : ∀ i ≤ C.ns, 0 ≤ D i := fun i hi =>
    Dsh_nonneg (hτ0 i) ((hτn i hi).trans_lt hτlt) sμ.le (by linarith)
  have hD : ∀ s, ∀ i ≤ C.ns, Cs i s → |Rt s / Q s - 1| ≤ D i := fun s i hi h => by
    have p0 := (x1 s).le
    refine Dsh_bound (hτn i hi) (hτ0 i) hτlt sμ.le (by linarith) (by linarith) (hE s).1 (hE s).2
      (cP i s h) (cQ i s h) ?_ ?_
    · have := RtU s; have := (x2 s).2; nlinarith
    · have a1 := RtL s
      have a2 := mul_le_mul_of_nonneg_left (x2 s).1 (by linarith : 0 ≤ 1 - n * C.mc)
      nlinarith [mul_nonneg (mul_nonneg hη0 hnm) p0]
  let Ar : (ι → ℝ) → ℝ := fun y => S.F ρ y - 1 - ∑ k ∈ T, Hg k y
  have tAr : Tame Ar :=
    ((tS S ρ h0.le h1).sub (Tame.const 1)).sub (Tame.sum _ fun k hk => hHt k hk)
  let Hh : Option ℕ → (ι → ℝ) → ℝ := fun o => o.elim Ar fun k => Hg k
  have eF2 : S.F ρ = fun y => 1 + ∑ o ∈ insertNone T, Hh o y := by
    funext y; rw [sum_insertNone]; simp only [Hh, Ar, Option.elim]; ring
  have tH : ∀ o ∈ insertNone T, Tame (Hh o) := fun o ho => by
    cases o with
    | none => exact tAr
    | some k => exact hHt k ((Finset.mem_insertNone.1 ho) k rfl)
  have pχ := pot_chi K R (Cs 0) (fun s h => h.1) (by linarith [hW1 0]) C.hsW (by linarith) ssW sNA sμ
    T Hg ξ hξ0 hH Ar tAr hNA E Pf Q hE
    (fun s => by
      have := (lin (insertNone T) Hh tH s).1
      rw [← eF2, sum_insertNone] at this; exact this)
    (fun s => by
      have := (lin (insertNone T) Hh tH s).2
      rw [← eF2, sum_insertNone, ← i2] at this; exact this)
  have hQl : ∀ s, Cs 0 s → 1 - τ 0 ≤ Q s := fun s h => by linarith [(abs_le.1 (cQ 0 s h)).1]
  have hτp : 0 < 1 - τ 0 := by linarith
  have sqd : ∀ (x : ℝ) s, (x / √(Q s)) ^ 2 = x ^ 2 / Q s := fun x s => by
    rw [div_pow, Real.sq_sqrt (i3 s).le]
  have f1 : Pot A (fun s => (if Cs 0 s then (Pf s - Q s) / √(Q s) else 0) ^ 2) (C.α1 ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) ?_ (K.psmul _ _ (1 / (1 - τ 0)) (by positivity) pχ)
    · by_cases h : Cs 0 s
      · simp only [h, if_true, sqd]
        rw [one_div, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hτp (hQl s h)
      · simp [h]
    · rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hτp]
      refine le_trans (pow_le_pow_left₀ ?_ (by linarith [C.hχ, hxs] : C.μ + ∑ k ∈ T, ξ k + (C.ω * C.sW + 1) * np.NA ≤ C.χ) 2) C.hα1
      have : 0 ≤ ∑ k ∈ T, ξ k := sum_nonneg fun k hk => (hξ0 k hk).le
      have : 0 < C.ω := by linarith
      have : 0 ≤ (C.ω * C.sW + 1) * np.NA := by positivity
      linarith [hxs]
  have z0 : ∀ (qv : P → ℕ) (Nv : P → ℝ), (∀ π, 0 < Nv π) → ∀ t : P → ℝ, (∀ π, 0 < t π) →
      0 ≤ zOf (ncOf qv Nv) C.ω C.eb t := fun qv Nv hN t ht =>
    sum_nonneg fun π _ => by
      have := ht π; have := hN π; have : 0 < C.ω := by linarith
      simp only [ncOf]
      positivity
  have zc := z0 np.qc np.Nc C.Nc_pos _ C.tc_pos
  have zt := z0 np.qt np.Nt C.Nt_pos _ C.tt_pos
  have τc : 0 ≤ ∑ π, C.tc π := sum_nonneg fun π _ => (C.tc_pos π).le
  have τt : 0 ≤ ∑ π, C.tt π := sum_nonneg fun π _ => (C.tt_pos π).le
  have hD00 : 0 ≤ Dsh (τ 0) C.μ 0 := Dsh_nonneg (hτ0 0) hτ00 sμ.le le_rfl
  have f2 : ∀ s, Cs 0 s → ((Rr s - Pf s) / √(Q s)) ^ 2 ≤ (1 + Dsh (τ 0) C.μ 0) * Xr s := by
    intro s h
    have hp := x1 s
    have hb := Dsh_bound (η := 0) (R := Pf s) (hτn 0 (Nat.zero_le _)) (hτ0 0) hτlt sμ.le le_rfl
      zero_le_one (hE s).1 (hE s).2 (cP 0 s h) (cQ 0 s h) (by simp) (by simp)
    have h3 : Pf s / Q s ≤ 1 + Dsh (τ 0) C.μ 0 := by linarith [(abs_le.1 hb).2]
    have e : (Rr s - Pf s) ^ 2 / Q s = Pf s / Q s * ((Rr s - Pf s) ^ 2 / Pf s) := by
      have := (i3 s).ne'; field_simp
    rw [sqd, e]
    exact mul_le_mul h3 (Xd s) (by positivity) (by linarith)
  have Xn : ∀ s, 0 ≤ Xr s := fun s => le_trans (by have := x1 s; positivity) (Xd s)
  have f3 : Pot A (fun s => (if Cs 0 s then (Rt s - Rr s) / √(Q s) else 0) ^ 2) (C.α3 ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) le_rfl (K.pconst _ (sq_nonneg _))
    by_cases h : Cs 0 s
    · simp only [h, if_true, sqd]
      rw [div_le_iff₀ (i3 s)]
      refine le_trans ?_ (C.hα3.trans (mul_le_mul_of_nonneg_left (hQl s h) (sq_nonneg _)))
      have a1 : Pf s ≤ 1 + C.μ + τ 0 := by linarith [(abs_le.1 (cP 0 s h)).2, (hE s).2]
      have a2 : Rr s ≤ (1 + C.η) * (1 + C.μ + τ 0) :=
        (x2 s).2.trans (mul_le_mul_of_nonneg_left a1 (by linarith))
      have a3 := mul_le_mul_of_nonneg_left a2 hnm
      have a4 := RtL s
      have a5 := RtU s
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith) (by simp only [τ] at a3; nlinarith) 2
    · simpa [h] using sq_nonneg C.α3
  have f13 := K.sq_add sα1 sα3 f1 f3
  set χe := C.α1 + C.α2 + C.α3 with hχe
  have χ0 : 0 < χe := by linarith
  have fχ : ∀ s, (if Cs 0 s then (Rt s - Q s) ^ 2 / Q s else 0) ≤
      χe / (C.α1 + C.α3) * ((if Cs 0 s then (Pf s - Q s) / √(Q s) else 0) +
        (if Cs 0 s then (Rt s - Rr s) / √(Q s) else 0)) ^ 2 +
      χe / C.α2 * ((1 + Dsh (τ 0) C.μ 0) * Xr s) := fun s => by
    by_cases h : Cs 0 s
    · simp only [h, if_true]
      have a1 := Moulin.Proof.Renyi.add_sq_le (A := (Pf s - Q s) / √(Q s) + (Rt s - Rr s) / √(Q s))
        (B := (Rr s - Pf s) / √(Q s)) (by linarith : 0 < C.α1 + C.α3) sα2
      have e1 : ((Pf s - Q s) / √(Q s) + (Rt s - Rr s) / √(Q s) + (Rr s - Pf s) / √(Q s)) ^ 2 =
          (Rt s - Q s) ^ 2 / Q s := by
        rw [← add_div, ← add_div, sqd]; congr 2; ring
      have e2 : C.α1 + C.α3 + C.α2 = χe := by rw [hχe]; ring
      rw [e1, e2] at a1
      exact a1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (f2 s h) (by positivity)))
    · simp only [h, if_false]
      have := Xn s
      positivity
  have fsh := K.psum (range C.ns) (fun i s => (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 *
      (if Cs i s then 0 else 1)) _ fun i hi =>
    K.psmul _ _ ((1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2)
      (by have := hD0 (i + 1) (mem_range.1 hi); have := hτ0 (i + 1); positivity)
      (pind i (mem_range.1 hi).le)
  have ha0 : (0 : ℝ) ≤ a2 := Nat.cast_nonneg a2
  have D0n := hD0 0 (Nat.zero_le _)
  obtain ⟨Λ, Λs, -, Λd, Λi⟩ := K.padd _ _ _ _ (pind 0 (Nat.zero_le _)) (K.padd _ _ _ _
    (K.psmul _ _ ((a2 : ℝ) + 2) (by positivity) (K.padd _ _ _ _ xc pcQ))
    (K.psmul _ _ (((a2 : ℝ) + 2) * (a2 + 1) / 2) (by positivity) (K.padd _ _ _ _
      (K.psmul _ _ ((1 + D 0) ^ a2 * (χe / (C.α1 + C.α3))) (by positivity) f13) fsh)))
  let c2 : ℝ := ((a2 : ℝ) + 2) * (a2 + 1) / 2 * (1 + D 0) ^ a2 * (χe / C.α2 * (1 + Dsh (τ 0) C.μ 0))
  have c20 : 0 ≤ c2 := by positivity
  let Ψ0 : St ι J V → ℝ := fun s => (((a2 : ℝ) + 1) * (-Q s) + Λ s) + c2 * Xr s
  have Ψd' : ∀ s, (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) +
      (if Cs 0 s then 0 else 1) ≤ Ψ0 s := fun s => by
    have p1 := shell_pt a2 (i3 s) (Rt0 s) (fun i => Cs i s) C.ns τ D
      (fun i _ h => by linarith [(abs_le.1 (cQ i s h)).2]) (hD s) hD0 hτ0
    have p2 := mul_le_mul_of_nonneg_left (fχ s)
      (by positivity : 0 ≤ ((a2 : ℝ) + 2) * (a2 + 1) / 2 * (1 + D 0) ^ a2)
    have p3 : (if Cs 0 s then (0 : ℝ) else 1) + (((a2 : ℝ) + 2) * (Rt s + if Cs C.ns s then 0 else Q s) +
        ((a2 : ℝ) + 2) * (a2 + 1) / 2 * ((1 + D 0) ^ a2 * (χe / (C.α1 + C.α3)) *
          ((if Cs 0 s then (Pf s - Q s) / √(Q s) else 0) +
            (if Cs 0 s then (Rt s - Rr s) / √(Q s) else 0)) ^ 2 +
          ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 *
            (if Cs i s then 0 else 1))) ≤ Λ s := le_trans (le_of_eq (by congr)) (Λd s)
    have p4 : (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) ≤
        ((a2 : ℝ) + 1) * (-Q s) + (((a2 : ℝ) + 2) * (Rt s + if Cs C.ns s then 0 else Q s) +
        ((a2 : ℝ) + 2) * (a2 + 1) / 2 * ((1 + D 0) ^ a2 *
          (if Cs 0 s then (Rt s - Q s) ^ 2 / Q s else 0) +
          ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 *
            (if Cs i s then 0 else 1))) := by convert p1
    simp only [Ψ0, c2]
    nlinarith
  have Φ0 : ∀ s, 0 ≤ (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) := fun s => by
    split
    · exact mul_nonneg (i3 s).le (pow_nonneg (div_nonneg (Rt0 s) (i3 s).le) _)
    · exact le_rfl
  have I0 : ∀ s, 0 ≤ (if Cs 0 s then (0 : ℝ) else 1) := fun s => by split <;> norm_num
  have Ψd : ∀ s, (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) ≤ Ψ0 s := fun s => by
    linarith [Ψd' s, I0 s]
  have Ψ00 : ∀ s, 0 ≤ Ψ0 s := fun s => (Φ0 s).trans (Ψd s)
  obtain ⟨L0, L1, L2⟩ := C.hL
  have L1' : D 0 ≤ 1 := L1
  have L2' : C.Lo ≤ (1 - τ 0) * (1 - D 0) ^ (a2 + 2) := L2
  have ΨL : ∀ s, C.Lo ≤ Ψ0 s := fun s => by
    refine le_trans ?_ (Ψd' s)
    by_cases h : Cs 0 s
    · have hn : Cs C.ns s := ⟨h.1.trans (mul_le_mul_of_nonneg_right (C.W_mono (Nat.zero_le _))
        (R.ell_pos s).le), fun π => ⟨(h.2 π).1.trans (C.t_mono π (Nat.zero_le _)),
          (h.2 π).2.trans (C.t_mono π (Nat.zero_le _))⟩⟩
      simp only [h, hn, if_true, add_zero]
      refine L2'.trans (mul_le_mul (hQl s h) (pow_le_pow_left₀ (by linarith) ?_ _)
        (pow_nonneg (by linarith) _) (i3 s).le)
      linarith [(abs_le.1 (hD s 0 (Nat.zero_le _) h)).1]
    · simp only [h, if_false]
      have : (1 - τ 0) * (1 - D 0) ^ (a2 + 2) ≤ 1 :=
        mul_le_one₀ (by linarith [hτ0 0]) (pow_nonneg (by linarith) _)
          (pow_le_one₀ (by linarith) (by linarith))
      linarith [Φ0 s]
  have Ψs : SupG A (1 + C.sr) Ψ0 :=
    supG_inc (K.add _ _ _ (K.smul _ _ _ (by positivity) x7) Λs) Xm Xi Xs c20 C.hsr.1 C.hsr.2 ΨL
  have mC : ∀ dd : Dst J V, MeasurableSet {y | Cs C.ns (dd, y)} := fun dd => by
    simp only [Cs, Sh, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_le measurable_const ((mell dd).const_mul _)).inter
      (MeasurableSet.iInter fun π =>
        (measurableSet_le (mPQ _ (hGt π) dd).1.abs measurable_const).inter
          (measurableSet_le (mPQ _ (hGt π) dd).2.abs measurable_const))
  refine ⟨Cs C.ns, fun s => ((1 + C.mc) ^ (a2 + 2)) ^ nused s.1 * Ψ0 s,
    (1 + C.η) * ((1 + C.μ + 2 * ∑ π, C.t C.ns π) * C.del C.ns +
      (∑ π, C.t C.ns π) * (C.eb ^ ((C.θ C.ns + 1) * (C.θ C.ns + 2) / 2) / C.Wc C.ns ^ C.θ C.ns)),
    mC, fun s => mul_nonneg (by positivity) (Ψ00 s), fun s h => ?_, ?_, ?_, ?_, C.heps⟩
  · have hq := i3 s
    have e : ((1 + C.mc) ^ (a2 + 2)) ^ nused s.1 * (Q s * (Rt s / Q s) ^ (a2 + 2)) =
        Rr s ^ (a2 + 2) / Q s ^ (a2 + 2 - 1) := by
      have hp : (1 + C.mc) ^ nused s.1 ≠ 0 := by linarith [pk s]
      rw [← pow_mul, mul_comm (a2 + 2), pow_mul, show a2 + 2 - 1 = a2 + 1 from rfl]
      simp only [Rt, div_pow]
      field_simp
      ring
    have hd : Q s * (Rt s / Q s) ^ (a2 + 2) ≤ Ψ0 s := by
      have := Ψd s
      rwa [if_pos h] at this
    refine le_trans (le_of_eq e.symm) ?_
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  · exact supG_mono (supG_used (by positivity) Ψs)
      (fun s => mul_nonneg (by positivity) (Ψ00 s)) C.hσ
  · simp only [K.uinit, pow_zero, one_mul, Ψ0, x8]
    refine le_trans ?_ C.hs0
    have m1 : (Fintype.card J : ℝ) * (((1 + C.η) * c.m2c + C.mc) * zOf (ncOf np.qc np.Nc) C.ω C.eb C.tc) ≤
        n * (((1 + C.η) * c.m2c + C.mc) * zOf (ncOf np.qc np.Nc) C.ω C.eb C.tc) :=
      mul_le_mul_of_nonneg_right hn' (by positivity)
    have m2 : ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 * C.del i =
        ∑ i ∈ range C.ns, C.del i * (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 :=
      sum_congr rfl fun i _ => by ring
    rw [m2] at Λi
    have m3 : Xr (init ι J V) ≤
        n * (((1 + C.η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * C.η * c.m2c) * zOf (ncOf np.qc np.Nc) C.ω C.eb C.tc) :=
      X0.trans (mul_le_mul_of_nonneg_right hn' (by positivity))
    have m4 := mul_le_mul_of_nonneg_left m3 c20
    have m5 : (1 + D 0) ^ a2 * (χe / (C.α1 + C.α3)) * (C.α1 + C.α3) ^ 2 =
        χe * (C.α1 + C.α3) * (1 + D 0) ^ a2 := by
      have : C.α1 + C.α3 ≠ 0 := by linarith
      field_simp
    rw [m5] at Λi
    have m6 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ (a2 : ℝ) + 2)
    simp only [c2] at m4 ⊢
    simp only [τ, D, hχe] at Λi m4 ⊢
    linarith
  · refine K.pmono _ _ _ _ (fun s => ?_) le_rfl (K.psmul _ _ (1 + C.η) (by linarith) pcP)
    by_cases h : Cs C.ns s
    · have h' : Sh ρ Smax gb A G (C.t C.ns) (C.Wc C.ns) s := h
      simp [h, h']
    · have h' : ¬ Sh ρ Smax gb A G (C.t C.ns) (C.Wc C.ns) s := h
      simp only [h, h', if_false]
      linarith [(x2 s).2]

end MoulinTracked.Proof.Closing
