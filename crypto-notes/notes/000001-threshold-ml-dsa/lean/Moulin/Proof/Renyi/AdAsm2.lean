import Moulin.Proof.Renyi.AdAsm
import Moulin.Proof.Renyi.AdSpec2
import Moulin.Proof.Renyi.AdTameUpd

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type}

def SpecBlock2 (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  ∀ (Y : Layout ι J) (S : Src Ξ ι) (ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ) (d : ℕ → ℝ)
    (U : Matrix ι ι ℝ) (A : Acts Y V) (c : StepC) (P : Type) [Fintype P] (nc : NormC P) (n a2 : ℕ),
    0 < ρ → ρ < 1 → Flat U → 0 ≤ ρ0 → Fintype.card J ≤ n → Gate ρ bb Smax cap gb cb ρ0 A →
    StepOK ρ Smax cap gb ρ0 A c → NormOK (S.F ρ) d U nc →
    Close2 n (Fintype.card ι) a2 gb cb ρ0 c nc s0 σ eps → BlockPot S ρ A (a2 + 2) s0 σ eps

namespace Asm

variable {Y : Layout ι J} {A : Acts Y V}

lemma supG_inc {f X : St ι J V → ℝ} {c k Lo sr : ℝ} (hf : Sup A f)
    (hm : ∀ d, Measurable fun y => X (d, y))
    (hi : ∀ s j a, s.1 j = none → Integrable (fun z => X (accU Y s j a z)) (γ ι))
    (hX : ∀ s j a, s.1 j = none → Estep A X s j a ≤ X s + k) (hc : 0 ≤ c) (hsr : 0 ≤ sr)
    (hk : c * k ≤ sr * Lo) (hL : ∀ s, Lo ≤ f s + c * X s) :
    SupG A (1 + sr) fun s => f s + c * X s := by
  refine ⟨fun d => (hf.meas d).add ((hm d).const_mul c),
    fun s j a hs => (hf.int s j a hs).add ((hi s j a hs).const_mul c), fun s j a hs => ?_⟩
  have e : Estep A (fun s => f s + c * X s) s j a = Estep A f s j a + c * Estep A X s j a := by
    unfold Estep
    rw [integral_add (hf.int s j a hs) ((hi s j a hs).const_mul c), integral_const_mul]
    ring
  have h1 := hf.le s j a hs
  have h2 := mul_le_mul_of_nonneg_left (hX s j a hs) hc
  have h3 := mul_le_mul_of_nonneg_left (hL s) hsr
  rw [e]
  nlinarith

lemma supG_used {f : St ι J V → ℝ} {σ σ' : ℝ} (hσ : 0 ≤ σ) (hf : SupG A σ' f) :
    SupG A (σ * σ') fun s => σ ^ nused s.1 * f s := by
  refine ⟨fun d => (hf.meas d).const_mul (σ ^ nused d),
    fun s j a hs => (hf.int s j a hs).const_mul (σ ^ nused (Function.update s.1 j (some (a, true)))),
    fun s j a hs => ?_⟩
  have e : Estep A (fun s => σ ^ nused s.1 * f s) s j a = σ ^ (nused s.1 + 1) * Estep A f s j a := by
    unfold Estep
    simp only [accU, rejU, Upd.nused_upd s.1 j hs, integral_const_mul]
    ring
  rw [e]
  calc _ ≤ σ ^ (nused s.1 + 1) * (σ' * f s) :=
        mul_le_mul_of_nonneg_left (hf.le s j a hs) (by positivity)
    _ = _ := by ring

end Asm

open Moulin.Proof.Renyi.Ad.Asm in
set_option maxHeartbeats 1600000 in
theorem specBlock2_of (hI : SpecIdealA Ξ ι J V) (hP : SpecPot ι J V) (hT : SpecTame Ξ ι J V)
    (hPr : SpecPrim ι J V) (hXi : SpecXi ι J V) (hX : SpecX Ξ ι J V)
    (hR : SpecRhoInc Ξ ι J V) : SpecBlock2 Ξ ι J V := by
  intro Y S ρ bb Smax cap gb cb ρ0 s0 σ eps d U A c P _ nc n a2 h0 h1 hU hρ0 hn hG hS hN C
  classical
  obtain ⟨sβ, sgam, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, sNA, ssW, sμ, sα1, sα2, sα3⟩ := C.signs
  obtain ⟨e1, e2, e3, e4⟩ := C.hη1
  obtain ⟨⟨G, hGt, hF, hGN⟩, hn1, hNA⟩ := hN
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
  have X := hX Y S ρ bb Smax cap gb cb ρ0 C.η1 C.η C.μ C.ω C.eb C.mc A c P nc G C.tc C.tt h0 h1
    C.gb_lt C.cb_lt hρ0 hG hS hGt hF C.q_pos C.N_pos hGN e1 e2
    ((pow_le_pow_right₀ (by linarith) hn).trans e3) (by linarith) sμ1 hμ' hω sβ heb s1c s2c s1r s2r
    s1t s2t C.tc_pos C.tt_pos C.tc_lt smc C.hmc
  dsimp only at X
  obtain ⟨x1, x2, x3, -, x5, -, x7, x8, xc, -, xt⟩ := X
  obtain ⟨Xr, Xm, Xi, Xs, Xd, X0⟩ := hR Y S ρ bb Smax cap gb cb ρ0 C.η1 C.η C.μ C.ω C.eb C.mc A c P nc
    G C.tc C.tt h0 h1 C.gb_lt C.cb_lt hρ0 hG hS hGt hF C.q_pos C.N_pos hGN e1 e2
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
    pot_ind K R hGt C.q_pos hGN (C.t_pos i) (hW1 i) heb0 (C.hdel i hi)
  have pcQ := pot_cutQ K R hGt C.q_pos hGN (C.t_pos C.ns) (hW1 _) heb0 (C.hdel _ le_rfl) dQ
  have pcP := pot_cutP K R hGt C.q_pos hGN (C.t_pos C.ns) (hW1 _) heb0 (C.hdel _ le_rfl)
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
  let Ar : (ι → ℝ) → ℝ := fun y => S.F ρ y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y
  have tAr : Tame Ar :=
    ((tS S ρ h0.le h1).sub (Tame.const 1)).sub (Tame.sum _ fun k _ => tF d U 1 k hU.orth)
  let Hh : Option ℕ → (ι → ℝ) → ℝ := fun o => o.elim Ar fun k => FrK d U 1 k
  have eF2 : S.F ρ = fun y => 1 + ∑ o ∈ insertNone nc.K1, Hh o y := by
    funext y; rw [sum_insertNone]; simp only [Hh, Ar, Option.elim]; ring
  have tH : ∀ o ∈ insertNone nc.K1, Tame (Hh o) := fun o _ => by
    cases o with
    | none => exact tAr
    | some k => exact tF d U 1 k hU.orth
  have pχ := pot_chi K R (Cs 0) (fun s h => h.1) (by linarith [hW1 0]) C.hsW (by linarith) ssW sNA sμ
    nc.K1 (fun k => FrK d U 1 k) C.ξ (fun k hk => (C.hξ k hk).2.2.2.2.1) (fun k hk => by
      obtain ⟨y1, y2, y3, y4, -, y6⟩ := C.hξ k hk
      refine K.pmono _ _ _ _ (fun s => le_rfl) (le_trans (xiSq_mono hn sβ C.gb_nonneg sgam y2
        ((one_le_pow₀ hS.one_le).trans y3)) y6)
        (hXi Y ρ Smax gb c.β c.gam c.ω1 c.ψ1 (C.ch k) (C.la k) (C.lam2 k) (nc.n1 k) A d U k hB hU
          hS.vt_le hS.gam_le sβ sgam C.gb_nonneg hS.one_le hS.W_l2 hS.ψ_nonneg hS.ψ_l2 y1 y2 y3 y4
          (hn1 k hk))) Ar tAr hNA E Pf Q hE
    (fun s => by
      have := (lin (insertNone nc.K1) Hh tH s).1
      rw [← eF2, sum_insertNone] at this; exact this)
    (fun s => by
      have := (lin (insertNone nc.K1) Hh tH s).2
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
      refine le_trans (pow_le_pow_left₀ ?_ C.hχ 2) C.hα1
      have : 0 ≤ ∑ k ∈ nc.K1, C.ξ k := sum_nonneg fun k hk => (C.hξ k hk).2.2.2.2.1.le
      have : 0 < C.ω := by linarith
      positivity
  have z0 : ∀ t : P → ℝ, (∀ π, 0 < t π) → 0 ≤ zOf nc C.ω C.eb t := fun t ht =>
    sum_nonneg fun π _ => by
      have := ht π; have := C.N_pos π; have : 0 < C.ω := by linarith
      positivity
  have zc := z0 _ C.tc_pos
  have zt := z0 _ C.tt_pos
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
      have a1 := add_sq_le (A := (Pf s - Q s) / √(Q s) + (Rt s - Rr s) / √(Q s))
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
  refine ⟨fun s => if Cs C.ns s then Rg S ρ cap A s else 0,
    fun s => ((1 + C.mc) ^ (a2 + 2)) ^ nused s.1 * Ψ0 s, fun dd => ?_, fun s => ?_, fun s => ?_,
    fun s => ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (mC dd) (x3 dd) measurable_const
  · dsimp only; split; exacts [(x5 s).1, le_rfl]
  · dsimp only; split; exacts [(x5 s).2.2, (x5 s).1.trans (x5 s).2.2]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Ψd s) (by positivity))
    by_cases h : Cs C.ns s
    · simp only [h, if_true]
      have hq := i3 s
      have e : ((1 + C.mc) ^ (a2 + 2)) ^ nused s.1 * (Q s * (Rt s / Q s) ^ (a2 + 2)) =
          Rr s ^ (a2 + 2) / Q s ^ (a2 + 2 - 1) := by
        have hp : (1 + C.mc) ^ nused s.1 ≠ 0 := by linarith [pk s]
        rw [← pow_mul, mul_comm (a2 + 2), pow_mul, show a2 + 2 - 1 = a2 + 1 from rfl]
        simp only [Rt, div_pow]
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (x5 s).1 (x5 s).2.1 _) (by positivity)
    · simp [h]
  · exact supG_mono (supG_used (by positivity) Ψs)
      (fun s => mul_nonneg (by positivity) (Ψ00 s)) C.hσ
  · simp only [K.uinit, pow_zero, one_mul, Ψ0, x8]
    refine le_trans ?_ C.hs0
    have m1 : (Fintype.card J : ℝ) * (((1 + C.η) * c.m2c + C.mc) * zOf nc C.ω C.eb C.tc) ≤
        n * (((1 + C.η) * c.m2c + C.mc) * zOf nc C.ω C.eb C.tc) :=
      mul_le_mul_of_nonneg_right hn' (by positivity)
    have m2 : ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 * C.del i =
        ∑ i ∈ range C.ns, C.del i * (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 :=
      sum_congr rfl fun i _ => by ring
    rw [m2] at Λi
    have m3 : Xr (init ι J V) ≤
        n * (((1 + C.η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * C.η * c.m2c) * zOf nc C.ω C.eb C.tc) :=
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
  · refine K.pmono _ _ _ _ (fun s => ?_) (le_trans ?_ C.heps)
      (K.padd _ _ _ _ (K.psmul _ _ (1 + C.η) (by linarith) pcP) xt)
    · by_cases h : Cs C.ns s
      · have h' : Sh ρ Smax gb A G (C.t C.ns) (C.Wc C.ns) s := h
        simp [h, h']
      · have h' : ¬ Sh ρ Smax gb A G (C.t C.ns) (C.Wc C.ns) s := h
        simp only [h, h', if_false]
        linarith [(x5 s).2.1, (x2 s).2]
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hn' ?_)
      have := sμ.le
      positivity

end Moulin.Proof.Renyi.Ad
