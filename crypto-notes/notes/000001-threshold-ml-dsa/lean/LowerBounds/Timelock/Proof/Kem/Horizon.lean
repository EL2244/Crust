import LowerBounds.Timelock.Proof.Kem.Steps
/-! The horizon, with weights in place of uniform draws. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock LowerBounds.Timelock.Count LowerBounds.Timelock.Views
open scoped Classical

variable {K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr : Type*} [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk]
  [Fintype Θs] [Fintype Msg] [Fintype Rw] [Fintype Adv] [Nonempty Pb]

theorem avgI_le {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (f g h : (K → Pb) → Θ → ℝ) (δ : ℝ)
    (hI : 0 < (Inj K Pb).card) (hf : ∀ Γ θ, f Γ θ ≤ g Γ θ + h Γ θ) (hh : ∀ Γ, ∑ θ, w θ * h Γ θ ≤ δ) :
    AvgI w f ≤ AvgI w g + δ := by
  have hI' : (0 : ℝ) < (Inj K Pb).card := by exact_mod_cast hI
  unfold AvgI
  rw [div_add' _ _ _ hI'.ne', div_le_div_iff_of_pos_right hI']
  have h1 : ∑ θ, w θ * ∑ Γ ∈ Inj K Pb, h Γ θ ≤ δ * (Inj K Pb).card := by
    simp only [mul_sum]; rw [sum_comm]
    calc _ ≤ ∑ _Γ ∈ Inj K Pb, δ := sum_le_sum fun Γ _ => hh Γ
      _ = _ := by simp [mul_comm]
  have h2 : ∑ θ, w θ * ∑ Γ ∈ Inj K Pb, f Γ θ ≤ ∑ θ, w θ * ∑ Γ ∈ Inj K Pb, g Γ θ + ∑ θ, w θ * ∑ Γ ∈ Inj K Pb, h Γ θ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun θ _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun Γ _ => hf Γ θ) (hw θ)
  linarith

theorem Pw_or {C : Type*} [Fintype C] (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) {E E1 E2 : C → Prop} (h : ∀ c, E c → E1 c ∨ E2 c) :
    Pw w E ≤ Pw w E1 + Pw w E2 := by
  unfold Pw; rw [← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw c)
  have := h c
  split_ifs <;> simp_all

theorem horizon_weights [Nonempty Sk] (Z : Scheme K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr)
    (ws : Θs → ℝ) (hs0 : ∀ s, 0 ≤ ws s) (hs1 : ∑ s, ws s = 1) (wm : Msg × Rw → ℝ) (hm0 : ∀ x, 0 ≤ wm x) (hm1 : ∑ x, wm x = 1)
    (b lam u k R qs qA Td : ℕ) {kap : ℕ} (hAdv : Fintype.card Adv ≤ 2 ^ b) (hK : Fintype.card K ≤ 2 ^ kap)
    {len : ℕ} (hPb : 2 ^ len ≤ Fintype.card Pb) (hlen : 2 * kap + 1 ≤ len) (hRho : Fintype.card Rho = 2 ^ lam) (hCt : 2 ^ lam ≤ Fintype.card Ct)
    (hlam : 3 ≤ lam) (hkap : lam ≤ kap) (hu2 : u ^ 2 ≤ 2 ^ lam) (hu : ∀ p H, (Tree.run H (Z.derive p)).length ≤ u)
    (hL : ∀ v p out, ∀ ek ∈ Z.keys v p out, ek ∈ out) (hk0 : 0 < k) (hk : ∀ v p out, (Z.keys v p out).length ≤ k)
    (hmono : ∀ v p l s t, s ⊆ t → Z.auth v p l s → Z.auth v p l t)
    (hopen : ∀ v p l cts M sk r U, U ⊆ l.toFinset → Z.auth v p l U →
      Z.unwrap v p l cts (Z.wrap v p l cts M (restrict l.toFinset sk) r) (restrict U sk) = M)
    (hS : ∀ s, AtMost (Z.setupDerive s) qs) (hA : ∀ p, AtMost (Z.derive p) qA) (hD : ∀ v p rs l ct, AtMost (Z.decrypt v p rs l ct) Td)
    (hq : qs + Td ≤ 2 ^ (lam - 1)) (γ : ℝ) (hγ : 0 < γ) (ε η : ℝ) (adv : ℕ → ℝ)
    (hε : ∀ v ∈ Icc 1 R, AvgI (Scheme.wθ ws) (fun Γ θ => Pw (Scheme.wc wm) fun c =>
      Tree.run (answer Γ θ.1) (Z.dec v Γ θ c) ≠ c.2.1) ≤ ε)
    (hη : ∀ v ∈ Icc 1 R, AvgI (Scheme.wθ ws) (fun Γ θ => Pw (Scheme.wc wm)
      (Z.WinsWrap (fun p rs l ct => sim ct.1 (Z.decrypt v p (upTo rs v) l ct)) v Γ θ)) ≤ η)
    (hadv : ∀ v ∈ Icc 1 R, ∑ cs : Fin (R + 1) → Fin ⌊(lam : ℝ) * k / γ⌋₊ → (Pb → Rho) × Msg × Rw,
      (∏ j, Wm (Scheme.wc wm) ⌊(lam : ℝ) * k / γ⌋₊ (cs j)) * AvgI (Scheme.wθ ws) (fun Γ θ => Pw (Scheme.wc wm) (Z.OpensEarly
      (Z.observer R ⌊(lam : ℝ) * k / γ⌋₊ v (qA + (R - 1) * ⌊(lam : ℝ) * k / γ⌋₊ * Td) cs) v Γ θ)) ≤ adv v) :
    ∑ v ∈ Icc 1 R, (1 - adv v - ε - (η + 2 * (qs + Td) / 2 ^ lam) - γ - k * Real.exp (-(lam : ℝ))) ≤
      (⌈((b : ℝ) + lam) / (len - kap - lam / 2 - 1)⌉₊ - 1) + u * ((2 : ℝ) ^ lam)⁻¹ := by
  have : Nonempty Rho := Fintype.card_pos_iff.1 (by rw [hRho]; positivity)
  have : Nonempty (Rho ↪ Ct) := Function.Embedding.nonempty_of_card_le
    (by rw [hRho]; exact hCt)
  have hO : (0 : ℝ) < Fintype.card (Encaps Pb Rho Ct Sk) := by exact_mod_cast Fintype.card_pos
  have hP : (0 : ℝ) < Fintype.card (Pb → Rho) := by exact_mod_cast Fintype.card_pos
  have hθ0 : ∀ θ : Encaps Pb Rho Ct Sk × Θs, 0 ≤ Scheme.wθ ws θ := fun θ => mul_nonneg (by positivity) (hs0 _)
  have hθ1 : ∑ θ : Encaps Pb Rho Ct Sk × Θs, Scheme.wθ ws θ = 1 := by
    simp only [Scheme.wθ, Fintype.sum_prod_type, ← mul_sum, hs1, mul_one, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hc0 : ∀ c : (Pb → Rho) × Msg × Rw, 0 ≤ Scheme.wc wm c := fun c => mul_nonneg (by positivity) (hm0 _)
  have hc1 : ∑ c : (Pb → Rho) × Msg × Rw, Scheme.wc wm c = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Scheme.wc, ← mul_sum, hm1, mul_one, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hI := Inj_pos (K := K) (Pb := Pb) (room hK hPb hlen)
  set m := ⌊(lam : ℝ) * k / γ⌋₊ with hmdef
  have hout : ∀ Γ (θ : Encaps Pb Rho Ct Sk × Θs), Tree.run Γ (toTree θ.1 (Z.derive (Z.pub Γ θ).1)) = Z.out Γ θ :=
    fun Γ θ => (toTree_spec Γ θ.1 _).1
  refine count_views (Θo := Encaps Pb Rho Ct Sk) (fun θo p => toTree θo (Z.derive p)) (fun θ Γ => (Z.pub Γ θ).1)
    (fun j θ Γ => (Z.pub Γ θ).2 j) Z.Tr (Scheme.wθ ws) hθ0 hθ1 (Scheme.wc wm) hc0 hc1 b lam u hAdv hK hPb hlen hlam hkap hu2
    (fun θo p Γ => by rw [(toTree_spec Γ θo _).1]; exact hu _ _) (fun v _ p out => Z.auth v p (Z.keys v p out))
    (fun v _ p out => hmono v p _) (fun v _ p out => (Z.keys v p out).toFinset)
    (fun v _ p out ek hek => List.mem_toFinset.2 (hL v p out ek (List.mem_toFinset.1 hek))) k hk0
    (fun v _ p out => (List.toFinset_card_le _).trans (hk v p out)) R γ hγ ε _ adv (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  ·
    refine le_trans (le_of_eq ?_) (hε v hv)
    congr 1; funext Γ θ; congr 1; funext c
    rw [(Z.Tr_spec v Γ θ.1 _ _ c).1, decide_eq_false_iff_not]; rfl
  ·
    have h2 : 2 * (qs + Td) ≤ Fintype.card Rho := by
      rw [hRho, show lam = (lam - 1) + 1 by omega, pow_succ]; omega
    refine (avgI_le _ hθ0 _ (fun Γ θ => Pw (Scheme.wc wm) (Z.WinsWrap (fun p rs l ct => sim ct.1 (Z.decrypt v p (upTo rs v) l ct)) v Γ θ))
      (fun Γ θ => Pw (Scheme.wc wm) fun c => Hit Γ (Z.Pc v θ.2 c.2) (θ.1, c.1)) _ hI (fun Γ θ => Pw_or _ hc0 fun c hc => ?_)
      (Z.hit_avg ws hs0 hs1 wm hm0 hm1 qs Td hS hD h2 v)).trans (add_le_add
        (hη v hv) ?_)
    · obtain ⟨h1, h3⟩ := hc
      rw [(Z.Tr_spec v Γ θ.1 _ _ c).1, decide_eq_true_iff] at h1
      rw [(Z.Tr_spec v Γ θ.1 _ _ c).2, hout] at h3
      refine Z.eta_cover hmono v Γ θ c _ (fun x hx hl => ?_) h1 h3
      exact mem_inter.2 ⟨mem_image.2 ⟨x, List.mem_toFinset.2 (List.mem_append_right _ hx), rfl⟩, List.mem_toFinset.2 hl⟩
    · rw [hRho]; push_cast; exact le_rfl
  ·
    have hv' := mem_Icc.1 hv
    have hI' : (0 : ℝ) < (Inj K Pb).card := by exact_mod_cast hI
    set B := fun cs : Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw => Z.observer R m v (qA + (R - 1) * m * Td) cs
    have hW0 : ∀ cs : Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw, 0 ≤ ∏ j, Wm (Scheme.wc wm) m (cs j) :=
      fun cs => prod_nonneg fun j _ => Wm_nonneg _ hc0 m _
    calc _ ≤ ∑ cs : Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw, (∏ j, Wm (Scheme.wc wm) m (cs j)) *
          AvgI (Scheme.wθ ws) (fun Γ θ => Pw (Scheme.wc wm) fun c =>
            Tree.run (answer Γ θ.1) (B cs (Z.pub Γ θ).1 (upTo (Z.pub Γ θ).2 (v - 1)) (Z.challenge v Γ θ c)) = c.2.1) := by
          unfold PrI AvgI
          simp only [← mul_div_assoc]
          rw [← sum_div, Fintype.sum_prod_type, sum_comm]
          refine div_le_div_of_nonneg_right (sum_le_sum fun cs _ => ?_) hI'.le
          rw [mul_sum]
          refine sum_le_sum fun θ _ => ?_
          rw [Wall, mul_comm (Scheme.wθ ws θ), mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun Γ _ => ?_) (hθ0 θ)) (hW0 cs)
          split_ifs with ha
          · refine le_of_eq ?_
            unfold Pw
            refine hc1.symm.trans (sum_congr rfl fun c _ => ?_)
            rw [if_pos, mul_one]
            dsimp only at ha
            rw [hout] at ha
            exact Z.observer_win hmono hopen Td qA R m v hD hA hv'.2 cs Γ θ _ c ha
          · exact sum_nonneg fun c _ => mul_nonneg (hc0 c) (by positivity)
      _ ≤ adv v := hadv v hv

end LowerBounds.Timelock.Kem
