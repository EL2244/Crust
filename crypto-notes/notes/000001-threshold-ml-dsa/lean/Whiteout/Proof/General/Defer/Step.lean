import Whiteout.Proof.General.Defer.Invariant
/-! # Deferred nonces: accepted openings -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Deferred
variable {τ : Ty} {P : Par τ} (𝒜 : Adv τ) {cD : ℝ≥0∞}

lemma card_ne : (Fintype.card τ.G : ℝ≥0∞) ≠ 0 ∧ (Fintype.card τ.G : ℝ≥0∞) ≠ ⊤ :=
  ⟨by simp, by simp⟩

noncomputable def nu (P : Par τ) (kc : τ.Kc) (a : τ.G) (x : τ.Z) : ℝ≥0∞ :=
  Fintype.card τ.G * if P.Abar x = a then P.Dm kc 1 x else 0

lemma good_defer (hD : Defer P cD) {t : Sd τ} (I : Inv P t) {i : τ.Pa} {ct : τ.Ct}
    (hc : t.b.can2 P i ct) (hl : ¬ t.b.lastB P i ct) (hlt : t.df.cnt ct + 1 < P.he ct)
    {m : τ.Z → ℝ≥0∞} (hm : Good P cD t ct m) (w : τ.G) (wh : τ.Wh) :
    Good P cD { t with b := t.b.bind2 P i ct wh 0, df := upd2 t.df ct i (some w) } ct
      (conv m (nu P ct.kc ((P.γ ct i).g w))) := by
  obtain ⟨hH, nb, -, -, nd⟩ := I.unbound hc
  have nF : ¬ Full P t.b ct := fun h => nb (h i hH)
  have nF' : ¬ Full P (t.b.bind2 P i ct wh 0) ct := fun h => hl ((full_bind_self wh 0).1 h)
  have hal := hc.2.2.2.1
  have he : P.he ct = ct.2.1.card - P.f := rfl
  obtain ⟨m1, m2⟩ := hm
  obtain ⟨m2, m3⟩ := m2 nF
  simp only [g, if_neg nF] at m1
  set a := (P.γ ct i).g w
  have inv : (Fintype.card τ.G : ℝ≥0∞) * (Fintype.card τ.G : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel card_ne.1 card_ne.2
  have mass : ∑' r, nu P ct.kc a r ≤ cD := by
    have h := hD.one ct.kc _ hal (by omega) a
    rw [Pr_eq] at h
    unfold nu
    rw [ENNReal.tsum_mul_left]
    calc _ = (Fintype.card τ.G : ℝ≥0∞) * Ex (P.Dm ct.kc 1) fun r => if P.Abar r = a then 1 else 0 := by
          congr 1; unfold Ex; congr 1; funext r; by_cases e : P.Abar r = a <;> simp [e]
      _ ≤ Fintype.card τ.G * (cD * (Fintype.card τ.G : ℝ≥0∞)⁻¹) := mul_le_mul_right h _
      _ = cD := by rw [mul_left_comm, inv, mul_one]
  refine ⟨?_, fun _ => ⟨fun y hy => ?_, fun R => ?_⟩⟩
  · simp only [g, if_neg nF', cnt_upd _ _ _ _ nd]
    have := tsum_conv m (nu P ct.kc a) fun _ => 1
    simp only [mul_one] at this
    rw [this, ENNReal.tsum_mul_right, pow_succ]
    exact mul_le_mul' m1 mass
  · obtain ⟨x, h1, h2⟩ := conv_ne_zero hy
    have h3 : P.Abar (y - x) = a := by
      by_contra e; exact h2 (by unfold nu; rw [if_neg e, mul_zero])
    simp only [dsum_upd _ _ _ _ nd]
    rw [← m2 x h1]; change _ = _ + a; rw [← h3, map_sub]; abel
  · simp only [cnt_upd _ _ _ _ nd]
    have h := hD.conv ct.kc _ (t.df.cnt ct + 1) hal (by omega) (by omega) a R
    calc conv (conv m (nu P ct.kc a)) (P.Dm ct.kc 1) R
        = ∑' x, m x * ∑' r, nu P ct.kc a r * P.Dm ct.kc 1 (R - (x + r)) :=
          tsum_conv m (nu P ct.kc a) fun y => P.Dm ct.kc 1 (R - y)
      _ = ∑' r, nu P ct.kc a r * conv m (P.Dm ct.kc 1) (R - r) := by
          unfold conv
          simp only [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]; congr 1; funext r; congr 1; funext x
          rw [show R - (x + r) = R - r - x by abel]; ring
      _ ≤ ∑' r, nu P ct.kc a r * (cD ^ t.df.cnt ct * P.Dm ct.kc (t.df.cnt ct + 1) (R - r)) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul_right (m3 _) _
      _ = cD ^ t.df.cnt ct * (Fintype.card τ.G * ∑' r, if P.Abar r = a then
            P.Dm ct.kc 1 r * P.Dm ct.kc (t.df.cnt ct + 1) (R - r) else 0) := by
          simp only [← ENNReal.tsum_mul_left]
          congr 1; funext r; unfold nu; split_ifs <;> ring
      _ ≤ cD ^ t.df.cnt ct * (Fintype.card τ.G * (cD * (Fintype.card τ.G : ℝ≥0∞)⁻¹ *
            P.Dm ct.kc (t.df.cnt ct + 1 + 1) R)) := mul_le_mul_right (mul_le_mul_right h _) _
      _ = _ := by
          rw [pow_succ, mul_assoc cD, mul_left_comm (Fintype.card τ.G : ℝ≥0∞), ← mul_assoc (Fintype.card τ.G : ℝ≥0∞),
            inv, one_mul, mul_assoc]

lemma split_nu (ct : τ.Ct) (i : τ.Pa) (H : τ.G → τ.Z → ℝ≥0∞) :
    Ex (P.Dm ct.kc 1) (fun r => H (P.Abar r) ((P.γ ct i).z r)) =
      Ex (unif τ.G) fun w => ∑' ρ, nu P ct.kc ((P.γ ct i).g w) ρ * H w ρ := by
  have inv : (Fintype.card τ.G : ℝ≥0∞)⁻¹ * (Fintype.card τ.G : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel card_ne.1 card_ne.2
  unfold Ex
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine Eq.trans ?_ ((P.γ ct i).z.toEquiv.tsum_eq _)
  congr 1; funext r
  rw [tsum_eq_single (P.Abar r)]
  · simp only [unif, PMF.uniformOfFintype_apply, nu, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      P.γ_Abar, if_true, Dm_rot]
    rw [← mul_assoc, ← mul_assoc, inv, one_mul]
  · intro w hw
    simp only [nu, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, P.γ_Abar]
    rw [if_neg (fun e => hw ((P.γ ct i).g.injective e).symm)]; simp

lemma step_defer (hD : Defer P cD) {k : ℕ} (ih : Claim P 𝒜 cD k) {t : Sd τ} {μ : τ.Ct → τ.Z → ℝ≥0∞}
    (I : Inv P t) (hg : ∀ c, Good P cD t c (μ c)) {i : τ.Pa} {ct : τ.Ct}
    (hq : 𝒜.next t.b.view = .s2 i ct) (hc : t.b.can2 P i ct) (hl : ¬ t.b.lastB P i ct)
    (hlt : t.df.cnt ct + 1 < P.he ct) :
    S μ (U P 𝒜 (k + 1) t) ≤ cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 (k + 1) t := by
  obtain ⟨hH, nb, -, -, nd⟩ := I.unbound hc
  let tw : τ.G → Sd τ := fun w =>
    { t with b := t.b.bind2 P i ct (P.Trunc ct.kc w) 0, df := upd2 t.df ct i (some w) }
  have nF : ¬ Full P t.b ct := fun h => nb (h i hH)
  have nF' : ∀ w, ¬ Full P (tw w).b ct := fun w h => hl ((full_bind_self _ 0).1 h)
  have hd : vd P 𝒜 (k + 1) t = Ex (unif τ.G) fun w => vd P 𝒜 k (tw w) := by
    change Ex (stepd P 𝒜 t) (vd P 𝒜 k) = _
    simp only [stepd, hq, if_pos hc, draw2, if_neg hl, if_pos hlt, Ex_map]
    rfl
  calc S μ (U P 𝒜 (k + 1) t)
      ≤ S μ fun u => Ex (unif τ.G) fun w => ∑' ρ, nu P ct.kc ((P.γ ct i).g w) ρ *
          U P 𝒜 k (tw w) (Function.update u ct (u ct + ρ)) := by
        refine S_mono _ fun u _ => iSup_le fun o => iSup_le fun cn => iSup_le fun h => ?_
        rw [← split_nu ct i fun w ρ => U P 𝒜 k (tw w) (Function.update u ct (u ct + ρ)),
          step2_s2 𝒜 hq hc o cn k (fun _ => 0) fun r => upd2 t.df ct i (some (P.Abar r))]
        refine Ex_mono _ fun r _ => le_U 𝒜 (t := tw (P.Abar r)) ?_
        refine h.bind I hc 0 r rfl rfl rfl (fun c e => Function.update_of_ne e _ _) ?_
        rw [if_neg (nF' _)]; simp [P.γ_pr]
    _ = Ex (unif τ.G) fun w =>
          S (Function.update μ ct (conv (μ ct) (nu P ct.kc ((P.γ ct i).g w)))) (U P 𝒜 k (tw w)) := by
        rw [S_Ex]; congr 1; funext w
        conv_lhs => rw [← Function.update_eq_self ct μ]
        rw [S_split, S_split]
        congr 1; funext v; congr 1
        rw [tsum_conv]; simp only [update_glue, glue_self]
    _ ≤ Ex (unif τ.G) fun w => cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 k (tw w) := by
        refine Ex_mono _ fun w _ => ?_
        have hc' : ∀ c, c ≠ ct → _ := fun c e => (hg c).congr (t' := tw w) (full_bind _ _ c e)
          (by funext j; simp [tw, upd2_apply, e])
        have I' : Inv P (tw w) := I.bind hc _ 0 _ (fun c j e => by
          rw [upd2_apply, if_neg (by tauto)]) (Or.inr (by rw [cnt_upd _ _ _ _ nd]; exact hlt))
          (fun _ => ⟨by simp [upd2_apply], hlt⟩)
        refine (ih (tw w) _ I' fun c => ?_).trans (le_of_eq ?_)
        · by_cases e : c = ct
          · subst e; rw [Function.update_self]; exact good_defer hD I hc hl hlt (hg c) w _
          · rw [Function.update_of_ne e]; exact (hc' c e).1
        · have := sum_g (P := P) (t := t) (t' := tw w) ct fun c e => (hc' c e).2
          have g1 : g P t ct = t.df.cnt ct := if_neg nF
          have g2 : g P (tw w) ct = t.df.cnt ct + 1 := (if_neg (nF' w)).trans (cnt_upd _ _ _ _ nd)
          rw [g1, g2] at this
          congr 2; omega
    _ = _ := by rw [Ex_mul, hd]

lemma step_last (hD : Defer P cD) {k : ℕ} (ih : Claim P 𝒜 cD k) {t : Sd τ} {μ : τ.Ct → τ.Z → ℝ≥0∞}
    (I : Inv P t) (hg : ∀ c, Good P cD t c (μ c)) {i : τ.Pa} {ct : τ.Ct}
    (hq : 𝒜.next t.b.view = .s2 i ct) (hc : t.b.can2 P i ct) (hl : t.b.lastB P i ct) :
    S μ (U P 𝒜 (k + 1) t) ≤ cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 (k + 1) t := by
  obtain ⟨hH, nb, -, -, nd⟩ := I.unbound hc
  let tR : τ.Z → Sd τ := fun R =>
    { t with b := t.b.bind2 P i ct (P.whOf t.df ct i (P.Abar R)) ((P.γ ct i).z.symm R), df := t.df }
  have nF : ¬ Full P t.b ct := fun h => nb (h i hH)
  have F' : ∀ R, Full P (tR R).b ct := fun R => (full_bind_self _ _).2 hl
  have hcnt := I.cnt_last hc hl
  obtain ⟨m2, m3⟩ := (hg ct).2 nF
  have hd : vd P 𝒜 (k + 1) t = Ex (P.Dm ct.kc (P.he ct)) fun R => vd P 𝒜 k (tR R) := by
    change Ex (stepd P 𝒜 t) (vd P 𝒜 k) = _
    simp only [stepd, hq, if_pos hc, draw2, if_pos hl, Ex_map]
    rfl
  calc S μ (U P 𝒜 (k + 1) t)
      ≤ S μ fun u => Ex (P.Dm ct.kc 1) fun ρ => U P 𝒜 k (tR (u ct + ρ)) (Function.update u ct 0) := by
        refine S_mono _ fun u hu => iSup_le fun o => iSup_le fun cn => iSup_le fun h => ?_
        rw [← Ex_rot ct i, step2_s2 𝒜 hq hc o cn k
          (fun r => (P.γ ct i).z.symm (u ct + (P.γ ct i).z r)) fun _ => t.df]
        refine Ex_mono _ fun r _ => ?_
        have e : P.whOf t.df ct i (P.Abar (u ct + (P.γ ct i).z r)) = P.Trunc ct.kc (P.Abar r) := by
          simp [Par.whOf, m2 _ (hu ct), P.γ_Abar]
        rw [← e]
        refine le_U 𝒜 (t := tR (u ct + (P.γ ct i).z r)) ?_
        refine h.bind I hc _ r rfl rfl rfl (fun c e => Function.update_of_ne e _ _) ?_
        rw [if_pos (F' _), ← P.γ_pr, ← P.γ_pr]; simp
    _ ≤ cD ^ t.df.cnt ct * Ex (P.Dm ct.kc (P.he ct)) fun R =>
          S (Function.update μ ct δ0) (U P 𝒜 k (tR R)) := by
        rw [← S_Ex]
        conv_lhs => rw [← Function.update_eq_self ct μ]
        rw [S_split, S_split, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun v => ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [tsum_δ0 fun x => Ex (P.Dm ct.kc (P.he ct)) fun R => U P 𝒜 k (tR R) (glue ct x v)]
        simp only [update_glue, glue_self, Ex]
        rw [← tsum_conv (μ ct) (P.Dm ct.kc 1) fun y => U P 𝒜 k (tR y) (glue ct 0 v),
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun R => ?_
        rw [← mul_assoc, ← hcnt]
        exact mul_le_mul_left (m3 R) _
    _ ≤ cD ^ t.df.cnt ct * Ex (P.Dm ct.kc (P.he ct)) fun R =>
          cD ^ (∑ c, g P t c - t.df.cnt ct + k) * vd P 𝒜 k (tR R) := by
        refine mul_le_mul_right (Ex_mono _ fun R _ => ?_) _
        have hc' : ∀ c, c ≠ ct → _ := fun c e => (hg c).congr (t' := tR R) (full_bind _ _ c e) rfl
        have I' : Inv P (tR R) := I.bind hc _ _ _ (fun _ _ _ => rfl) (I.c1 ct) (fun h => by omega)
        have g2 : g P (tR R) ct = 0 := if_pos (F' R)
        refine (ih (tR R) _ I' fun c => ?_).trans (le_of_eq ?_)
        · by_cases e : c = ct
          · subst e; rw [Function.update_self]
            refine ⟨?_, fun h => absurd (F' R) h⟩
            have := tsum_δ0 (Z := τ.Z) fun _ => 1
            simp only [mul_one] at this
            rw [this, g2, pow_zero]
          · rw [Function.update_of_ne e]; exact (hc' c e).1
        · have := sum_g (P := P) (t := t) (t' := tR R) ct fun c e => (hc' c e).2
          have g1 : g P t ct = t.df.cnt ct := if_neg nF
          rw [g1, g2] at this
          congr 2; omega
    _ ≤ _ := by
        rw [Ex_mul, hd, ← mul_assoc, ← pow_add]
        refine mul_le_mul_left (pow_le_pow_right₀ hD.one_le ?_) _
        have g1 : g P t ct = t.df.cnt ct := if_neg nF
        have : g P t ct ≤ ∑ c, g P t c :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ct)
        omega

end Whiteout.General.Deferred
