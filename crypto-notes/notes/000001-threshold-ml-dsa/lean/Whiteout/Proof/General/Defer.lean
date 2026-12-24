import Whiteout.Proof.General.Defer.Step
/-! # Deferred nonces -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General
namespace Deferred
variable {τ : Ty} {P : Par τ} (𝒜 : Adv τ) {cD : ℝ≥0∞}

lemma claim_zero (_hD : Defer P cD) : Claim P 𝒜 cD 0 := fun t μ _ hg => by
  calc S μ (U P 𝒜 0 t) ≤ S μ fun _ => vd P 𝒜 0 t :=
        S_mono _ fun u _ => iSup_le fun o => iSup_le fun cn => iSup_le fun _ => le_rfl
    _ ≤ _ := by
        rw [S_const, add_zero, ← Finset.prod_pow_eq_pow_sum]
        exact mul_le_mul_left (Finset.prod_le_prod' fun c _ => (hg c).1) _

lemma opn_none {t : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn) {i : τ.Pa}
    {ct : τ.Ct} (e : t.b.opn i ct = none) : o i ct = none := by
  have := h.same i ct; rw [e] at this; simpa using this

lemma opn_some {t : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn) {i : τ.Pa}
    {ct : τ.Ct} {r : τ.Z} (e : t.b.opn i ct = some r) : ∃ r2, o i ct = some r2 := by
  have := h.same i ct; rw [e] at this; exact Option.isSome_iff_exists.1 this

lemma claim_succ (hD : Defer P cD) {k : ℕ} (ih : Claim P 𝒜 cD k) : Claim P 𝒜 cD (k + 1) := by
  intro t μ I hg
  have hv : ∀ o cn, (mk t o cn).b.view = t.b.view := fun _ _ => rfl
  have hH : ∀ o cn, (mk t o cn).H = t.H := fun _ _ => rfl
  have ho : ∀ o cn, (mk t o cn).b.opn = o := fun _ _ => rfl
  have bot : ∀ q r, stepd P 𝒜 t = PMF.pure { t with b := t.b.say q r } →
      (∀ u o cn, Rel P t u o cn →
        step2 P 𝒜 (mk t o cn) = PMF.pure (mk { t with b := t.b.say q r } o cn)) →
      S μ (U P 𝒜 (k + 1) t) ≤ cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 (k + 1) t := fun q r h1 h2 =>
    quiet 𝒜 hD ih I hg (PMF.pure (t.b.say q r)) (by rw [h1, PMF.pure_map])
      (fun u o cn h => by rw [h2 u o cn h, PMF.pure_map])
      (fun b hb => by rw [PMF.mem_support_pure_iff] at hb; subst hb; exact quiet_say _ _ _)
  rcases hq : 𝒜.next t.b.view with ⟨i, wh⟩ | p | ⟨i, kc⟩ | ⟨i, ct⟩ | ⟨i, ct, whs⟩ | ⟨i, ct⟩
  · refine quiet 𝒜 hD ih I hg (t.b.hcm i wh) (by simp only [stepd, hq]) (fun u o cn _ => ?_) fun b hb => ?_
    · have e : (mk t o cn).b.tc = t.b.tc := rfl
      have e' : (mk t o cn).b.seen = t.b.seen := rfl
      simp only [step2, hv, hq, Base.hcm, e, e']
      rcases t.b.tc (i, wh) with _ | cm
      · simp only [PMF.map_comp]; congr 1; funext cm
        simp only [Function.comp]; split_ifs <;> rfl
      · simp only [PMF.pure_map]; rfl
    · unfold Base.hcm at hb
      split at hb
      · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact quiet_say _ _ _
      · rw [PMF.mem_support_map_iff] at hb
        obtain ⟨cm, -, rfl⟩ := hb
        split_ifs
        · exact quiet_say _ _ _
        · exact ⟨rfl, rfl, Finset.subset_insert _ _, fun _ _ _ => rfl⟩
  · exact bot (.h p) (.ct (t.H p)) (by simp only [stepd, hq]) fun u o cn _ => by
      simp only [step2, hv, hq]; rfl
  · refine quiet 𝒜 hD ih I hg (t.b.s1 P i kc) (by simp only [stepd, hq]) (fun u o cn _ => ?_) fun b hb => ?_
    · have e' : (mk t o cn).b.seen = t.b.seen := rfl
      simp only [step2, hv, hq, Base.s1, e']
      split_ifs
      · simp only [PMF.pure_map]; rfl
      · simp only [PMF.map_comp]; congr 1; funext cm
        simp only [Function.comp]; split_ifs <;> rfl
    · unfold Base.s1 at hb
      split_ifs at hb
      · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact quiet_say _ _ _
      · rw [PMF.mem_support_map_iff] at hb
        obtain ⟨cm, -, rfl⟩ := hb
        split_ifs with e
        · exact quiet_say _ _ _
        · refine ⟨rfl, rfl, Finset.subset_insert _ _, fun j x hx => ?_⟩
          change upd2 t.b.fr i cm (some kc) j x = _
          rw [upd2_apply, if_neg (by rintro ⟨-, rfl⟩; exact e hx)]
  · by_cases hc : t.b.can2 P i ct
    · by_cases hl : t.b.lastB P i ct
      · exact step_last 𝒜 hD ih I hg hq hc hl
      by_cases hlt : t.df.cnt ct + 1 < P.he ct
      · exact step_defer 𝒜 hD ih I hg hq hc hl hlt
      obtain ⟨hHS, nb, -⟩ := I.unbound hc
      have hd : stepd P 𝒜 t = (P.Dm ct.kc 1).map fun r =>
          { t with b := t.b.bind2 P i ct (P.Trunc ct.kc (P.Abar r)) r, df := t.df } := by
        simp only [stepd, hq, if_pos hc, draw2, if_neg hl, if_neg hlt, PMF.map_comp]; rfl
      have nF' : ∀ wh r, ¬ Full P (t.b.bind2 P i ct wh r) ct := fun _ _ h => hl ((full_bind_self _ _).1 h)
      refine passive 𝒜 hD ih hg (fun u o cn h => ?_) fun t' ht => ?_
      · have := step2_s2 𝒜 hq hc o cn k (fun r => r) fun _ => t.df
        change Ex _ _ = _ at this
        change Ex (step2 P 𝒜 (mk t o cn)) (val _ _ k) ≤ _
        rw [this, hd, Ex_map]
        refine Ex_mono _ fun r _ => le_U 𝒜 (h.bind I hc r r rfl rfl rfl (fun _ _ => rfl) ?_)
        rw [if_neg (nF' _ _), add_comm]
      · rw [hd, PMF.mem_support_map_iff] at ht
        obtain ⟨r, -, rfl⟩ := ht
        refine ⟨I.bind hc _ _ _ (fun _ _ _ => rfl) (I.c1 ct) (fun h => absurd h hlt), fun c => ?_, rfl⟩
        by_cases e : c = ct
        · subst e; exact iff_of_false (nF' _ _) fun h => nb (h i hHS)
        · exact full_bind _ _ c e
    · exact bot (.s2 i ct) .bot (by simp only [stepd, hq, if_neg hc]) fun u o cn _ => by
        have hc' : ¬ (mk t o cn).b.can2 P i ct := hc
        simp only [step2, hv, hq, if_neg hc']; rfl
  · rcases hr : t.b.opn i ct with _ | r
    · exact bot (.s3 i ct whs) .bot (by simp only [stepd, hq, hr]) fun u o cn h => by
        simp only [step2, hv, hq, ho, opn_none h hr]; rfl
    by_cases hc : t.b.chk3 P ct whs
    swap
    · exact bot (.s3 i ct whs) .bot (by simp only [stepd, hq, hr, if_neg hc]) fun u o cn h => by
        obtain ⟨r2, e⟩ := opn_some h hr
        have hc' : ¬ (mk t o cn).b.chk3 P ct whs := hc
        simp only [step2, hv, hq, ho, e, if_neg hc']; rfl
    have hi : (t.b.opn i ct).isSome := by simp [hr]
    rcases hch : P.chosen ct t.b.view.1.1 (P.W ct whs)
      (fun j => t.H (P.pts t.b.view.1.1 ct (P.W ct whs) j)) with _ | c
    · have hd : stepd P 𝒜 t = PMF.pure { t with b := t.b.close P i ct whs none .bot } := by
        simp only [stepd, hq, hr, if_pos hc, hch]
      refine passive 𝒜 hD ih hg (fun u o cn h => ?_) fun t' ht => ?_
      · obtain ⟨r2, e⟩ := opn_some h hr
        have hc' : (mk t o cn).b.chk3 P ct whs := hc
        simp only [step2, hv, hq, ho, e, if_pos hc', hH, hch, hd, Ex_pure]
        exact le_U 𝒜 (t := { t with b := t.b.close P i ct whs none .bot }) (h.kill I hi rfl rfl rfl)
      · rw [hd, PMF.mem_support_pure_iff] at ht; subst ht
        exact ⟨I.close hi rfl (Or.inl rfl) rfl rfl rfl rfl, fun _ => Iff.rfl, rfl⟩
    · have hd : stepd P 𝒜 t = (t.a.answer P ct i (P.con t.sh ct i r c)).map fun v =>
          { t with b := t.b.close P i ct whs (some c) (.z v), a := t.a.put ct i (P.con t.sh ct i r c) v } := by
        simp only [stepd, hq, hr, if_pos hc, hch]
      refine passive 𝒜 hD ih hg (fun u o cn h => ?_) fun t' ht => ?_
      · obtain ⟨r2, e⟩ := opn_some h hr
        have hc' : (mk t o cn).b.chk3 P ct whs := hc
        have ha : (mk t o cn).a.answer P ct i (P.con (mk t o cn).sh ct i r2 c) = _ := h.answer_eq I hr e c
        simp only [step2, hv, hq, ho, e, if_pos hc', hH, hch, hd, Ex_map, ha]
        exact Ex_mono _ fun v _ => le_U 𝒜 (t := { t with
          b := t.b.close P i ct whs (some c) (.z v), a := t.a.put ct i (P.con t.sh ct i r c) v })
          (h.answer I hr e c v rfl rfl rfl)
      · rw [hd, PMF.mem_support_map_iff] at ht
        obtain ⟨v, -, rfl⟩ := ht
        exact ⟨I.close hi rfl (Or.inr ⟨v, rfl⟩) rfl rfl rfl rfl, fun _ => Iff.rfl, rfl⟩
  · rcases hr : t.b.opn i ct with _ | r
    · exact bot (.ex i ct) .bot (by simp only [stepd, hq, Base.ex, hr]) fun u o cn h => by
        simp only [step2, hv, hq, Base.ex, ho, opn_none h hr]; rfl
    have hi : (t.b.opn i ct).isSome := by simp [hr]
    let t1 : Sd τ := { t with b := { t.b.say (.ex i ct) .bot with
      opn := upd2 t.b.opn i ct none, led := upd2 t.b.led i ct (P.entryOf ct none) } }
    have hd : stepd P 𝒜 t = PMF.pure t1 := by simp only [stepd, hq, Base.ex, hr]; rfl
    refine passive 𝒜 hD ih hg (fun u o cn h => ?_) fun t' ht => ?_
    · obtain ⟨r2, e⟩ := opn_some h hr
      simp only [step2, hv, hq, Base.ex, ho, e, hd, Ex_pure]
      exact le_U 𝒜 (t := t1) (h.kill I hi rfl rfl rfl)
    · rw [hd, PMF.mem_support_pure_iff] at ht; subst ht
      exact ⟨I.close hi rfl (Or.inl rfl) rfl rfl rfl rfl, fun _ => Iff.rfl, rfl⟩

lemma claim (hD : Defer P cD) : ∀ k, Claim P 𝒜 cD k
  | 0 => claim_zero 𝒜 hD
  | k + 1 => claim_succ 𝒜 hD (claim hD k)

end Deferred
open Whiteout.General.Deferred

theorem hop2d {τ : Ty} (P : Par τ) (𝒜 : Adv τ) : Hop2d P 𝒜 := by
  intro cD hD n
  have e2 := run_val (step2 P 𝒜) (fun s => if Win P 𝒜 s.b.view then 1 else 0) (init2 P) n 0
  have ed := run_val (stepd P 𝒜) (fun s => if Win P 𝒜 s.b.view then 1 else 0) (initd P) n 0
  rw [win2, wind, Pr_eq, Pr_eq]
  refine e2.trans_le (le_of_le_of_eq ?_ (congrArg _ ed.symm))
  simp only [init2, initd, Ex_bind, Ex_map, add_zero, ← Ex_mul]
  refine Ex_mono _ fun ks _ => Ex_mono _ fun H _ => ?_
  let t : Sd τ := ⟨Base.start (P.pub ks), Ans.start, fun _ _ => none, ks.2, H⟩
  have c0 : ∀ c, t.df.cnt c = 0 := fun c => by simp [t, Dfr.cnt]
  have g0 : ∀ c, g P t c = 0 := fun c => by simp [g, c0]
  have I : Inv P t := ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => by simp [t, Base.start] at h,
    fun _ _ h => by simp [t, Ans.start] at h, fun _ _ h => by simp [t] at h, fun c => Or.inl (c0 c),
    fun _ _ _ h => h.elim⟩
  have h := claim 𝒜 hD n t (fun _ => δ0) I fun c => ⟨?_, fun _ => ⟨fun x hx => ?_, fun R => ?_⟩⟩
  · rw [S_δ0] at h
    simp only [g0, Finset.sum_const_zero, zero_add] at h
    refine le_trans (le_U 𝒜 (t := t) (o := t.b.opn) (cn := t.a.con) ⟨fun _ _ => rfl, fun c => ?_⟩) h
    right; simp
  · have := tsum_δ0 (Z := τ.Z) fun _ => 1
    simp only [mul_one] at this
    rw [this, g0, pow_zero]
  · have : x = 0 := by by_contra e; simp [δ0, e] at hx
    simp [this, t, Par.dsum]
  · rw [c0, conv, tsum_δ0 fun x => P.Dm c.kc 1 (R - x)]; simp

end Whiteout.General
