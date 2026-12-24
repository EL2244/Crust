import Whiteout.Proof.General.Games
/-! # The spectral tail -/

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Tail
variable {τ : Ty} {P : Par τ} (𝒜 : Adv τ)

lemma upd2_apply {A B X : Type} (f : A → B → X) (a : A) (b : B) (x : X) (a' : A) (b' : B) :
    upd2 f a b x a' b' = if a' = a ∧ b' = b then x else f a' b' := by
  unfold upd2
  by_cases h : a' = a
  · subst h
    by_cases h' : b' = b
    · subst h'; simp
    · simp [h']
  · simp [h]
def Spent (b : Base τ) (j : τ.Pa) (ct : τ.Ct) : Prop := b.fr j (ct.2.2 j) = none ∧ ct.2.2 j ∈ b.seen

structure Mono (b b' : Base τ) : Prop where
  spent : ∀ j ct, Spent b j ct → Spent b' j ct
  opn : ∀ j ct, (b'.opn j ct).isSome → (b.opn j ct).isSome ∨ Spent b' j ct

lemma mono_say (b : Base τ) (q : Qry τ) (r : Rsp τ) : Mono b (b.say q r) :=
  ⟨fun _ _ h => h, fun _ _ h => Or.inl h⟩

lemma mono_hcm {b b' : Base τ} {i : τ.Pa} {wh : τ.Wh} (h : b' ∈ (b.hcm i wh).support) : Mono b b' := by
  unfold Base.hcm at h
  split at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; exact mono_say _ _ _
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨cm, -, rfl⟩ := h
    split_ifs
    · exact mono_say _ _ _
    · exact ⟨fun j ct h => ⟨h.1, Finset.mem_insert_of_mem h.2⟩, fun _ _ h => Or.inl h⟩

lemma mono_s1 {b b' : Base τ} {i : τ.Pa} {kc : τ.Kc} (h : b' ∈ (b.s1 P i kc).support) : Mono b b' := by
  unfold Base.s1 at h
  split_ifs at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; exact mono_say _ _ _
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨cm, -, rfl⟩ := h
    split_ifs with hs
    · exact mono_say _ _ _
    · refine ⟨fun j ct h => ⟨?_, Finset.mem_insert_of_mem h.2⟩, fun _ _ h => Or.inl h⟩
      show upd2 b.fr i cm (some kc) j (ct.2.2 j) = none
      rw [upd2_apply, if_neg fun e : j = i ∧ ct.2.2 j = cm => hs (e.2 ▸ h.2)]
      exact h.1

lemma spent_self {b : Base τ} {i : τ.Pa} {ct : τ.Ct} (wh : τ.Wh) (r : τ.Z) (hi : i ∈ ct.2.1) :
    Spent (b.bind2 P i ct wh r) i ct := by
  refine ⟨?_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  show upd2 b.fr i (ct.2.2 i) none i (ct.2.2 i) = none
  simp [upd2_apply]

lemma mono_bind2 {b : Base τ} {i : τ.Pa} {ct : τ.Ct} (wh : τ.Wh) (r : τ.Z) (hi : i ∈ ct.2.1) :
    Mono b (b.bind2 P i ct wh r) := by
  refine ⟨fun j ct' h => ⟨?_, Finset.mem_union_left _ h.2⟩, fun j ct' h => ?_⟩
  · show upd2 b.fr i (ct.2.2 i) none j (ct'.2.2 j) = none
    rw [upd2_apply]
    split_ifs
    · rfl
    · exact h.1
  · by_cases e : j = i ∧ ct' = ct
    · obtain ⟨rfl, rfl⟩ := e
      exact Or.inr (spent_self wh r hi)
    · left; simpa [Base.bind2, Base.say, upd2_apply, e] using h

lemma mono_shut {b b' : Base τ} {i : τ.Pa} {ct : τ.Ct} (h1 : b'.fr = b.fr) (h2 : b'.seen = b.seen)
    (h3 : b'.opn = upd2 b.opn i ct none) : Mono b b' := by
  refine ⟨fun j ct' h => by unfold Spent at h ⊢; rw [h1, h2]; exact h, fun j ct' h => Or.inl ?_⟩
  rw [h3, upd2_apply] at h
  split_ifs at h
  · simp at h
  · exact h

lemma mono_close (b : Base τ) (i : τ.Pa) (ct : τ.Ct) (whs : τ.Pa → τ.Wh) (c : Option τ.Ch) (r : Rsp τ) :
    Mono b (b.close P i ct whs c r) := mono_shut (i := i) (ct := ct) rfl rfl rfl

lemma mono_ex (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : Mono b (b.ex P i ct) := by
  unfold Base.ex
  split
  · exact mono_say _ _ _
  · exact mono_shut (i := i) (ct := ct) rfl rfl rfl

structure Calm (y y' : Y4 τ) : Prop where
  mono : Mono y.b y'.b
  opened : y'.opened = y.opened
  rcd : y'.rcd = y.rcd
lemma calm_refl (y : Y4 τ) : Calm y y := ⟨⟨fun _ _ h => h, fun _ _ h => Or.inl h⟩, rfl, rfl⟩

lemma calm_plain {y y' : Y4 τ} {g : τ.Pt → τ.CT} (h : y' ∈ (y.plain P 𝒜 g).support) : Calm y y' := by
  unfold Y4.plain at h
  cases hq : 𝒜.next y.b.view with
  | hcm i wh =>
    simp only [hq, PMF.support_map, Set.mem_image] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨mono_hcm hb, rfl, rfl⟩
  | h p =>
    simp only [hq, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨mono_say _ _ _, rfl, rfl⟩
  | s1 i kc =>
    simp only [hq, PMF.support_map, Set.mem_image] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨mono_s1 hb, rfl, rfl⟩
  | s2 i ct =>
    simp only [hq] at h
    split_ifs at h with hc
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨r, -, rfl⟩ := h
      exact ⟨mono_bind2 _ _ hc.2.2.1, rfl, rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨mono_say _ _ _, rfl, rfl⟩
  | s3 i ct whs =>
    simp only [hq] at h
    split at h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨mono_say _ _ _, rfl, rfl⟩
    · by_cases hc : y.b.chk3 P ct whs
      · rw [if_pos hc] at h
        split at h
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
          subst h
          exact ⟨mono_close _ _ _ _ _ _, rfl, rfl⟩
        · simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨v, -, rfl⟩ := h
          exact ⟨mono_close _ _ _ _ _ _, rfl, rfl⟩
      · rw [if_neg hc] at h
        simp only [PMF.support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨mono_say _ _ _, rfl, rfl⟩
  | ex i ct =>
    simp only [hq, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨mono_ex _ _ _, rfl, rfl⟩

lemma calm_plainX {x x' : X4 τ} (h : x' ∈ (plainX P 𝒜 x).support) : Calm x.1 x'.1 := by
  simp only [plainX, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
  obtain ⟨t', -, y', hy, rfl⟩ := h
  exact calm_plain 𝒜 hy

lemma calm_reveal (y : Y4 τ) (z : τ.Z) : Calm y (y.afterReveal P 𝒜 z) := by
  unfold Y4.afterReveal
  split
  · split
    · exact ⟨mono_close _ _ _ _ _ _, rfl, rfl⟩
    · exact calm_refl _
  · exact calm_refl _

lemma calm_withdraw (y : Y4 τ) : Calm y (y.afterWithdraw P 𝒜) := by
  unfold Y4.afterWithdraw
  split
  · exact ⟨mono_ex _ _ _, rfl, rfl⟩
  · exact calm_refl _

structure Inv (P : Par τ) (y : Y4 τ) : Prop where
  opn : ∀ j ct, (y.b.opn j ct).isSome → Spent y.b j ct
  opened : ∀ ct, y.opened ct → ∀ j ∈ P.HS ct, Spent y.b j ct

lemma Inv.calm {y y' : Y4 τ} (I : Inv P y) (C : Calm y y') : Inv P y' :=
  ⟨fun j ct h => (C.mono.opn j ct h).elim (fun h => C.mono.spent _ _ (I.opn j ct h)) id,
    fun ct h j hj => C.mono.spent _ _ (I.opened ct (C.opened ▸ h) j hj)⟩

lemma Inv.not_opened {y : Y4 τ} (I : Inv P y) {i : τ.Pa} {ct : τ.Ct} (h : y.b.can2 P i ct) :
    ¬ y.opened ct := fun ho => by
  have := (I.opened ct ho i (Finset.mem_sdiff.2 ⟨h.2.2.1, h.2.1⟩)).1
  rw [h.1] at this
  simp at this

lemma Inv.open {y : Y4 τ} (I : Inv P y) {i : τ.Pa} {ct : τ.Ct} (h : y.b.can2 P i ct)
    (hl : y.b.liveLast P i ct) (c : Option τ.Ch) (cts : Fin τ.K2 → τ.CT) (om : τ.G) :
    Inv P (y.afterOpen P i ct c cts om) := by
  have M : Mono y.b (y.afterOpen P i ct c cts om).b := mono_bind2 _ _ h.2.2.1
  refine ⟨fun j ct' hj => (M.opn j ct' hj).elim (fun h => M.spent _ _ (I.opn j ct' h)) id,
    fun ct' ho j hj => ?_⟩
  by_cases e : ct' = ct
  · subst e
    by_cases e' : j = i
    · subst e'; exact spent_self _ _ h.2.2.1
    · exact M.spent _ _ (I.opn j ct' (hl.1 j hj e'))
  · exact M.spent _ _ (I.opened ct' (by simpa [Y4.afterOpen, e] using ho) j hj)

lemma op_one {y : Y4 τ} {i : τ.Pa} {ct : τ.Ct} (ha : y.addr 𝒜 = some (i, ct)) (hop : y.op P 𝒜 = 1) :
    y.b.can2 P i ct ∧ y.b.liveLast P i ct := by
  unfold Y4.addr at ha
  unfold Y4.op at hop
  cases hq : 𝒜.next y.b.view <;> simp only [hq] at ha hop
  all_goals first | (exact absurd hop (by decide)) | skip
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
    by_contra e
    rw [if_neg e] at hop
    exact absurd hop (by decide)
  · split_ifs at hop <;> exact absurd hop (by decide)
  · split_ifs at hop <;> exact absurd hop (by decide)

lemma inv_start (p : Pub τ) : Inv P (Y4.start p) :=
  ⟨fun j ct h => by simp [Y4.start, Base.start] at h, fun _ h => h.elim⟩

end Whiteout.General.Tail
end

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Tail
noncomputable def Ex {S : Type} (p : PMF S) (f : S → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

variable {S T : Type}

lemma Pr_bind (p : PMF T) (g : T → PMF S) (E : S → Prop) :
    Pr (p.bind g) E = Ex p fun a => Pr (g a) E := by
  unfold Pr Ex; exact PMF.toOuterMeasure_bind_apply _ _ _

lemma Pr_le_one (p : PMF S) (E : S → Prop) : Pr p E ≤ 1 := by
  unfold Pr
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a

lemma Ex_const (p : PMF S) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  unfold Ex; rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

lemma Ex_mono {p : PMF S} {f g : S → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : Ex p f ≤ Ex p g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ha) _

lemma Ex_add (p : PMF S) (f g : S → ℝ≥0∞) : Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  unfold Ex; simp only [mul_add]; exact ENNReal.tsum_add

lemma Ex_bind (p : PMF T) (g : T → PMF S) (f : S → ℝ≥0∞) :
    Ex (p.bind g) f = Ex p fun a => Ex (g a) f := by
  unfold Ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

lemma Ex_pure (a : S) (f : S → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]
  simp

lemma Ex_map (p : PMF T) (g : T → S) (f : S → ℝ≥0∞) : Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [← PMF.bind_pure_comp, Ex_bind]
  simp only [Function.comp, Ex_pure]

lemma Ex_le_add {p : PMF S} {f g : S → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a + c) :
    Ex p f ≤ Ex p g + c := by
  refine (Ex_mono h).trans ?_
  rw [Ex_add, Ex_const]

lemma run_bind (st : S → PMF S) (p : PMF T) (g : T → PMF S) (n : ℕ) :
    run st (p.bind g) n = p.bind fun a => run st (g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, PMF.bind_bind]

lemma run_init (st : S → PMF S) (p : PMF S) (n : ℕ) :
    run st p n = p.bind fun a => run st (PMF.pure a) n := by
  rw [← run_bind, PMF.bind_pure]

lemma run_succ (st : S → PMF S) (a : S) (n : ℕ) :
    run st (PMF.pure a) (n + 1) = (st a).bind fun b => run st (PMF.pure b) n := by
  rw [← run_init]
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run, ih]; rfl

theorem stopped (st1 st2 : S → PMF S) (I : S → Prop) (Φ : S → ℝ≥0∞)
    (H : ∀ s, I s → ∀ f1 f2 : S → ℝ≥0∞, (∀ x, f1 x ≤ 1) → (∀ x, I x → f1 x ≤ f2 x + Φ x) →
      Ex (st1 s) f1 ≤ Ex (st2 s) f2 + Φ s) (E : S → Prop) (n : ℕ) :
    ∀ s, I s → Pr (run st1 (PMF.pure s) n) E ≤ Pr (run st2 (PMF.pure s) n) E + Φ s := by
  induction n with
  | zero => exact fun s _ => le_self_add
  | succ n ih =>
    intro s hs
    rw [run_succ, run_succ, Pr_bind, Pr_bind]
    exact H s hs _ _ (fun _ => Pr_le_one _ _) ih

lemma Ex_unif {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ≥0∞) :
    Ex (unif X) f = (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  unfold Ex unif
  rw [tsum_fintype, Finset.mul_sum]
  simp [PMF.uniformOfFintype_apply]

lemma Ex_coord {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X] (k : K)
    (f : X → ℝ≥0∞) : Ex (unif (K → X)) (fun g => f (g k)) = (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  rw [Ex_unif]
  have e := Equiv.funSplitAt k X
  have h1 : ∑ g : K → X, f (g k) = ∑ p : X × ({j // j ≠ k} → X), f p.1 :=
    Fintype.sum_equiv (Equiv.funSplitAt k X) _ _ fun g => rfl
  have h2 : (Fintype.card (K → X) : ℝ≥0∞) =
      Fintype.card X * Fintype.card ({j // j ≠ k} → X) := by
    rw [Fintype.card_congr (Equiv.funSplitAt k X), Fintype.card_prod, Nat.cast_mul]
  have n0 : (Fintype.card ({j // j ≠ k} → X) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have x0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [ENNReal.mul_inv (Or.inl x0) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc,
    ← mul_assoc _ (Fintype.card ({j // j ≠ k} → X) : ℝ≥0∞),
    ENNReal.inv_mul_cancel n0 (ENNReal.natCast_ne_top _), one_mul]

end Whiteout.General.Tail
end

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Tail
variable {τ : Ty} {P : Par τ} (𝒜 : Adv τ) (L : Led P)

noncomputable def Phi (y : Y4 τ) : ℝ≥0∞ :=
  ∑ j, ENNReal.ofReal (Real.exp (L.x / L.wF * (L.flatA y j - L.flatN y - L.slack)))

variable {L}

lemma Phi_calm {y y' : Y4 τ} (C : Calm y y') : Phi L y' = Phi L y := by
  unfold Phi Led.flatA Led.flatN; rw [C.opened, C.rcd]

lemma sum_split (f g : τ.Ct → ℝ) (ct : τ.Ct) (v : ℝ) (h0 : g ct = 0) (h1 : f ct = v)
    (h : ∀ c, c ≠ ct → f c = g c) : ∑ c, f c = ∑ c, g c + v := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ ct), ← Finset.add_sum_erase _ g (Finset.mem_univ ct),
    Finset.sum_congr rfl fun c hc => h c (Finset.mem_erase.1 hc).1, h0, h1]
  ring

lemma flatA_open {y : Y4 τ} {ct : τ.Ct} (h : ¬ y.opened ct) (i : τ.Pa) (c : Option τ.Ch)
    (cts : Fin τ.K2 → τ.CT) (om : τ.G) (j : L.Slot) :
    L.flatA (y.afterOpen P i ct c cts om) j =
      L.flatA y j + if P.isSel ct then 0 else L.wgt ct * L.specO c j := by
  refine sum_split _ _ ct _ (by simp [h]) ?_ fun c' hc => by simp [Y4.afterOpen, hc]
  by_cases hs : P.isSel ct <;> simp [Y4.afterOpen, hs]

lemma flatN_open {y : Y4 τ} {ct : τ.Ct} (h : ¬ y.opened ct) (i : τ.Pa) (c : Option τ.Ch)
    (cts : Fin τ.K2 → τ.CT) (om : τ.G) :
    L.flatN (y.afterOpen P i ct c cts om) =
      L.flatN y + if P.isSel ct then 0 else L.wgt ct * L.FL := by
  refine sum_split _ _ ct _ (by simp [h]) ?_ fun c' hc => by simp [Y4.afterOpen, hc]
  by_cases hs : P.isSel ct <;> simp [Y4.afterOpen, hs]

lemma mgf_weight (S : L.Sound) (M : L.Mgf) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ L.wF) (j : L.Slot) :
    ∑ ct : τ.CT, Real.exp (L.x / L.wF * (w * (L.spec (P.SIB ct) j - L.FL))) ≤ Fintype.card τ.CT := by
  have hw := S.wF_pos
  have t0 : 0 ≤ w / L.wF := div_nonneg h0 hw.le
  have t1 : 0 ≤ 1 - w / L.wF := sub_nonneg.2 ((div_le_one hw).2 h1)
  have step : ∀ u : ℝ, Real.exp (L.x / L.wF * (w * u)) ≤ w / L.wF * Real.exp (L.x * u) + (1 - w / L.wF) := by
    intro u
    have := convexOn_exp.2 (Set.mem_univ (L.x * u)) (Set.mem_univ 0) t0 t1 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
    have e : L.x / L.wF * (w * u) = w / L.wF * (L.x * u) := by ring
    rw [e]; exact this
  refine (Finset.sum_le_sum fun ct _ => step _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left (M j) t0
  nlinarith

lemma wgt_nonneg (S : L.Sound) (ct : τ.Ct) : 0 ≤ L.wgt ct :=
  div_nonneg (S.dil_pos _).le (Nat.cast_nonneg _)

lemma Phi_flat {y : Y4 τ} {ct : τ.Ct} (h : ¬ y.opened ct) (hs : ¬ P.isSel ct) (i : τ.Pa) (c : τ.Ch)
    (cts : Fin τ.K2 → τ.CT) (om : τ.G) :
    Phi L (y.afterOpen P i ct (some c) cts om) = ∑ j, ENNReal.ofReal (Real.exp (L.x / L.wF *
      (L.flatA y j + L.wgt ct * L.spec c j - (L.flatN y + L.wgt ct * L.FL) - L.slack))) := by
  unfold Phi
  simp only [flatA_open h, flatN_open h, if_neg hs, Led.specO]

lemma one_le_Phi (S : L.Sound) {y : Y4 τ} {ct : τ.Ct} (h : ¬ y.opened ct) (hs : ¬ P.isSel ct) (i : τ.Pa)
    {c : τ.Ch} (hf : ¬ L.fit y ct c) (cts : Fin τ.K2 → τ.CT) (om : τ.G) :
    1 ≤ Phi L (y.afterOpen P i ct (some c) cts om) := by
  rw [Phi_flat h hs]
  unfold Led.fit at hf
  push Not at hf
  obtain ⟨j, hj⟩ := hf
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (Real.exp (L.x / L.wF *
      (L.flatA y j + L.wgt ct * L.spec c j - (L.flatN y + L.wgt ct * L.FL) - L.slack))))
      (fun _ _ => bot_le) (Finset.mem_univ j))
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  exact mul_nonneg (div_pos S.x_pos S.wF_pos).le (by linarith)

lemma avg_Phi (S : L.Sound) (M : L.Mgf) (y : Y4 τ) {ct : τ.Ct} (hw : L.wgt ct ≤ L.wF) :
    (Fintype.card τ.CT : ℝ≥0∞)⁻¹ * ∑ a : τ.CT, ∑ j, ENNReal.ofReal (Real.exp (L.x / L.wF *
      (L.flatA y j + L.wgt ct * L.spec (P.SIB a) j - (L.flatN y + L.wgt ct * L.FL) - L.slack)))
      ≤ Phi L y := by
  have n0 : (Fintype.card τ.CT : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_comm, Finset.mul_sum, Phi]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have e : ∀ a : τ.CT, Real.exp (L.x / L.wF *
      (L.flatA y j + L.wgt ct * L.spec (P.SIB a) j - (L.flatN y + L.wgt ct * L.FL) - L.slack)) =
      Real.exp (L.x / L.wF * (L.flatA y j - L.flatN y - L.slack)) *
        Real.exp (L.x / L.wF * (L.wgt ct * (L.spec (P.SIB a) j - L.FL))) := fun a => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [e, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (mgf_weight S M (wgt_nonneg S ct) hw j)
    (Real.exp_pos (L.x / L.wF * (L.flatA y j - L.flatN y - L.slack))).le
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast, mul_comm _ (Fintype.card τ.CT : ℝ≥0∞),
    ← mul_assoc, ENNReal.inv_mul_cancel n0 (ENNReal.natCast_ne_top _), one_mul]

lemma step_le (S : L.Sound) (M : L.Mgf) (s : τ.Z) (p : X4 τ × (τ.Ct → τ.Z)) (I : Inv P p.1.1)
    (f1 f2 : X4 τ × (τ.Ct → τ.Z) → ℝ≥0∞) (h1 : ∀ x, f1 x ≤ 1)
    (h2 : ∀ x, Inv P x.1.1 → f1 x ≤ f2 x + Phi L x.1.1) :
    Ex (step4 P 𝒜 (fun _ _ _ => True) s p) f1 ≤ Ex (step4 P 𝒜 L.fit s p) f2 + Phi L p.1.1 := by
  have calm : ∀ x : X4 τ × (τ.Ct → τ.Z), Calm p.1.1 x.1.1 → f1 x ≤ f2 x + Phi L p.1.1 := fun x C => by
    rw [← Phi_calm C]; exact h2 x (I.calm C)
  have plain : Ex ((plainX P 𝒜 p.1).map fun x => (x, p.2)) f1 ≤
      Ex ((plainX P 𝒜 p.1).map fun x => (x, p.2)) f2 + Phi L p.1.1 := by
    refine Ex_le_add fun a ha => ?_
    simp only [PMF.support_map, Set.mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact calm _ (calm_plainX 𝒜 hx)
  unfold step4
  simp only
  split
  · exact plain
  · rename_i i ct ha
    split_ifs with o1 o2 o3
    · obtain ⟨hc, hl⟩ := op_one 𝒜 ha o1
      have hno := I.not_opened hc
      simp only [Ex_bind, Ex_map]
      by_cases hs : P.isSel ct
      · refine Ex_le_add fun cts _ => Ex_le_add fun R _ => ?_
        have e : ∀ J, p.1.1.chal P (fun _ _ _ => True) ct J cts = p.1.1.chal P L.fit ct J cts :=
          fun J => by simp [Y4.chal, hs]
        rw [e]
        refine (h2 _ (I.open hc hl _ _ _)).trans (le_of_eq ?_)
        congr 1
        unfold Phi
        simp only [flatA_open hno, flatN_open hno, if_pos hs, add_zero]
      · obtain ⟨j0, hj0⟩ := P.pick_flat ct hs
        have pk : ∀ cts om, p.1.1.pick P i ct cts om = some j0 := fun cts om => hj0 _ _ _
        set g : τ.CT → ℝ≥0∞ := fun a => ∑ j, ENNReal.ofReal (Real.exp (L.x / L.wF *
          (L.flatA p.1.1 j + L.wgt ct * L.spec (P.SIB a) j - (L.flatN p.1.1 + L.wgt ct * L.FL)
            - L.slack))) with hg
        have fin : Ex (unif (Fin τ.K2 → τ.CT)) (fun cts => g (cts j0)) ≤ Phi L p.1.1 := by
          rw [Ex_coord]
          exact avg_Phi S M _ (S.wF_ge ct hc.2.2.2.1 hs)
        refine le_trans ?_ (add_le_add le_rfl fin)
        rw [← Ex_add]
        refine Ex_mono fun cts _ => Ex_le_add fun R _ => ?_
        have e1 : p.1.1.chal P (fun _ _ _ => True) ct (some j0) cts = some (P.SIB (cts j0)) := by
          simp [Y4.chal]
        have eP := Phi_flat (L := L) hno hs i (P.SIB (cts j0)) cts (P.Abar R)
        simp only [pk, e1]
        by_cases hf : L.fit p.1.1 ct (P.SIB (cts j0))
        · have e2 : p.1.1.chal P L.fit ct (some j0) cts = some (P.SIB (cts j0)) := by
            simp [Y4.chal, hf]
          rw [e2]
          refine (h2 _ (I.open hc hl _ _ _)).trans (le_of_eq ?_)
          congr 1
        · refine (h1 _).trans (le_trans ?_ le_add_self)
          exact (one_le_Phi S hno hs i hf cts (P.Abar R)).trans (le_of_eq eP)
    · rw [Ex_pure, Ex_pure]; exact calm _ (calm_reveal 𝒜 _ _)
    · rw [Ex_pure, Ex_pure]; exact calm _ (calm_withdraw 𝒜 _)
    · exact plain

lemma Phi_start (p : Pub τ) : Phi L (Y4.start p) = L.epsSpec := by
  unfold Phi Led.epsSpec
  simp only [Led.flatA, Led.flatN, Y4.start, false_and, if_false, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 3
  ring

theorem hop4F (P : Par τ) (𝒜 : Adv τ) (L : Led P) : Hop4F P 𝒜 L := fun S M n => by
  unfold win4
  rw [Pr_bind, Pr_bind]
  refine Ex_le_add fun s _ => ?_
  unfold run4
  rw [run_init, run_init (step4 P 𝒜 L.fit s), Pr_bind, Pr_bind]
  refine Ex_le_add fun p hp => ?_
  simp only [startX, PMF.support_map, Set.mem_image] at hp
  obtain ⟨x, ⟨sc, -, rfl⟩, rfl⟩ := hp
  have := stopped (step4 P 𝒜 (fun _ _ _ => True) s) (step4 P 𝒜 L.fit s) (fun p => Inv P p.1.1)
    (fun p => Phi L p.1.1) (fun p I f1 f2 => step_le 𝒜 S M s p I f1 f2)
    (fun p => Win P 𝒜 p.1.1.b.view) n
    ((Y4.start (P.Abar s, fun i => if i ∈ P.C then sc i else 0), fun _ => none), fun _ => 0)
    (inv_start _)
  rwa [Phi_start] at this

end Whiteout.General.Tail
end
