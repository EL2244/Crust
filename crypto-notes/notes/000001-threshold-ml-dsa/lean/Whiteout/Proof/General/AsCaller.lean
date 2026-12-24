import Whiteout.Proof.General.FreshPoint
import Whiteout.Proof.General.Reductions
/-! # The last game is a caller of the real machine -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.AsCaller
open AdaptiveHints.Proof
noncomputable def Ex {A : Type} (p : PMF A) (f : A → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

lemma lint {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] (p : PMF A)
    (f : A → ℝ≥0∞) : ∫⁻ a, f a ∂p.toMeasure = Ex p f := by
  rw [lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

lemma Ex_bind {A B : Type} (p : PMF A) (q : A → PMF B) (f : B → ℝ≥0∞) :
    Ex (p.bind q) f = Ex p fun a => Ex (q a) f := by
  unfold Ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

lemma Ex_pure {A : Type} (a : A) (f : A → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]
  simp

lemma Ex_map {A B : Type} (p : PMF A) (g : A → B) (f : B → ℝ≥0∞) :
    Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [← PMF.bind_pure_comp, Ex_bind]
  simp only [Function.comp, Ex_pure]

lemma Ex_congr {A : Type} (p : PMF A) {f g : A → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = g a) :
    Ex p f = Ex p g := by
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
lemma Ex_one {A : Type} (p : PMF A) : Ex p (fun _ => 1) = 1 := by simp [Ex]

lemma Ex_unif {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ≥0∞) :
    Ex (unif A) f = (Fintype.card A : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  unfold Ex unif
  rw [tsum_fintype, Finset.mul_sum]
  simp only [PMF.uniformOfFintype_apply]

lemma Ex_pick {J B Z : Type} [Fintype J] [Nonempty J] [Fintype B] [Nonempty B] (q : PMF Z)
    (pk : B → Z → J) (g : J × B → Z → ℝ≥0∞) :
    Ex (unif (J × B)) (fun a => Ex q fun R => (if pk a.2 R = a.1 then 1 else 0) * g a R) =
      (Fintype.card J : ℝ≥0∞)⁻¹ * Ex (unif B) fun b => Ex q fun R => g (pk b R, b) R := by
  rw [Ex_unif, Ex_unif, Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Ex
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun R => ?_
  rw [← Finset.mul_sum, Finset.sum_eq_single (pk b R)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ}

lemma item_law (H : Hyp P L w) (s : τ.Z) (r : Rec τ) (hr : P.okCt r.2.2) (f : τ.Z → ℝ≥0∞) :
    ∫⁻ z, f z ∂((items H).real (intE s) r) =
      Ex (P.Dm r.2.2.kc (P.he r.2.2)) fun R => f (P.CzO r.1 *ᵥ s + R) := by
  have e : (mv ((P.CzO r.1).map (Int.cast : ℤ → ℝ)) (intE s)).ofLp =
      fun i => (0 : τ.κ → ℝ) i + ((P.CzO r.1 *ᵥ s) i : ℝ) := by
    funext i
    simp [intE, Matrix.mulVec, dotProduct]
  have e2 : w.sR P r.2.2 = fun i => √(P.he r.2.2 : ℝ) * w.sb r.2.2.kc i := by
    funext i; simp [Wid.sR, hr]
  change ∫⁻ z, f z ∂(D (w.sR P r.2.2) (mv ((P.CzO r.1).map (Int.cast : ℤ → ℝ)) (intE s)).ofLp) = _
  rw [e, D_add_int, lintegral_map (measurable_of_countable _) (measurable_of_countable _), e2,
    ← H.Dm_eq _ _ (H.wgt_pos hr).1, lint]
  simp only [add_comm]

omit [Nonempty τ.Salt] in
lemma om_eq (s R : τ.Z) (c : Option τ.Ch) (ct : τ.Ct) :
    P.Abar (P.CzO c *ᵥ s + R) - P.cGO (c, P.Abar s, ct) = P.Abar R := by
  cases c with
  | none => simp [Par.CzO, Par.cGO]
  | some c => simp [Par.CzO, Par.cGO, P.Abar_C]

lemma slot_eq {y : Y4 τ} {i : τ.Pa} {ct : τ.Ct} (ha : y.addr 𝒜 = some (i, ct)) :
    y.slot P 𝒜 = ct := by simp [Y4.slot, ha]

lemma try_aux (H : Hyp P L w) (s : τ.Z) (x : X4 τ) (ht : x.1.b.view.1.1 = P.Abar s)
    {i : τ.Pa} {ct : τ.Ct} (ha : x.1.addr 𝒜 = some (i, ct)) (hok : P.okCt ct)
    (g : Aux τ × τ.Z → ℝ≥0∞) :
    ∫⁻ y, ((call 𝒜 L).wZ (layout H)).w (x, y) * g y
        ∂((call 𝒜 L).tryZ ((items H).real (intE s)) x) =
      Ex (auxLaw P 𝒜 x.1) fun a => Ex (P.Dm ct.kc (P.he ct)) fun R =>
        (if ¬ P.isSel ct ∨ x.1.pick P i ct a.2 (P.Abar R) = a.1 then 1 else 0) *
          g (a, P.CzO (x.1.chal P L.fit ct a.1 a.2) *ᵥ s + R) := by
  have := (call 𝒜 L).markov_mu
  have hs := slot_eq (P := P) 𝒜 ha
  rw [Call.tryZ, Kernel.lintegral_compProd _ _ _ (measurable_of_countable _)]
  change ∫⁻ a, _ ∂(auxLaw P 𝒜 x.1).toMeasure = _
  rw [lint]
  refine Ex_congr _ fun a _ => ?_
  have hrec : (call 𝒜 L).mkRec (x, a) = (x.1.chal P L.fit ct a.1 a.2, P.Abar s, ct) := by
    simp only [call, hs, ht]
  rw [Kernel.comap_apply, hrec, item_law H s _ hok]
  refine Ex_congr _ fun R _ => ?_
  congr 1
  simp only [Call.wZ, Call.omZ, hrec]
  simp only [call, layout, ha, om_eq]

omit [Nonempty τ.Salt] in
lemma card_ne : (Fintype.card (Option (Fin τ.K2)) : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

noncomputable def p0 (P : Par τ) (ct : τ.Ct) : ℝ≥0∞ :=
  if P.isSel ct then (Fintype.card (Option (Fin τ.K2)) : ℝ≥0∞)⁻¹ else 1

lemma try_weighted (H : Hyp P L w) (s : τ.Z) (x : X4 τ) (ht : x.1.b.view.1.1 = P.Abar s)
    {i : τ.Pa} {ct : τ.Ct} (ha : x.1.addr 𝒜 = some (i, ct)) (hok : P.okCt ct)
    (g : Aux τ × τ.Z → ℝ≥0∞) :
    ∫⁻ y, ((call 𝒜 L).wZ (layout H)).w (x, y) * g y
        ∂((call 𝒜 L).tryZ ((items H).real (intE s)) x) =
      p0 P ct * Ex (unif (Fin τ.K2 → τ.CT)) fun cts => Ex (P.Dm ct.kc (P.he ct)) fun R =>
          g ((x.1.pick P i ct cts (P.Abar R), cts),
            P.CzO (x.1.chal P L.fit ct (x.1.pick P i ct cts (P.Abar R)) cts) *ᵥ s + R) := by
  rw [try_aux 𝒜 H s x ht ha hok, auxLaw, slot_eq (P := P) 𝒜 ha, p0]
  by_cases hsel : P.isSel ct
  · rw [if_pos hsel, if_pos hsel, ← Ex_pick (P.Dm ct.kc (P.he ct))
      (fun cts R => x.1.pick P i ct cts (P.Abar R))
      (fun a R => g (a, P.CzO (x.1.chal P L.fit ct a.1 a.2) *ᵥ s + R))]
    refine Ex_congr _ fun a _ => Ex_congr _ fun R _ => ?_
    congr 1
    simp [hsel]
  · obtain ⟨j0, hj⟩ := P.pick_flat ct hsel
    rw [if_neg hsel, if_neg hsel, one_mul, Ex_map]
    refine Ex_congr _ fun cts _ => Ex_congr _ fun R _ => ?_
    simp only [hsel, not_false_eq_true, true_or, if_true, one_mul, Y4.pick, hj]

lemma accepted_law (H : Hyp P L w) (s : τ.Z) (x : X4 τ) (ht : x.1.b.view.1.1 = P.Abar s)
    {i : τ.Pa} {ct : τ.Ct} (ha : x.1.addr 𝒜 = some (i, ct)) (hok : P.okCt ct)
    (g : Aux τ × τ.Z → ℝ≥0∞) :
    ∫⁻ y, g y ∂(normW ((call 𝒜 L).tryZ ((items H).real (intE s))) ((call 𝒜 L).wZ (layout H)) x) =
      Ex (unif (Fin τ.K2 → τ.CT)) fun cts => Ex (P.Dm ct.kc (P.he ct)) fun R =>
        g ((x.1.pick P i ct cts (P.Abar R), cts),
          P.CzO (x.1.chal P L.fit ct (x.1.pick P i ct cts (P.Abar R)) cts) *ᵥ s + R) := by
  have hm : AdaptiveHints.Proof.mass ((call 𝒜 L).tryZ ((items H).real (intE s))) ((call 𝒜 L).wZ (layout H)) x =
      p0 P ct := by
    have h := try_weighted 𝒜 H s x ht ha hok fun _ => 1
    simp only [mul_one, Ex_one] at h
    exact h
  have h0 : p0 P ct ≠ 0 := by
    unfold p0; split_ifs
    · exact card_ne
    · exact one_ne_zero
  have hT : p0 P ct ≠ ⊤ := by
    unfold p0; split_ifs
    · exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
    · exact ENNReal.one_ne_top
  rw [lintegral_normW _ _ (hm ▸ h0) (measurable_of_countable _), try_weighted 𝒜 H s x ht ha hok, hm,
    ← mul_assoc, ENNReal.inv_mul_cancel h0 hT, one_mul]

omit [Nonempty τ.Salt] in
lemma ok_of_op {y : Y4 τ} {i : τ.Pa} {ct : τ.Ct} (ha : y.addr 𝒜 = some (i, ct))
    (h : y.op P 𝒜 = 1) : P.okCt ct := by
  unfold Y4.addr at ha; unfold Y4.op at h
  cases hq : 𝒜.next y.b.view with
  | s2 i' ct' =>
    simp only [hq, Option.some.injEq, Prod.mk.injEq] at ha h
    obtain ⟨rfl, rfl⟩ := ha
    split_ifs at h with hc
    · exact hc.1.2.2.2.1
    · exact absurd h (by decide)
  | s3 i' ct' whs =>
    simp only [hq] at h
    split_ifs at h <;> exact absurd h (by decide)
  | ex i' ct' =>
    simp only [hq] at h
    split_ifs at h <;> exact absurd h (by decide)
  | hcm _ _ => simp [hq] at ha
  | h _ => simp [hq] at ha
  | s1 _ _ => simp [hq] at ha
def emb (p : X4 τ × (τ.Ct → τ.Z)) : X4 τ × ((τ.Ct → τ.Z) × Unit) := (p.1, (p.2, ()))

noncomputable def stepK (H : Hyp P L w) (s : τ.Z) :=
  (call 𝒜 L).realZ (layout H) ((hintData 𝒜 H).real (intE s)) ((items H).real (intE s))

lemma op_of_addr_none {y : Y4 τ} (h : y.addr 𝒜 = none) : y.op P 𝒜 = 0 := by
  unfold Y4.addr at h; unfold Y4.op
  cases hq : 𝒜.next y.b.view <;> simp_all

lemma hint_law (H : Hyp P L w) (s : τ.Z) (x : X4 τ) (g : X4 τ → ℝ≥0∞) :
    ∫⁻ x', g x' ∂((hintData 𝒜 H).real (intE s) x) = Ex (plainX P 𝒜 x) g := by
  have := (hintData 𝒜 H).markov
  rw [HintData.real, Kernel.lintegral_comp _ _ _ (measurable_of_countable _),
    Kernel.lintegral_id_prod (measurable_of_countable _)]
  change ∫⁻ _, ∫⁻ x', g x' ∂(plainX P 𝒜 x).toMeasure ∂_ = _
  rw [lintegral_const, lint]
  simp

lemma step_plain (H : Hyp P L w) (s : τ.Z) (p : X4 τ × (τ.Ct → τ.Z)) (hop : p.1.1.op P 𝒜 = 0)
    (f : X4 τ × ((τ.Ct → τ.Z) × Unit) → ℝ≥0∞) :
    ∫⁻ q, f q ∂(stepK 𝒜 H s (emb p)) = Ex (plainX P 𝒜 p.1) fun x => f (emb (x, p.2)) := by
  rw [stepK, Call.realZ, emb, lintegral_liftSlot _ _ _ _ _ _ (measurable_of_countable _)]
  change ∫⁻ q, _ ∂((call 𝒜 L).opsZ (layout H) _ _ (p.1.1.op P 𝒜) _) = _
  rw [hop]
  change ∫⁻ q, _ ∂((((hintData 𝒜 H).real (intE s)) ∥ₖ Kernel.id) _) = _
  rw [Kernel.lintegral_parallelComp _ (measurable_of_countable _), hint_law]
  refine Ex_congr _ fun x _ => ?_
  rw [Kernel.id_apply, lintegral_dirac]
  simp [emb]

lemma step_eq (H : Hyp P L w) (s : τ.Z) (p : X4 τ × (τ.Ct → τ.Z))
    (ht : p.1.1.b.view.1.1 = P.Abar s) (f : X4 τ × ((τ.Ct → τ.Z) × Unit) → ℝ≥0∞) :
    ∫⁻ q, f q ∂(stepK 𝒜 H s (emb p)) = Ex (step4 P 𝒜 L.fit s p) fun p' => f (emb p') := by
  unfold step4
  cases ha : p.1.1.addr 𝒜 with
  | none =>
    simp only [ha]
    rw [step_plain 𝒜 H s p (op_of_addr_none 𝒜 ha), Ex_map]
  | some ic =>
    obtain ⟨i, ct⟩ := ic
    have hs : (call 𝒜 L).slot p.1 = ct := slot_eq (P := P) 𝒜 ha
    simp only [ha]
    split_ifs with h1 h2 h3
    · rw [stepK, Call.realZ, emb, lintegral_liftSlot _ _ _ _ _ _ (measurable_of_countable _)]
      change ∫⁻ q, _ ∂((call 𝒜 L).opsZ (layout H) _ _ (p.1.1.op P 𝒜) _) = _
      rw [h1]
      change ∫⁻ q, _ ∂((call 𝒜 L).openZ (layout H) ((items H).real (intE s)) _) = _
      rw [Call.openZ, Kernel.lintegral_comp _ _ _ (measurable_of_countable _), AdaptiveHints.Proof.inner,
        Kernel.lintegral_map _ (measurable_of_countable _) _ (measurable_of_countable _),
        Kernel.lintegral_id_prod (measurable_of_countable _), Kernel.comap_apply,
        accepted_law 𝒜 H s p.1 ht ha (ok_of_op 𝒜 ha h1), Ex_bind]
      refine Ex_congr _ fun cts _ => ?_
      rw [Ex_map]
      refine Ex_congr _ fun R _ => ?_
      rw [Kernel.lintegral_parallelComp _ (measurable_of_countable _), hs]
      simp only [Call.gOpenZ, Call.omZ, call, layout, Kernel.deterministic_apply, Kernel.id_apply,
        lintegral_dirac, ha, ht, slot_eq (P := P) 𝒜 ha, om_eq, emb]
    · rw [stepK, Call.realZ, emb, lintegral_liftSlot _ _ _ _ _ _ (measurable_of_countable _)]
      change ∫⁻ q, _ ∂((call 𝒜 L).opsZ (layout H) _ _ (p.1.1.op P 𝒜) _) = _
      rw [h2]
      change ∫⁻ q, _ ∂((call 𝒜 L).revealZ (layout H) _) = _
      rw [Call.revealZ, Kernel.lintegral_comp _ _ _ (measurable_of_countable _),
        Kernel.deterministic_apply, lintegral_dirac,
        Kernel.lintegral_parallelComp _ (measurable_of_countable _), hs, Ex_pure]
      simp only [call, layout, Kernel.deterministic_apply, Kernel.id_apply, lintegral_dirac, emb]
    · rw [stepK, Call.realZ, emb, lintegral_liftSlot _ _ _ _ _ _ (measurable_of_countable _)]
      change ∫⁻ q, _ ∂((call 𝒜 L).opsZ (layout H) _ _ (p.1.1.op P 𝒜) _) = _
      rw [h3]
      change ∫⁻ q, _ ∂((call 𝒜 L).withdrawZ (layout H) _) = _
      rw [Call.withdrawZ, Kernel.lintegral_comp _ _ _ (measurable_of_countable _),
        Kernel.deterministic_apply, lintegral_dirac,
        Kernel.lintegral_parallelComp _ (measurable_of_countable _), hs, Ex_pure]
      simp only [call, layout, Kernel.deterministic_apply, Kernel.id_apply, lintegral_dirac, emb]
    · have h0 : p.1.1.op P 𝒜 = 0 := by
        generalize p.1.1.op P 𝒜 = k at h1 h2 h3
        fin_cases k <;> simp_all
      rw [step_plain 𝒜 H s p h0, Ex_map]

lemma pub_step {s : τ.Z} {p p' : X4 τ × (τ.Ct → τ.Z)} (h : p' ∈ (step4 P 𝒜 L.fit s p).support) :
    p'.1.1.b.view.1 = p.1.1.b.view.1 := by
  have plain : p' ∈ ((plainX P 𝒜 p.1).map fun x => (x, p.2)).support →
      p'.1.1.b.view.1 = p.1.1.b.view.1 := fun h => by
    rw [PMF.support_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact FreshPoint.pub_plainX P 𝒜 hx
  unfold step4 at h
  cases ha : p.1.1.addr 𝒜 with
  | none => simp only [ha] at h; exact plain h
  | some ic =>
    obtain ⟨i, ct⟩ := ic
    simp only [ha] at h
    split_ifs at h with h1 h2 h3
    · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
      obtain ⟨cts, -, R, -, rfl⟩ := h
      rfl
    · rw [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h; exact FreshPoint.pub_afterReveal P 𝒜 _ _
    · rw [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h; exact FreshPoint.pub_afterWithdraw P 𝒜 _
    · exact plain h

lemma pub_run (s : τ.Z) (n : ℕ) : ∀ p ∈ (run4 P 𝒜 L.fit s n).support, p.1.1.b.view.1.1 = P.Abar s := by
  induction n with
  | zero =>
    intro p h
    simp only [run4, General.run, PMF.support_map, Set.mem_image] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact FreshPoint.pub_start P _ hx
  | succ n ih =>
    intro p h
    change p ∈ ((run4 P 𝒜 L.fit s n).bind (step4 P 𝒜 L.fit s)).support at h
    simp only [PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨p0, h0, h⟩ := h
    rw [pub_step 𝒜 h, ih p0 h0]

lemma run_eq (H : Hyp P L w) (s : τ.Z) (n : ℕ) :
    AdaptiveHints.Proof.run (fun _ => stepK 𝒜 H s)
      ((startX P (P.Abar s)).toMeasure.map fun x => (x, (fun _ : τ.Ct => (0 : τ.Z), ()))) n =
      ((run4 P 𝒜 L.fit s n).map emb).toMeasure := by
  induction n with
  | zero =>
    rw [AdaptiveHints.Proof.run, PMF.toMeasure_map _ _ (measurable_of_countable _)]
    simp only [run4, General.run, PMF.map_comp]
    rfl
  | succ n ih =>
    rw [AdaptiveHints.Proof.run, ih]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lint, lint, Ex_map, Ex_map]
    change _ = Ex ((run4 P 𝒜 L.fit s n).bind (step4 P 𝒜 L.fit s)) _
    rw [Ex_bind]
    exact Ex_congr _ fun p hp => step_eq 𝒜 H s p (pub_run 𝒜 s n p hp) f

end Whiteout.General.AsCaller
namespace Whiteout.General
open AdaptiveHints.Proof

theorem step45 {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w) :
    Step45 𝒜 H := by
  intro s n
  have h := congrArg Measure.fst (AsCaller.run_eq 𝒜 H s n)
  refine Eq.trans h ?_
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp]
  rfl

end Whiteout.General
