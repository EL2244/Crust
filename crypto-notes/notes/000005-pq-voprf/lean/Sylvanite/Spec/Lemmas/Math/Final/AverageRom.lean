import Sylvanite.Spec.Lemmas.Math.Final.Core
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-!
Event probabilities under lazy random-oracle sampling equal integrals over independently drawn functions (`fnLaw`);
`rom` and extended-model games are rewritten as simpler runs.
-/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {α β : Type}
theorem ex_eq_tsum_support (p : PMF β) (f : β → ℝ≥0∞) : Ex p f = ∑' b : p.support, p b * f b :=
  (tsum_subtype_eq_of_support_subset (f := fun b => p b * f b) fun _ h => left_ne_zero_of_mul h).symm

theorem measurable_ex {Ω} [MeasurableSpace Ω] (p : PMF β) {f : Ω → β → ℝ≥0∞}
    (hf : ∀ b, Measurable fun ω => f ω b) : Measurable fun ω => Ex p (f ω) := by
  have := p.support_countable.to_subtype
  simp only [ex_eq_tsum_support]
  exact Measurable.tsum fun b => (hf b).const_mul _

theorem lintegral_ex {Ω} [MeasurableSpace Ω] (μ : Measure Ω) (p : PMF β) {f : Ω → β → ℝ≥0∞}
    (hf : ∀ b, Measurable fun ω => f ω b) :
    ∫⁻ ω, Ex p (f ω) ∂μ = Ex p fun b => ∫⁻ ω, f ω b ∂μ := by
  have := p.support_countable.to_subtype
  simp only [ex_eq_tsum_support]
  rw [lintegral_tsum fun b : p.support => ((hf b).const_mul _).aemeasurable]
  exact tsum_congr fun b => lintegral_const_mul _ (hf b)

abbrev Fns (R : Q → Type) := ∀ q, R q

section ro
variable [∀ q, Countable (R q)] (D : ∀ q, PMF (R q))
section meas
variable [∀ q, MeasurableSpace (R q)] [∀ q, MeasurableSingletonClass (R q)]

theorem measurable_pr_eval (c : Comp Q R α) (E : α → Prop) :
    Measurable fun H : Fns R => Pr (c.eval H) E := by
  induction c with
  | pure a => simp only [eval_pure]; exact measurable_const
  | query q k ih =>
    have : Measurable fun x : Fns R × R q => Pr ((k x.2).eval x.1) E :=
      measurable_from_prod_countable_left ih
    exact this.comp (measurable_id.prodMk (measurable_pi_apply q))
  | sample p k ih =>
    simp only [eval_sample, pr_bind_ex]
    exact measurable_ex p ih

/-- Independent answers with laws `D`. -/
noncomputable def fnLaw : Measure (Fns R) :=
  Measure.infinitePi fun q => (D q).toMeasure

instance : IsProbabilityMeasure (fnLaw D) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun q => (D q).toMeasure))

variable [DecidableEq Q]

/-- One answer may be drawn again. -/
theorem lintegral_update (q : Q) {F : Fns R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ H, F H ∂fnLaw D = Ex (D q) fun r => ∫⁻ H, F (Function.update H q r) ∂fnLaw D := by
  have hu : Measurable fun p : Fns R × R q => (Function.update p.1 q p.2 : Fns R) :=
    measurable_update'
  have e : ((fnLaw D).prod (D q).toMeasure).map
      (fun p : Fns R × R q => (Function.update p.1 q p.2 : Fns R)) = fnLaw D := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    refine (Measure.map_apply hu (MeasurableSet.pi s.countable_toSet fun i _ => ht i)).trans ?_
    have : (fun p : Fns R × R q => (Function.update p.1 q p.2 : Fns R)) ⁻¹' Set.pi s t =
        (Set.pi (s.erase q) t) ×ˢ (if q ∈ s then t q else Set.univ) := by
      ext ⟨H, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · refine fun h => ⟨fun i hi => by simpa [hi.1] using h i hi.2, ?_⟩
        split_ifs with c
        · simpa using h q c
        · trivial
      · rintro ⟨h, h'⟩ i hi
        by_cases c : i = q
        · subst c; simpa [hi] using h'
        · simpa [c] using h i ⟨c, hi⟩
    rw [this, Measure.prod_prod]
    rw [fnLaw, Measure.infinitePi_pi _ fun i _ => ht i]
    split_ifs with c
    · exact Finset.prod_erase_mul s (fun i => (D i).toMeasure (t i)) c
    · rw [Finset.erase_eq_of_notMem c, measure_univ, mul_one]
  conv_lhs => rw [← e]
  rw [lintegral_map hF hu, lintegral_prod_symm' (fun p : Fns R × R q => F (Function.update p.1 q p.2))
    (hF.comp hu), lintegral_countable', Ex]
  refine tsum_congr fun r => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r), mul_comm]

open Classical in
/-- Moves every answer into the support of its law. -/
noncomputable def clip (H : Fns R) : Fns R := fun q =>
  if H q ∈ (D q).support then H q else (D q).support_nonempty.some

theorem measurable_overlay (L : Log Q R) :
    Measurable fun H : Fns R => (L.overlay (clip D H) : Fns R) := by
  classical
  exact Measurable.of_eval fun q => (measurable_of_countable (fun r : R q => (L.get q).getD
    (if r ∈ (D q).support then r else (D q).support_nonempty.some))).comp (measurable_pi_apply q)

omit [∀ q, Countable (R q)] [∀ q, MeasurableSpace (R q)] [∀ q, MeasurableSingletonClass (R q)] in
theorem clip_update (H : Fns R) {q : Q} {r : R q} (hr : r ∈ (D q).support) :
    clip D (Function.update H q r) = Function.update (clip D H) q r := by
  funext x
  by_cases e : x = q
  · subst e; rw [clip, Function.update_self, Function.update_self, if_pos hr]
  · rw [clip, Function.update_of_ne e, Function.update_of_ne e, clip]

theorem measurable_pr_overlay (c : Comp Q R α) (E : α → Prop) (L : Log Q R) :
    Measurable fun H : Fns R => Pr (c.eval (L.overlay (clip D H))) E :=
  (measurable_pr_eval c E).comp (measurable_overlay D L)

/-- **Lazy sampling is an average over functions**, from any table. -/
theorem lintegral_out (c : Comp Q R α) (E : α → Prop) (L : Log Q R) :
    Pr (out D c L) E = ∫⁻ H, Pr (c.eval (L.overlay (clip D H))) E ∂fnLaw D := by
  induction c generalizing L with
  | pure a => simp
  | query q k ih =>
    rw [out_query]
    cases h : L.get q with
    | some r =>
      rw [ro_of_some _ h, PMF.pure_bind, ih]
      refine lintegral_congr fun H => ?_
      rw [eval_query, show L.overlay (clip D H) q = r by simp [Log.overlay, h]]
    | none =>
      rw [ro_of_none _ h, PMF.bind_map, pr_bind_ex, lintegral_update D q
        (measurable_pr_overlay D (.query q k) E L)]
      refine ex_congr _ fun r hr => (ih r _).trans (lintegral_congr fun H => ?_)
      simp only [clip_update D H hr, ← Log.overlay_cons h, eval_query]
      rw [show Log.overlay (⟨q, r⟩ :: L) (clip D H) q = r by simp [Log.overlay]]
  | sample p k ih =>
    simp only [out_sample, eval_sample, pr_bind_ex, ih]
    exact (lintegral_ex _ p fun b => measurable_pr_overlay D (k b) E L).symm

end meas
end ro

namespace Model
attribute [local instance] Average.prob
variable {M : Model Q R}
/-- A game of a classical adversary asks the hash oracle only. -/
def plain {RE : Empty → Type} (c : Comp (Empty ⊕ Q) (SumR RE R) α) : Comp Q R α :=
  c.subst fun | .inl e => e.elim | .inr q => ask q

theorem run_plain {RE : Empty → Type} {σ} (h : ∀ q : Empty ⊕ Q, σ → PMF (SumR RE R q × σ))
    (c : Comp (Empty ⊕ Q) (SumR RE R) α) (s : σ) :
    c.run h s = (plain c).run (fun q => h (.inr q)) s := by
  rw [plain, run_subst]; congr 1; funext q s
  rcases q with e | q
  exacts [e.elim, (run_ask (R := R) (fun q => h (.inr q)) q s).symm]

section rom
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem rom_run (c : (rom Q R).Prog α) : (rom Q R).run c = out (unif R) (plain c) [] :=
  (PMF.pure_bind ..).trans (congrArg _ (run_plain ..))

end rom

/-- Running an honest program in the game runs it against the model's hash step. -/
private theorem hon_run (c : Comp Q R α) (t : M.σ) :
    (hon c : M.Prog α).run M.step t = c.run (fun q => M.step (.inr q)) t := by
  rw [hon, run_subst]; congr 1; funext q s; exact run_ask (R := SumR M.RE R) M.step (.inr q) s

section extend
variable {E τ : Type} {RE : E → Type} (h : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ : τ) (cost : E → ℕ)

/-- The game of the extended model, with the effect run inside the program. -/
def inward {E₀ : Type} (RE₀ : E₀ → Type) (c : Comp (E ⊕ Q) (SumR RE R) α) :
    Comp (E₀ ⊕ Q) (SumR RE₀ R) α :=
  Prod.fst <$> c.sim (fun
    | .inl x, t => (h x t).subst fun q => ask (Q := E₀ ⊕ Q) (R := SumR RE₀ R) (.inr q)
    | .inr q, t => (·, t) <$> ask (Q := E₀ ⊕ Q) (R := SumR RE₀ R) (.inr q)) t₀

theorem extend_run (c : (M.extend h t₀ cost).Prog α) :
    (M.extend h t₀ cost).run c = M.run (inward h t₀ M.RE c) := by
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun s => ?_))
  show (c.run (M.extend h t₀ cost).step (t₀, s)).map Prod.fst =
    ((inward h t₀ M.RE c).run M.step s).map Prod.fst
  unfold inward
  erw [run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine congrArg (fun st => (c.run st (t₀, s)).map Prod.fst) ?_
  funext q s
  rcases q with x | q
  · exact congrArg (PMF.map fun o : (RE x × τ) × M.σ => (o.1.1, o.1.2, o.2))
      (hon_run (h x s.1) s.2).symm
  · simp [compose, PMF.map_comp, Function.comp_def]; rfl

end extend

end Model
end Sylvanite.Final
