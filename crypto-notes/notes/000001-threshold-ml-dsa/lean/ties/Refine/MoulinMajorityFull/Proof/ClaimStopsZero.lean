import Refine.MoulinMajorityFull.Proof.ClaimStopsNum
import Refine.MoulinMajorityFull.Proof.ClaimTransfer
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : MoulinMajority.Setup} {α : Type}

def Fed.hostBy (B : Fed G α) (g : Tables) (T : Move G → (Fin 3 → Sixty) → List Point → List Point → Prop) (x : Move G)
    (t : B.σ × Bool × List Point) : PMF (x.Reply × B.σ × Bool × List Point) :=
  (PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u =>
    (B.step g x u t.1).map fun r => (r.1, r.2.1, t.2.1 || decide (T x u t.2.2 r.2.2), x.keep t.2.2 r.2.2)
def Fed.marked (B : Fed G α) (g : Tables) (T : Move G → (Fin 3 → Sixty) → List Point → List Point → Prop)
    (p : Prog (Move G) Move.Reply α) (t : B.σ) (b : Bool) (hist : List Point) : ℝ≥0∞ :=
  (distOn (B.hostBy g T) p (t, b, hist)).toOuterMeasure {e | e.2.2.1 = true}
theorem host_eq (B : Fed G α) (g : Tables) : B.host g = B.hostBy g (Stop g) := rfl

theorem marked_or (B : Fed G α) (g : Tables) (T₁ T₂ : Move G → (Fin 3 → Sixty) → List Point → List Point → Prop) :
    ∀ (p : Prog (Move G) Move.Reply α) (t : B.σ) (b₁ b₂ : Bool) (hist : List Point),
      B.marked g (fun x u h l => T₁ x u h l ∨ T₂ x u h l) p t (b₁ || b₂) hist ≤
        B.marked g T₁ p t b₁ hist + B.marked g T₂ p t b₂ hist := by
  intro p
  induction p with
  | ret a =>
    intro t b₁ b₂ hist
    simp only [Fed.marked, distOn, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    cases b₁ <;> cases b₂ <;> simp
  | draw q f ih =>
    intro t b₁ b₂ hist
    simp only [Fed.marked, distOn, PMF.toOuterMeasure_bind_apply] at ih ⊢
    exact le_tsum_add _ _ _ _ fun c => ih c t b₁ b₂ hist
  | ask x f ih =>
    intro t b₁ b₂ hist
    simp only [Fed.marked, distOn, Fed.hostBy, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply,
      Function.comp_def] at ih ⊢
    refine le_tsum_add _ _ _ _ fun u => le_tsum_add _ _ _ _ fun r => ?_
    convert ih r.1 r.2.1 (b₁ || decide (T₁ x u hist r.2.2)) (b₂ || decide (T₂ x u hist r.2.2)) (x.keep hist r.2.2) using 4
    cases b₁ <;> cases b₂ <;> by_cases h1 : T₁ x u hist r.2.2 <;> by_cases h2 : T₂ x u hist r.2.2 <;> simp [h1, h2]

set_option linter.constructorNameAsVariable false in
theorem zero_at (i : Fin 3) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | u i = 0} ≤ .ofReal (1 / 2 ^ 512) := by
  refine unif_le _ 512 ?_
  set S := univ.filter fun u : Fin 3 → Sixty => u ∈ {u : Fin 3 → Sixty | u i = 0}
  have inj : Set.InjOn (fun p : (Fin 3 → Sixty) × Sixty => update p.1 i p.2) (S ×ˢ (univ : Finset Sixty) : Finset _) := by
    intro a ha b hb hab
    simp only [S, coe_product, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_univ, Set.mem_prod,
      Set.mem_univ, and_true] at ha hb
    have h2 : a.2 = b.2 := by simpa using congrFun hab i
    have h1 : a.1 = b.1 := by
      funext j
      by_cases hj : j = i
      · rw [hj, ha, hb]
      · have := congrFun hab j
        simp only [update_of_ne hj] at this
        exact this
    exact Prod.ext h1 h2
  have c := card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
  rw [card_product, card_univ, card_univ] at c
  have e : Fintype.card Sixty = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  rw [e] at c
  exact c

theorem zeros_le : (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | ∃ i, u i = 0} ≤ .ofReal (3 / 2 ^ 512) := by
  have e : {u : Fin 3 → Sixty | ∃ i, u i = 0} = ⋃ i, {u | u i = 0} := by ext u; simp
  rw [e]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ i : Fin 3, (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | u i = 0}
      ≤ ∑ _i : Fin 3, ENNReal.ofReal (1 / 2 ^ 512) := sum_le_sum fun i _ => zero_at i
    _ = ENNReal.ofReal (3 / 2 ^ 512) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; ring

theorem tsum_pmf_le {β : Type} (μ : PMF β) (c : ℝ≥0∞) (F : β → ℝ≥0∞) (h : ∀ r ∈ μ.support, F r ≤ c) :
    ∑' r, μ r * F r ≤ c :=
  calc ∑' r, μ r * F r ≤ ∑' r, μ r * c := ENNReal.tsum_le_tsum fun r => by
        by_cases hr : r ∈ μ.support
        · gcongr; exact h r hr
        · rw [(PMF.apply_eq_zero_iff μ r).2 hr, zero_mul, zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

def Zero (x : Move G) (u : Fin 3 → Sixty) (_ _ : List Point) : Prop := x.isOra = false ∧ ∃ i, u i = 0

theorem marked_zero (B : Fed G α) (g : Tables) : ∀ (p : Prog (Move G) Move.Reply α) (M : ℕ),
    Law.Calls (fun x => !x.isOra) p M → ∀ t hist, B.marked g Zero p t false hist ≤ M * ENNReal.ofReal (3 / 2 ^ 512) := by
  intro p
  induction p with
  | ret a => intro M _ t hist; simp [Fed.marked, distOn, PMF.toOuterMeasure_pure_apply]
  | draw q f ih =>
    intro M hM t hist
    simp only [Fed.marked, distOn, PMF.toOuterMeasure_bind_apply] at ih ⊢
    exact tsum_pmf_le _ _ _ fun c hc => ih c M (hM c hc) t hist
  | ask x f ih =>
    intro M hM t hist
    simp only [Fed.marked, distOn, Fed.hostBy, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply,
      Function.comp_def, Bool.false_or] at ih ⊢
    obtain ⟨h0, hk⟩ := hM
    cases hx : x.isOra with
    | true =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M := fun r => by simpa [hx] using hk r
      refine tsum_pmf_le _ _ _ fun u _ => tsum_pmf_le _ _ _ fun r _ => ?_
      have hd : decide (Zero x u hist r.2.2) = false := by simp [Zero, hx]
      rw [hd]
      exact ih r.1 M (hk' r.1) r.2.1 _
    | false =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M - 1) := fun r => by simpa [hx] using hk r
      have hM1 : 1 ≤ M := by simpa [hx] using h0
      set z := ENNReal.ofReal (3 / 2 ^ 512)
      have each : ∀ u, (∑' r, (B.step g x u t) r * (distOn (B.hostBy g Zero) (f r.1)
          (r.2.1, decide (Zero x u hist r.2.2), x.keep hist r.2.2)).toOuterMeasure {e | e.2.2.1 = true}) ≤
          Set.indicator {u | ∃ i, u i = 0} 1 u + ((M - 1 : ℕ) : ℝ≥0∞) * z := by
        intro u
        by_cases hu : ∃ i, u i = 0
        · refine le_trans ?_ le_self_add
          rw [Set.indicator_of_mem (show u ∈ {u | ∃ i, u i = 0} from hu), Pi.one_apply]
          exact tsum_pmf_le _ _ _ fun r _ => outer_le_one _ _
        · refine le_trans ?_ le_add_self
          refine tsum_pmf_le _ _ _ fun r _ => ?_
          have hd : decide (Zero x u hist r.2.2) = false := by simp [Zero, hu]
          rw [hd]
          exact ih r.1 (M - 1) (hk' r.1) r.2.1 _
      set P := PMF.uniformOfFintype (Fin 3 → Sixty)
      set S := {u : Fin 3 → Sixty | ∃ i, u i = 0}
      calc ∑' u, P u * ∑' r, (B.step g x u t) r *
            (distOn (B.hostBy g Zero) (f r.1) (r.2.1, decide (Zero x u hist r.2.2), x.keep hist r.2.2)).toOuterMeasure
              {e | e.2.2.1 = true}
          ≤ ∑' u, P u * (Set.indicator S 1 u + ((M - 1 : ℕ) : ℝ≥0∞) * z) :=
            ENNReal.tsum_le_tsum fun u => by gcongr; exact each u
        _ = ∑' u, P u * Set.indicator S 1 u + ∑' u, P u * (((M - 1 : ℕ) : ℝ≥0∞) * z) := by
            rw [← ENNReal.tsum_add]; exact tsum_congr fun u => mul_add _ _ _
        _ = P.toOuterMeasure S + ((M - 1 : ℕ) : ℝ≥0∞) * z := by
            have e1 : ∑' u, P u * Set.indicator S 1 u = P.toOuterMeasure S := by
              rw [PMF.toOuterMeasure_apply]
              refine tsum_congr fun u => ?_
              by_cases hu : u ∈ S
              · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Pi.one_apply, mul_one]
              · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
            have e2 : ∑' u, P u * (((M - 1 : ℕ) : ℝ≥0∞) * z) = ((M - 1 : ℕ) : ℝ≥0∞) * z := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            rw [e1, e2]
        _ ≤ z + ((M - 1 : ℕ) : ℝ≥0∞) * z := add_le_add zeros_le le_rfl
        _ = M * z := by
            rw [← one_add_mul]; congr 1
            rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
end Refine.MoulinMajorityFull
