import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
import Sylvanite.Spec.Lemmas.Math.Quantum.Q1
/-!
Query cost with ℝ≥0∞ weights (`CostE`), monotone and additive; a hybrid lemma with a deviation per call; a measurement
fact; when `badW` and `wp` vanish.
-/
open ENNReal
namespace Sylvanite

namespace Comp
variable {X : Type} {RX : X → Type} {α : Type}

/-- `Cost` with weights in `ℝ≥0∞`. -/
inductive CostE (d : X → ℝ≥0∞) : Comp X RX α → ℝ≥0∞ → Prop
  | pure (a e) : CostE d (pure a) e
  | query (q k e e') : (∀ r, CostE d (k r) e) → d q + e ≤ e' → CostE d (query q k) e'
  | sample {β : Type} (p : PMF β) (k e) : (∀ b, CostE d (k b) e) → CostE d (sample p k) e

theorem CostE.mono {d d' : X → ℝ≥0∞} {c : Comp X RX α} {e e'} (h : CostE d c e)
    (hd : ∀ x, d' x ≤ d x) (he : e ≤ e') : CostE d' c e' := by
  induction h generalizing e' with
  | pure a e => exact .pure _ _
  | query q k e e₂ _ h ih =>
    exact .query _ _ e _ (fun r => ih r le_rfl) ((add_le_add_left (hd q) e).trans (h.trans he))
  | sample p k e _ ih => exact .sample _ _ _ fun b => ih b he

theorem Cost.costE {w : X → ℕ} {c : Comp X RX α} {n : ℕ} (h : Cost w c n) (a : ℝ≥0∞) :
    CostE (fun x => w x * a) c (n * a) := by
  induction h with
  | pure a n => exact .pure _ _
  | query q k n _ ih => exact .query _ _ _ _ ih (by rw [Nat.cast_add, add_mul])
  | sample p k n _ ih => exact .sample _ _ _ ih

theorem CostE.add {d d' : X → ℝ≥0∞} {c : Comp X RX α} {e e'} (h : CostE d c e)
    (h' : CostE d' c e') : CostE (fun x => d x + d' x) c (e + e') := by
  induction h generalizing e' with
  | pure a e => exact .pure _ _
  | query q k e e₂ _ h ih =>
    cases h' with
    | query _ _ f _ h1 h2 =>
      exact .query _ _ (e + f) _ (fun r => ih r (h1 r))
        ((add_add_add_comm _ _ _ _).le.trans (add_le_add h h2))
  | sample p k e _ ih =>
    cases h' with
    | sample _ _ _ h1 => exact .sample _ _ _ fun b => ih b (h1 b)

end Comp

namespace Quantum

/-- The hybrid lemma with a deviation for each call. -/
theorem hybrid_costE {B X σ α : Type} [Fintype B] {RX : X → Type}
    {h h' : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s)) (hh' : ∀ x s, Sub (h' x s))
    (Inv : ℕ → σ → Vec B → Prop) {w : X → ℕ} {d : X → ℝ≥0∞} (T₀ : ℕ)
    (step : ∀ t x s ψ, t + w x ≤ T₀ → Inv t s ψ →
      Always (h' x s) (fun o => Inv (t + w x) o.2) ψ ∧ Dev (h x s) (h' x s) ψ (d x * rt (nsq ψ)))
    {c : Comp X RX α} {T : ℕ} {e : ℝ≥0∞} (hT : c.Cost w T) (hc : c.CostE d e)
    {f : α × σ → Vec B → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {t s ψ} (ht : t + T ≤ T₀) (h0 : Inv t s ψ) :
    rt (wp (c.sim h s) f ψ) ≤ rt (wp (c.sim h' s) f ψ) + e * rt (nsq ψ) := by
  induction hc generalizing T t s ψ with
  | pure a e => exact le_self_add
  | sample p k e _ ih => exact rt_Ex_le_add p fun b _ => ih b (cost_of_sample hT b) ht h0
  | query x k e e' _ he ih =>
    obtain ⟨T', rfl, k₀⟩ := cost_of_query hT
    simp only [wp_sim_query]
    obtain ⟨s1, s2⟩ := step t x s ψ (by omega) h0
    have a := rt_wp_le_mul (hh' x s) (s1.mono fun o φ ho =>
      ih o.1 (k₀ _) (t := t + w x) (by omega) ho)
    refine (s2 _ fun o => .wp (.sim hh _ _) hf).trans ((add_le_add_left a _).trans ?_)
    rw [add_assoc, ← add_mul, add_comm e]; gcongr

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β : Type}

variable {Good : Part R → Prop}
/-- After a measurement, the vector is a part of the old one on which `g` has the outcome. -/
theorem always_cmeas_part (g : Part R → β) (L : Log Q R) (ψ : Vec (Bas R M)) :
    Always (coX (.inr g) L) (fun o φ => o.2 = L ∧
      ∀ b, φ b ≠ 0 → ψ b ≠ 0 ∧ g (view L b.2) = o.1) ψ := by
  classical
  simp only [coX, cmeas, always_map, always_measure, true_and]
  intro i b hb
  rw [proj_apply] at hb
  split_ifs at hb with h
  · exact ⟨hb, h⟩
  · exact absurd rfl hb

theorem badW_eq_zero {L : Log Q R} {ψ : Vec (Bas R M)} (h : OnGood Good L ψ) :
    badW Good L ψ = 0 := by
  classical
  refine nsq_eq_zero.2 (funext fun b => ?_)
  by_cases hb : ψ b = 0
  · simp [proj_apply, hb]
  · simp [proj_apply, h b hb]

theorem wp_zero_of_always {B : Type} [Fintype B] {m : KProg B α} {f : α → Vec B → ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => f a φ = 0) ψ) : wp m f ψ = 0 :=
  (wp_congr_always h).trans (wp_zero _ _)

end Quantum
end Sylvanite
