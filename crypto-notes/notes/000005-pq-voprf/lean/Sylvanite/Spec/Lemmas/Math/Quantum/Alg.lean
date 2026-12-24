import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
import Sylvanite.Spec.Math.Quantum.AlgDefs
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.AlgDefs
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Den
/-!
Kraus operators (`kop`) and the compressed oracle (`coBy`) for quantum oracle programs, and compiled programs as
simulations by them.
-/
open ENNReal Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false

section
variable {B X X' σ τ α : Type} [Fintype B] {RX : X → Type} {RX' : X' → Type}

theorem wp_ofLin [DecidableEq B] {γ : Type} [Fintype γ] (K : γ → Lin B) (h)
    (f : γ → Vec B → ℝ≥0∞) (ψ) :
    wp (Instr.ofLin K h).kraus (fun j => f ((Fintype.equivFin γ).symm j)) ψ = ∑ b, f b (K b ψ) := by
  rw [← (Fintype.equivFin γ).symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ => congrArg (f _) (LinearMap.toMatrix'_mulVec _ ψ)

/-- A run with aborts, counted as zero, from its steps. -/
theorem wp_simE (h : ∀ x, σ → Comp X' RX' (Option (RX x × σ))) (k : ∀ x, τ → KProg B (RX' x × τ))
    (k' : ∀ x, σ × τ → KProg B (RX x × (σ × τ)))
    (step : ∀ x s t f ψ, wp ((h x s).sim k t) (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ
      = wp (k' x (s, t)) f ψ) (c : Comp X RX α) (s t f ψ) :
    wp ((c.simE h s).sim k t) (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ
      = wp (c.sim k' (s, t)) f ψ := by
  induction c generalizing s t ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b s t ψ
  | query x c ih =>
    rw [wp_sim_query, ← step]
    refine (wp_sim_bind k (h x s) _ t _ ψ).trans (congrArg (wp _ · ψ) ?_)
    funext o φ
    rcases o with ⟨_ | a, t'⟩
    · rfl
    · exact ih a.1 a.2 t' φ

theorem wp_subst_sim {X'' : Type} {RX'' : X'' → Type} (h : ∀ x, Comp X' RX' (RX x))
    (k : ∀ x, τ → KProg B (RX' x × τ)) (k' : ∀ x, τ → KProg B (RX x × τ))
    (step : ∀ x t f ψ, wp ((h x).sim k t) f ψ = wp (k' x t) f ψ) (c : Comp X RX α) (t f ψ) :
    wp ((c.subst h).sim k t) f ψ = wp (c.sim k' t) f ψ := by
  induction c generalizing t ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b t ψ
  | query x c ih =>
    rw [wp_sim_query, ← step]
    refine (wp_sim_bind k (h x) _ t _ ψ).trans (congrArg (wp _ · ψ) ?_)
    funext o φ
    exact ih o.1 o.2 φ
end

variable {Q Q₂ Y β τ α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₂]
  [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}
  (hash : ∀ q, Comp Y RY (R₂ q)) (g : ∀ y, τ → PMF (RY y × τ))

/-- The Kraus operators of each operation. -/
noncomputable def kop : ∀ x : COp β R R₂ M D₂ ⊕ Y, τ → KProg (Bas R M) (SumR COpR RY x × τ)
  | .inl (.act I), t => .query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, t)
  | .inl (.swap L m), t => (·, t) <$> apply (swapAt L m.any)
  | .inl (.ctrl L m), t => (·, t) <$> apply (ctrl L m.any)
  | .inl (.oracle L m), t => .sample ((readAll hash D₂.toList).run g t) fun o =>
      (·, o.2) <$> apply (ctrl L (m.q o.1))
  | .inl (.read x), t => (·, t) <$> measure (readKraus x)
  | .inl (.meas e L), t => (·, t) <$> cmeas e L
  | .inr y, t => Comp.coin (g y t)

theorem wp_perform {M : Reg Q₂} {γ : Type} [Fintype γ] (K : γ → Lin M.W) (h) (t f ψ) :
    wp ((perform (RY := RY) K h).sim (kstep hash g) t) f ψ = ∑ b, f (b, t) (K b ψ) := by
  rw [perform, wp_sim_query, kstep, wp_map]
  exact wp_ofLin K h (fun b => f (b, t)) ψ

theorem wp_run_cop (o : COp β R R₂ M D₂) (t f ψ) :
    wp ((o.run (RY := RY)).sim (kstep hash g) t) f ψ = wp (kop hash g (.inl o) t) f ψ := by
  cases o with
  | act I => exact wp_perform hash g _ _ t f ψ
  | swap L m => rw [COp.run, wp_perform, kop, wp_map, wp_apply]; simp
  | ctrl L m => rw [COp.run, wp_perform, kop, wp_map, wp_apply]; simp
  | oracle L m =>
    rw [COp.run, Comp.ask, wp_sim_query]
    refine ex_congr _ fun o _ => ?_
    rw [wp_map, wp_map, wp_apply, wp_apply]
    rfl
  | read x => rw [COp.run, wp_perform, kop, wp_map, wp_measure]
  | meas e L => rw [COp.run, wp_sim_map, wp_perform, kop, wp_map, cmeas, wp_map, wp_measure]

theorem wp_run (c : CProg β R R₂ M D₂ Y RY α) (t f ψ) :
    wp (c.run.sim (kstep hash g) t) f ψ = wp (c.sim (kop hash g) t) f ψ :=
  wp_subst_sim (X'' := Unit) (RX'' := fun _ => Unit) _ _ _ (fun x t f ψ => by
    cases x with
    | inl o => exact wp_run_cop hash g o t f ψ
    | inr y => exact wp_sim_query ..) c t f ψ

theorem wp_cop (o : COp β R R₂ M D₂) (t f ψ) :
    wp ((cop (RY := RY) o).sim (kop hash g) t) f ψ = wp (kop hash g (.inl o) t) f ψ := by
  rw [cop, Comp.ask, wp_sim_query]; rfl

theorem Mixed.swapAt_eq (m : Mixed R M R₂ D₂) (L H) : swapAt L (m.q H) = swapAt L m.any := by
  have : ∀ w, target L (m.q H) w = target L m.any w := fun w =>
    Option.ext fun x => by rw [target_eq_some, target_eq_some, Mixed.any, m.same]
  ext1 ψ; funext b
  simp [swapAt, this]

open Classical in
/-- A mixed query: the second oracle is read on `D₂` if the query reads it anywhere. -/
noncomputable def Mixed.co (m : Mixed R M R₂ D₂) (L : Log Q R) (t : τ) :
    KProg (Bas R M) (Unit × τ) :=
  if ∀ w, m.rgt w = none then (·, t) <$> apply (cquery L m.any)
  else .sample ((readAll hash D₂.toList).run g t) fun o => (·, o.2) <$> apply (cquery L (m.q o.1))

theorem wp_mixed (m : Mixed R M R₂ D₂) (L t f ψ) :
    wp ((m.compile (β := β) (RY := RY) L).sim (kop hash g) t) f ψ = wp (m.co hash g L t) f ψ := by
  unfold Mixed.compile Mixed.co
  have h₁ : ∀ t (f : Unit × τ → _) ψ, wp (Comp.sim (α := Unit) (kop hash g)
      (cop (β := β) (RY := RY) (.swap L m)) t) f ψ = f ((), t) (swapAt L m.any ψ) :=
    fun t f ψ => (wp_cop ..).trans ((wp_map ..).trans (wp_apply ..))
  have h₂ : ∀ t (f : Unit × τ → _) ψ, wp (Comp.sim (α := Unit) (kop hash g)
      (cop (β := β) (RY := RY) (.ctrl L m)) t) f ψ = f ((), t) (ctrl L m.any ψ) :=
    fun t f ψ => (wp_cop ..).trans ((wp_map ..).trans (wp_apply ..))
  have h₃ : ∀ t (f : Unit × τ → _) ψ, wp (Comp.sim (α := Unit) (kop hash g)
      (cop (β := β) (RY := RY) (.oracle L m)) t) f ψ =
      Ex ((readAll hash D₂.toList).run g t) fun o => f ((), o.2) (ctrl L (m.q o.1) ψ) :=
    fun t f ψ => (wp_cop ..).trans (ex_congr _ fun o _ => (wp_map ..).trans (wp_apply ..))
  split_ifs
  · simp only [wp_sim_bind, h₁, h₂, wp_map, wp_apply, cquery_eq]
  · simp only [wp_sim_bind, h₁, h₃, wp_map, wp_apply, cquery_eq, wp_sample, m.swapAt_eq]

theorem wp_ap (x : AP R) (L t) (f : APR x × Log Q R × τ → Vec (Bas R M) → ℝ≥0∞) (ψ) :
    wp ((x.compile (β := β) (R₂ := R₂) (M := M) (D₂ := D₂) (RY := RY) L).sim (kop hash g) t)
      (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ
      = wp (co (.inr x) L) (fun o => f (o.1, o.2, t)) ψ := by
  cases x with
  | prog q r => rfl
  | ask q =>
    rw [wp_co_ask]
    cases h : L.get q with
    | some r => rw [cread_of_some h]; simp only [AP.compile, h]; rfl
    | none =>
      simp only [AP.compile, h, wp_sim_map]
      split_ifs with hq
      · rw [wp_cop, kop, wp_map, wp_measure, Fintype.sum_option, wp_cread_in ⟨q, hq⟩ h]
        simp [readKraus]
      · rw [wp_cread_out hq h, wp_sim_map]; rfl

/-- The compressed oracle beside a handler `g` of the other calls. -/
noncomputable def coBy : ∀ x : ((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y, Log Q R × τ →
    KProg (Bas R M) (SumR (SumR (SumR OpR APR) fun _ => β) RY x × (Log Q R × τ))
  | .inl x, s => (fun o => (o.1, o.2, s.2)) <$> coX x s.1
  | .inr y, s => (fun o => (o.1, s.1, o.2)) <$> Comp.coin (g y s.2)

theorem wp_compile (x : ((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y) (L t f ψ) :
    wp ((compile (R₂ := R₂) (D₂ := D₂) x L).sim (kop hash g) t)
      (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ = wp (coBy g x (L, t)) f ψ := by
  rcases x with (((I | q) | x) | e) | y
  · simp only [compile, wp_sim_map, wp_cop, coBy, wp_map]; rfl
  · simp only [compile, wp_sim_map, wp_mixed, coBy, wp_map, coX, wp_co_query]
    rw [Mixed.co, if_pos (show ∀ w, (Mixed.ofQuery q).rgt w = none from fun _ => rfl), wp_map,
      wp_apply]
    exact (wp_co_query q fun a => f (a.1, a.2, t)).symm
  · simp only [compile, coBy, wp_map, coX]; exact wp_ap hash g x L t f ψ
  · simp only [compile, wp_sim_map, wp_cop, coBy, wp_map, kop, coX]; rfl
  · simp only [compile, wp_sim_map, coBy, wp_map, Comp.ask, wp_sim_query, kop]; rfl

end Sylvanite.Quantum
