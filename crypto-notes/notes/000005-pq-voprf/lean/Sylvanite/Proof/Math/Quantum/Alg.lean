import Sylvanite.Proof.Math.Quantum.Den
import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Spec.Math.Quantum.Alg
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Alg
/-! The compiled algorithm runs the game on the compressed oracle. -/
open ENNReal Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false

variable {Q Q₂ Y β τ α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₂]
  [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}
  (hash : ∀ q, Comp Y RY (R₂ q)) (g : ∀ y, τ → PMF (RY y × τ))

theorem ex_alg (c : Comp (((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => β) RY) α) (L t) (f : α × Log Q R × τ → ℝ≥0∞) :
    Ex ((den hash (alg (D₂ := D₂) c L).run).run g t)
      (fun o => o.1.elim 0 fun a => f (a.1, a.2, o.2)) =
      wp (c.sim (coBy g) (L, t)) (out f) (start R M) := by
  rw [ex_den, wp_run, ← wp_simE compile (kop hash g) (coBy g) (wp_compile hash g)]
  refine congrArg (wp _ · _) ?_
  funext o φ
  rcases o with ⟨_ | a, t'⟩ <;> simp [out]

/-! ### Two oracles, the left one compressed -/

variable {M : Reg (Q ⊕ Q₂)}

noncomputable def coY₁ : ∀ x : ((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y, Log Q R × τ →
    KProg (Bas R M.left) (SumR (SumR (SumR OpR APR) fun _ => β) RY x × (Log Q R × τ))
  | .inl (.inl (.inl (.act I))), s =>
      (fun o => (o.1, o.2, s.2)) <$> co (.inl (.act (M := M.left) I)) s.1
  | .inl (.inl (.inl (.query q))), s =>
      (fun o => (o.1, s.1, o.2)) <$> (Mixed.ofSum q).co hash g s.1 s.2
  | .inl (.inl (.inr x)), s => (fun o => (o.1, o.2, s.2)) <$> co (.inr x) s.1
  | .inl (.inr e), s => (·, s) <$> cmeas e s.1
  | .inr y, s => (fun o => (o.1, s.1, o.2)) <$> Comp.coin (g y s.2)

theorem wp_compile₁ (x : ((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y) (L t f ψ) :
    wp ((compile₁ x L).sim (kop hash g) t)
      (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ = wp (coY₁ hash g x (L, t)) f ψ := by
  rcases x with (((I | q) | x) | e) | y
  · simp only [compile₁, wp_sim_map, wp_cop, coY₁, wp_map]; rfl
  · simp only [compile₁, wp_sim_map, wp_mixed, coY₁, wp_map]; rfl
  · simp only [compile₁, coY₁, wp_map]; exact wp_ap hash g x L t f ψ
  · simp only [compile₁, wp_sim_map, wp_cop, coY₁, wp_map, kop]; rfl
  · simp only [compile₁, wp_sim_map, coY₁, wp_map, Comp.ask, wp_sim_query, kop]; rfl

theorem ex_alg₁ (c : Comp (((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => β) RY) α) (L t) (f : α × Log Q R × τ → ℝ≥0∞) :
    Ex ((den hash (alg₁ c L).run).run g t) (fun o => o.1.elim 0 fun a => f (a.1, a.2, o.2)) =
      wp (c.sim (coY₁ hash g) (L, t)) (out f) (start R M.left) := by
  rw [ex_den, wp_run, ← wp_simE compile₁ (kop hash g) (coY₁ hash g) (wp_compile₁ hash g)]
  refine congrArg (wp _ · _) ?_
  funext o φ
  rcases o with ⟨_ | a, t'⟩ <;> simp [out]

end Sylvanite.Quantum
