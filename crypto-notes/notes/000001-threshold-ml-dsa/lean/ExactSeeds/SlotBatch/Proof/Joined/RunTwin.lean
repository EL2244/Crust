import ExactSeeds.SlotBatch.Proof.Joined.RelRules
/-! Two programs that make the same calls of the oracle of runs and no others. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Function Common
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The programs call the oracle at the same inputs, and their results meet `P`. -/
inductive Double (P : α → β → Prop) :
    Prog (Q ⊕ G.Hash) (Two R Engine.Hash.Ans) α → Prog (Q' ⊕ G.Hash) (Two R' Engine.Hash.Ans) β → Prop
  | ret {a b} : P a b → Double P (.ret a) (.ret b)
  | ask (z : G.Hash) {k k'} : (∀ y, Double P (k y) (k' y)) → Double P (.ask (.inr z) k) (.ask (.inr z) k')

namespace Double
variable {P : α → β → Prop} {p : Prog (Q ⊕ G.Hash) (Two R Engine.Hash.Ans) α} {p' : Prog (Q' ⊕ G.Hash) (Two R' Engine.Hash.Ans) β}
theorem pure {a b} (h : P a b) : Double (G := G) (R := R) (R' := R') P (pure a) (pure b) := .ret h
theorem call (z : G.Hash) {k k'} (h : ∀ y, Double (R := R) (R' := R') P (k y) (k' y)) :
    Double P (call (R := Two R Engine.Hash.Ans) (.inr z) >>= k) (call (R := Two R' Engine.Hash.Ans) (.inr z) >>= k') := .ask z h
theorem map {P' : α' → β' → Prop} {f : α → α'} {g : β → β'} (h : Double P p p') (k : ∀ a b, P a b → P' (f a) (g b)) :
    Double P' (f <$> p) (g <$> p') := by
  induction h with
  | ret r => exact .ret (k _ _ r)
  | ask z _ ih => exact .ask z ih
theorem leaves {L : α → Prop} (h : Double P p p') (l : Leaves L p) : Double (fun a b => P a b ∧ L a) p p' := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | ask z _ ih => exact .ask z fun y => ih y (l y)
theorem coupled (h : Double P p p') (e : (y : Q) → σ → PMF (R y × σ)) (e' : (y : Q') → σ' → PMF (R' y × σ')) (T : Tape G)
    (s : σ) (s' : σ') : Coupled (fun r r' => P r.1 r'.1 ∧ r'.2.1 = r.2.1 ∧ r.2.2 = s ∧ r'.2.2 = s') 1 0
      (lawWith (under e (keeps G.uniform)) p (T, s)) (lawWith (under e' (keeps G.uniform)) p' (T, s')) := by
  induction h generalizing T with
  | ret r => exact .pure ⟨r, rfl, rfl, rfl⟩
  | ask z _ ih =>
    have one : Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = r.2.1 ∧ r.2.2 = s ∧ r'.2.2 = s') 1 0
        (under e (keeps G.uniform) (.inr z) (T, s)) (under e' (keeps G.uniform) (.inr z) (T, s')) := by
      refine Coupled.map ?_
      rcases k : T z with _ | v
      · simp only [keeps, k, lawWith_map, lawWith_sample]
        exact .map (.map ((Coupled.refl _).mono (fun _ _ e => by subst e; exact ⟨rfl, rfl, rfl, rfl⟩) le_rfl le_rfl))
      · simp only [keeps, k]
        exact .pure ⟨rfl, rfl, rfl, rfl⟩
    refine (one.bind (k₂ := 1) (ε₂ := 0) fun ⟨y, T₁, s₁⟩ ⟨y', T₂, s₂⟩ r => ?_).mono (fun _ _ => id) (by simp) (by simp)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : y = y' ∧ T₂ = T₁ ∧ s₁ = s ∧ s₂ = s' := r
    exact ih y _
end Double
end ExactSeeds.SlotBatch.Joined.Proof
