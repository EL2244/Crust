import HelpersCores.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Last
noncomputable section
namespace HelpersCores.Wire.ReadsOn
open Classical Common _root_.ReadsOn

theorem real_or {Id U ρ Λ K α : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ) (μ : PMF K)
    (p : Prog (Op Id U ρ Λ K) Op.Reply α) {f g h : α → Prop} (i : ∀ a, f a → g a ∨ h a) :
    S.real μ (f <$> p) ≤ S.real μ (g <$> p) + S.real μ (h <$> p) := by
  have top {β : Type} (k : β → Prop) (F : K → PMF β) : mean μ (fun κ => mean (F κ) fun r => ind (k r)) ≠ ⊤ := by
    rw [← mean_bind]; exact mean_ind_ne_top _ _
  simp only [Shape.real, serve_map, mean_lawWith_map]
  refine toReal_le_add (top _ _) (top _ _) ?_
  rw [← mean_add]
  exact mean_mono _ fun _ _ => (mean_ind_mono _ fun _ _ => i _).trans (mean_ind_or_le ..)
theorem real_never {Id U ρ Λ K α : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ) (μ : PMF K)
    (p : Prog (Op Id U ρ Λ K) Op.Reply α) {f : α → Prop} (i : ∀ a, ¬ f a) : S.real μ (f <$> p) = 0 := by
  simp only [Shape.real, serve_map, mean_lawWith_map]
  simp [i, ind, mean]
theorem step : Step := fun p Γ L C w expandA Q K A => by
  have e (H) : winsAt w H H Q expandA A = wins w H Q expandA A := by
    simp only [winsAt, wins, run, play, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rfl
  exact ⟨e, fun X => e X.out ▸ real_or _ _ (run w X.out Q expandA A) fun a h => (passes_whole h.1).imp_left (⟨·, h.2⟩)⟩
theorem lead_of (h : Unforgeable) : Lead := fun p Γ L C ε w X expandA Q P K Qg _ A a b c d e f g =>
  ((step p Γ L C w expandA Q K A).2 X).trans (add_le_add (h p Γ L C ε w X.out expandA Q P K Qg A a b c d e f g) le_rfl)
theorem pins : Pins := fun _ _ _ _ w X E Q _ A =>
  ⟨fun _ => (real_or _ _ (run w X.out Q E A) (h := fun _ => False) fun _ h => .inl (passes_fixed h.1)).trans_eq (by rw [real_never _ _ _ fun _ => id, add_zero]; rfl),
    fun h => real_never _ _ (run w X.out Q E A) fun _ => h _⟩
end HelpersCores.Wire.ReadsOn
