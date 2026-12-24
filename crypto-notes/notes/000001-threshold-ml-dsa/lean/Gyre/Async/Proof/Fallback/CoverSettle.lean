import Gyre.Async.Proof.Signing.CoverSettle
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Cover Gyre.Async.Base.CoverRun Classical Filter
variable {ι α X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type} {l : Filter ι}

theorem drawn₄ [Finite Y₁] [Zero Y₁] [Finite Y₂] [Zero Y₂] [Finite Y₃] [Zero Y₃] [Finite Y₄] [Zero Y₄]
    {s₁ : ι → Finset X₁} {s₂ : ι → Finset X₂} {s₃ : ι → Finset X₃} {s₄ : ι → Finset X₄}
    (h₁ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₁ S) (h₂ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₂ S) (h₃ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₃ S)
    (h₄ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₄ S) {Q : (X₁ → Y₁) → (X₂ → Y₂) → (X₃ → Y₃) → (X₄ → Y₄) → Common.Coin.P α}
    (S₁ : Finset X₁) (S₂ : Finset X₂) (S₃ : Finset X₃) (S₄ : Finset X₄)
    (hQ : ∀ a a' b b' c c' d d', (∀ x ∈ S₁, a' x = a x) → (∀ x ∈ S₂, b' x = b x) → (∀ x ∈ S₃, c' x = c x) →
      (∀ x ∈ S₄, d' x = d x) → Q a' b' c' d' = Q a b c d) :
    Stab l fun S => U (s₁ S → Y₁) >>= fun a => U (s₂ S → Y₂) >>= fun b => U (s₃ S → Y₃) >>= fun c => U (s₄ S → Y₄) >>= fun d =>
      Q (table (s₁ S) a) (table (s₂ S) b) (table (s₃ S) c) (table (s₄ S) d) := by
  refine ⟨U (S₁ → Y₁) >>= fun a => U (S₂ → Y₂) >>= fun b => U (S₃ → Y₃) >>= fun c => U (S₄ → Y₄) >>= fun d =>
    Q (table S₁ a) (table S₂ b) (table S₃ c) (table S₄ d), ?_⟩
  filter_upwards [h₁ S₁, h₂ S₂, h₃ S₃, h₄ S₄] with S e₁ e₂ e₃ e₄
  have r {X Y : Type} (S : Finset X) (a : X → Y) : ∀ x ∈ S, a x = a x := fun _ _ => rfl
  refine (Eqv.bind_right fun a _ => (Eqv.bind_right fun b _ => (Eqv.bind_right fun c _ =>
    drawn_eqv (Q := fun d => Q (table _ a) (table _ b) (table _ c) d) e₄ fun d d' e => hQ _ _ _ _ _ _ _ _ (r _ _) (r _ _) (r _ _) e).trans
    (drawn_eqv (Q := fun c => U (S₄ → Y₄) >>= fun d => Q (table _ a) (table _ b) c (table S₄ d)) e₃ fun c c' e =>
      congrArg _ (funext fun _ => hQ _ _ _ _ _ _ _ _ (r _ _) (r _ _) e (r _ _)))).trans
    (drawn_eqv (Q := fun b => U (S₃ → Y₃) >>= fun c => U (S₄ → Y₄) >>= fun d => Q (table _ a) b (table S₃ c) (table S₄ d)) e₂
      fun b b' e => congrArg _ (funext fun _ => congrArg _ (funext fun _ => hQ _ _ _ _ _ _ _ _ (r _ _) e (r _ _) (r _ _))))).trans
    (drawn_eqv (Q := fun a => U (S₂ → Y₂) >>= fun b => U (S₃ → Y₃) >>= fun c => U (S₄ → Y₄) >>= fun d =>
      Q a (table S₂ b) (table S₃ c) (table S₄ d)) e₁ fun a a' e => ?_)
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    hQ _ _ _ _ _ _ _ _ e (r _ _) (r _ _) (r _ _))))

end Gyre.Async.Fallback.Cover
