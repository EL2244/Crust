import MoulinUnaided.Statement.Programs
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset
open scoped ENNReal
variable {S S' α α' : Type}

def Program.total (view : ℕ → Fp) : Program Fp α → ℕ → (α → ℕ → ℝ≥0∞) → ℝ≥0∞
  | ret a, w, F => F a w
  | fresh ι _ k, w, F => ∑ v : ι → Fp, (k v).total view w F
  | mul _ _ x y k, w, F => (k (x * y)).total view w F
  | tell ι _ x k, w, F => if since ι view w = x then (k x).total view (w + Fintype.card ι) F else 0
  | need p k, w, F => if p then k.total view w F else 0
inductive Program.Maps (φ : S → S') (R : α → α' → Prop) : Program S α → Program S' α' → Prop
  | ret {a a'} : R a a' → Maps φ R (.ret a) (.ret a')
  | fresh {ι i k k'} : (∀ v, Maps φ R (k v) (k' (φ ∘ v))) → Maps φ R (.fresh ι i k) (.fresh ι i k')
  | mul {ι i x y k k'} : (∀ v, Maps φ R (k v) (k' (φ ∘ v))) → Maps φ R (.mul ι i x y k) (.mul ι i (φ ∘ x) (φ ∘ y) k')
  | tell {ι i x k k'} : (∀ v, Maps φ R (k v) (k' v)) → Maps φ R (.tell ι i x k) (.tell ι i (φ ∘ x) k')
  | need {p k k'} : Maps φ R k k' → Maps φ R (.need p k) (.need p k')
end MoulinUnaided.Box
