import Common.Threshold
import Ml87.Common.Hardness
import Common.Laws
import Ml87.Common.Tools.Prog
-- A copy of `Common.Threshold.Proof.Simulate` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Properties that hold at every result of a program -/
noncomputable section
namespace Common
open Classical Function
variable {Q Q' α β γ σ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The result is never true, whatever host answers the calls. -/
def Prog.Never (p : Prog Q R Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), (lawWith h p s).toOuterMeasure {x | x.1} = 0
namespace Prog.Never
end Prog.Never

namespace Prog.Le
end Prog.Le

theorem Leaves.bind {P : α → Prop} {Q₂ : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hp : Leaves P p)
    (hk : ∀ a, P a → Leaves Q₂ (k a)) : Leaves Q₂ (p.bind k) := by
  induction p with
  | ret a => exact hk a hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact fun r => ih r (hp r)
theorem Leaves.map {P : β → Prop} {p : Prog Q R α} (j : α → β) (hp : Leaves (fun a => P (j a)) p) : Leaves P (j <$> p) :=
  Leaves.bind hp fun _ h => h
theorem Leaves.of_forall {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw d f ih => exact ih
  | ask x f ih => exact ih
theorem Leaves.mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact fun r => ih r (hp r)
theorem Leaves.and {P P' : α → Prop} {p : Prog Q R α} (h₁ : Leaves P p) (h₂ : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h₁, h₂⟩
  | draw d f ih => exact fun b => ih b (h₁ b) (h₂ b)
  | ask x f ih => exact fun r => ih r (h₁ r) (h₂ r)
/-- A state that a host never leaves, once in it. -/
theorem Leaves.serve {B : σ → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (stay : ∀ x s, B s → Leaves (fun r => B r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : B s) : Leaves (fun r => B r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw d f ih => exact fun b => ih b s hs
  | ask x f ih => exact Leaves.bind (stay x s hs) fun r hr => ih r.1 r.2 hr

end Common
