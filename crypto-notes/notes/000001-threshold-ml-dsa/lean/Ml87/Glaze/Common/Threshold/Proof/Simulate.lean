import Common.Threshold
import Ml87.Glaze.Common.Hardness
import Common.Laws
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Common.Threshold.Proof.Simulate`, cut to what is used here, with no constant changed.
/-! # Properties that hold at every leaf of a program -/
noncomputable section
namespace Common
open Classical Function
variable {Q Q' α β γ σ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type}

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
/-- A state that a host never leaves, once in it. -/
theorem Leaves.serve {B : σ → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (stay : ∀ x s, B s → Leaves (fun r => B r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : B s) : Leaves (fun r => B r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw d f ih => exact fun b => ih b s hs
  | ask x f ih => exact Leaves.bind (stay x s hs) fun r hr => ih r.1 r.2 hr

end Common
