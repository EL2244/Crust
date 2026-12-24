import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Threshold.Proof.Simulate
-- The first part of `Common.Channels.Proof.Twin`, which reads no constant of the format.
/-! # Two runs with equal means along a relation -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Prog
open scoped ENNReal
section
variable {α β α' β' γ Q Q₁ Q₂ σ₁ σ₂ υ₁ υ₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Tests that agree along `Rel` have equal means. -/
def Twin (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ F F', (∀ a b, Rel a b → F a = F' b) → mean p F = mean p' F'
theorem Twin.maps {Rel : α → β → Prop} (p : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c ∈ p.support, Rel (f c) (g c)) :
    Twin Rel (p.map f) (p.map g) := fun F F' e => by
  rw [mean_map, mean_map]; exact mean_congr p fun c hc => e _ _ (h c hc)
theorem Twin.pure {Rel : α → β → Prop} {a b} (h : Rel a b) : Twin Rel (.pure a) (.pure b) := fun F F' e => by
  rw [mean_pure, mean_pure, e a b h]
theorem Twin.bind {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p p'} {f : α → PMF α'} {f' : β → PMF β'}
    (h : Twin Rel p p') (k : ∀ a b, Rel a b → Twin Rel' (f a) (f' b)) : Twin Rel' (p.bind f) (p'.bind f') := fun F F' e => by
  rw [mean_bind, mean_bind]; exact h _ _ fun a b r => k a b r F F' e
theorem Twin.mono {Rel Rel' : α → β → Prop} {p p'} (h : Twin Rel p p') (m : ∀ a b, Rel a b → Rel' a b) : Twin Rel' p p' :=
  fun F F' e => h F F' fun a b r => e a b (m a b r)
theorem Twin.congr {Rel : α → β → Prop} {p q p' q'} (e : p = q) (e' : p' = q') (h : Twin Rel q q') : Twin Rel p p' := e ▸ e' ▸ h
theorem Twin.same (p : PMF α) : Twin Eq p p := fun F F' e => mean_congr p fun a _ => e a a rfl
variable {g₁ : (x : Q₁) → υ₁ → PMF (R₁ x × υ₁)} {g₂ : (x : Q₂) → υ₂ → PMF (R₂ x × υ₂)}
theorem Twin.seq {Rel : α × υ₁ → β × υ₂ → Prop} {Rel' : α' × υ₁ → β' × υ₂ → Prop} {p : Prog Q₁ R₁ α} {p' : Prog Q₂ R₂ β}
    {f : α → Prog Q₁ R₁ α'} {f' : β → Prog Q₂ R₂ β'} {u v} (h : Twin Rel (lawWith g₁ p u) (lawWith g₂ p' v))
    (k : ∀ a b, Rel a b → Twin Rel' (lawWith g₁ (f a.1) a.2) (lawWith g₂ (f' b.1) b.2)) :
    Twin Rel' (lawWith g₁ (p >>= f) u) (lawWith g₂ (p' >>= f') v) := by
  rw [lawWith_seq, lawWith_seq]; exact h.bind k
/-- One program served by two hosts, each under a host of its own. -/
theorem Twin.serve {k₁ : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)} {k₂ : (x : Q) → σ₂ → Prog Q₂ R₂ (R x × σ₂)}
    {Inv : σ₁ → υ₁ → σ₂ → υ₂ → Prop}
    (h : ∀ x s u t v, Inv s u t v → Twin (fun a b => a.1.1 = b.1.1 ∧ Inv a.1.2 a.2 b.1.2 b.2)
      (lawWith g₁ (k₁ x s) u) (lawWith g₂ (k₂ x t) v)) (p : Prog Q R α) {s u t v} (i : Inv s u t v) :
    Twin (fun a b => a.1.1 = b.1.1 ∧ Inv a.1.2 a.2 b.1.2 b.2) (lawWith g₁ (p.serve k₁ s) u) (lawWith g₂ (p.serve k₂ t) v) := by
  induction p generalizing s u t v with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw d f ih => exact (Twin.same d).bind fun a b e => e ▸ ih a i
  | ask x f ih => exact (h x s u t v i).seq fun a b r => by rw [← r.1]; exact ih _ r.2
theorem leaves_served {T : α → Prop} {p : Prog Q R α} (hp : Leaves T p) (k : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)) (s) :
    Leaves (fun r => T r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih _ (hp _) _
end
end Common.Channels
