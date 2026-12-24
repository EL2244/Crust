import Nunatak.Engine.Proof.Hosts.Tools
import Common.Tools.Same
/-! # Hop A2: draws that a program defers

A program `p₁` starts from a state drawn from `μ`, and a program `p₂` ends with a draw by `lift`. `Cpl` says that under one
host both give each test that is zero on dead results the same mean. The rules below follow the shape of a program in `do`
notation, so that a step of two engines is compared part by part. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Engine.Hosts
open scoped ENNReal

variable {Q τ σ σ' α β₁ β₂ γ₁ γ₂ : Type} {R : Q → Type}

/-- **Deferred draws in one step.** Under the host `g`, a draw from `μ` followed by `p₁` gives each test that is zero on
dead results the mean that `p₂` followed by a draw by `lift` gives it. -/
def Cpl (g : (y : Q) → τ → PMF (R y × τ)) (μ : PMF σ) (p₁ : σ → Prog Q R β₁) (p₂ : Prog Q R β₂) (lift : β₂ → PMF β₁)
    (Dead : β₁ → Prop) : Prop :=
  ∀ (T : τ) (Φ : β₁ × τ → ℝ≥0∞), (∀ r, Dead r.1 → Φ r = 0) →
    mean μ (fun s => mean (lawWith g (p₁ s) T) Φ) = mean (lawWith g p₂ T) fun r => mean (lift r.1) fun b => Φ (b, r.2)

namespace Cpl
variable {g : (y : Q) → τ → PMF (R y × τ)} {μ : PMF σ} {lift : β₂ → PMF β₁} {Dead : β₁ → Prop}

theorem mean_zero {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = 0) : mean p f = 0 := by
  rw [mean_congr p h, mean_const]

/-- Both programs end at once, and the draw at the end is the image of the draw at the start. -/
theorem pure {f : σ → β₁} {b : β₂} (h : μ.map f = lift b) : Cpl g μ (fun s => Pure.pure (f s)) (Pure.pure b) lift Dead := by
  intro T Φ _
  simp only [lawWith_pure, mean_pure]
  rw [← h, mean_map]

/-- Both programs end dead. -/
theorem dead {p₁ : σ → Prog Q R β₁} {p₂ : Prog Q R β₂} (h₁ : ∀ s, Leaves Dead (p₁ s))
    (h₂ : Leaves (fun b => ∀ b' ∈ (lift b).support, Dead b') p₂) : Cpl g μ p₁ p₂ lift Dead := by
  intro T Φ hΦ
  rw [mean_zero μ fun s _ => mean_zero _ fun r hr => hΦ r (lawWith_leaves (h₁ s) T r hr),
    mean_zero _ fun r hr => mean_zero _ fun b hb => hΦ _ (lawWith_leaves h₂ T r hr b hb)]

/-- Both programs start with one program that reads no drawn value. -/
theorem shared (q : Prog Q R α) {k₁ : α → σ → Prog Q R β₁} {k₂ : α → Prog Q R β₂}
    (h : ∀ a, Cpl g μ (k₁ a) (k₂ a) lift Dead) : Cpl g μ (fun s => q >>= fun a => k₁ a s) (q >>= k₂) lift Dead := by
  intro T Φ hΦ
  simp only [lawWith_seq, mean_bind]
  rw [mean_comm]
  exact mean_congr _ fun r _ => h r.1 r.2 Φ hΦ

/-- The same, with what the shared program's results meet. -/
theorem shared_of {q : Prog Q R α} {Post : α → Prop} (hq : Leaves Post q) {k₁ : α → σ → Prog Q R β₁} {k₂ : α → Prog Q R β₂}
    (h : ∀ a, Post a → Cpl g μ (k₁ a) (k₂ a) lift Dead) :
    Cpl g μ (fun s => q >>= fun a => k₁ a s) (q >>= k₂) lift Dead := by
  intro T Φ hΦ
  simp only [lawWith_seq, mean_bind]
  rw [mean_comm]
  exact mean_congr _ fun r hr => h r.1 (lawWith_leaves hq T r hr) r.2 Φ hΦ

/-- The first program ends at once, and the second draws and ends. -/
theorem pure_draw {f : σ → β₁} {ν : PMF α} {b : α → β₂} (h : μ.map f = ν.bind fun a => lift (b a)) :
    Cpl g μ (fun s => Pure.pure (f s)) (sample ν >>= fun a => Pure.pure (b a)) lift Dead := by
  intro T Φ _
  simp only [lawWith_sample_seq, lawWith_pure, mean_pure, mean_bind]
  rw [← mean_map μ f fun b => Φ (b, T), h, mean_bind]

/-- Two parts in turn. -/
theorem bind {q₁ : σ → Prog Q R γ₁} {q₂ : Prog Q R γ₂} {lift₀ : γ₂ → PMF γ₁} {Post : γ₂ → Prop}
    {k₁ : γ₁ → Prog Q R β₁} {k₂ : γ₂ → Prog Q R β₂} (hq : Cpl g μ q₁ q₂ lift₀ fun _ => False) (hp : Leaves Post q₂)
    (hk : ∀ b, Post b → Cpl g (lift₀ b) k₁ (k₂ b) lift Dead) :
    Cpl g μ (fun s => q₁ s >>= k₁) (q₂ >>= k₂) lift Dead := by
  intro T Φ hΦ
  simp only [lawWith_seq, mean_bind]
  rw [hq T (fun r => mean (lawWith g (k₁ r.1) r.2) Φ) fun _ h => h.elim]
  exact mean_congr _ fun r hr => hk r.1 (lawWith_leaves hp T r hr) r.2 Φ hΦ

/-- A start drawn as an image. -/
theorem map {ν : PMF σ'} {f : σ' → σ} {p₁ : σ → Prog Q R β₁} {p₂ : Prog Q R β₂}
    (h : Cpl g ν (fun s => p₁ (f s)) p₂ lift Dead) : Cpl g (ν.map f) p₁ p₂ lift Dead := by
  intro T Φ hΦ
  rw [mean_map]; exact h T Φ hΦ
theorem of_map {ν : PMF σ'} {f : σ' → σ} {p₁ : σ → Prog Q R β₁} {p₂ : Prog Q R β₂}
    (h : Cpl g (ν.map f) p₁ p₂ lift Dead) : Cpl g ν (fun s => p₁ (f s)) p₂ lift Dead := by
  intro T Φ hΦ
  rw [← h T Φ hΦ, mean_map]

/-- The first program may change to one of the same law on the support of the start. -/
theorem same {p₁ p₁' : σ → Prog Q R β₁} {p₂ : Prog Q R β₂} (e : ∀ s ∈ μ.support, (p₁ s).Same (p₁' s))
    (h : Cpl g μ p₁' p₂ lift Dead) : Cpl g μ p₁ p₂ lift Dead := by
  intro T Φ hΦ
  rw [← h T Φ hΦ]
  exact mean_congr _ fun s hs => by rw [e s hs _ g T]
theorem eq_on {p₁ p₁' : σ → Prog Q R β₁} {p₂ : Prog Q R β₂} (e : ∀ s ∈ μ.support, p₁ s = p₁' s)
    (h : Cpl g μ p₁' p₂ lift Dead) : Cpl g μ p₁ p₂ lift Dead := same (fun s hs => .of_eq (e s hs)) h
/-- The second program may change to one of the same law. -/
theorem same_right {p₁ : σ → Prog Q R β₁} {p₂ p₂' : Prog Q R β₂} (e : p₂.Same p₂') (h : Cpl g μ p₁ p₂' lift Dead) :
    Cpl g μ p₁ p₂ lift Dead := by
  intro T Φ hΦ
  rw [h T Φ hΦ, e _ g T]

/-- A draw that the first program makes at its start joins the draw of the start. -/
theorem draw_left {κ : σ → PMF σ'} {p₁ : σ' → Prog Q R β₁} {p₂ : Prog Q R β₂}
    (h : Cpl g (μ.bind κ) p₁ p₂ lift Dead) : Cpl g μ (fun s => sample (κ s) >>= p₁) p₂ lift Dead := by
  intro T Φ hΦ
  rw [← h T Φ hΦ, mean_bind]
  simp only [lawWith_sample_seq, mean_bind]

/-- A draw that the second program makes at its start comes out of the draw of the start. -/
theorem draw_right (ν : PMF α) {μ' : α → PMF σ} {p₁ : σ → Prog Q R β₁} {k₂ : α → Prog Q R β₂}
    (h : ∀ a, Cpl g (μ' a) p₁ (k₂ a) lift Dead) : Cpl g (ν.bind μ') p₁ (sample ν >>= k₂) lift Dead := by
  intro T Φ hΦ
  simp only [lawWith_sample_seq, mean_bind]
  exact mean_congr _ fun a _ => h a T Φ hΦ
end Cpl
end Nunatak.Engine.SimHop
