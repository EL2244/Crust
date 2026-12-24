import Common.Threshold.Proof.Tools
/-! # A simulation lemma for hosts

Two hosts answer the same program. While a relation holds between their states and no bad event has happened, each
answer of the first is one part of a joint program whose other part is the answer of the second. Then the first run
ends in a true result at most as often as the second, on the runs that stay clear of the bad event. This is the step
by which a reduction that runs some machines itself is shown to play the game that it claims to play. -/
noncomputable section
namespace Common
open Classical Function
variable {Q Q' α β γ σ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type}

theorem Prog.map_ret (j : α → β) (a : α) : (j <$> (Prog.ret a : Prog Q R α)) = .ret (j a) := rfl
theorem Prog.map_bind' (j : β → γ) (p : Prog Q R α) (k : α → Prog Q R β) :
    (j <$> p.bind k) = p.bind fun a => j <$> k a := by
  simp only [Prog.map_eq, Prog.bind_assoc]
theorem Prog.bind_map' (j : α → β) (p : Prog Q R α) (k : β → Prog Q R γ) :
    (j <$> p).bind k = p.bind fun a => k (j a) := by
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
/-- A program served by one host, then by a second, is the program served by the two hosts joined. -/
theorem Prog.serve_serve {Q'' : Type} {R'' : Q'' → Type} (h₁ : (x : Q) → σ₁ → Prog Q' R' (R x × σ₁))
    (h₂ : (x : Q') → σ₂ → Prog Q'' R'' (R' x × σ₂)) (p : Prog Q R α) (s₁ : σ₁) (s₂ : σ₂) :
    (p.serve h₁ s₁).serve h₂ s₂ = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (h₁ x s.1).serve h₂ s.2) (s₁, s₂) := by
  induction p generalizing s₁ s₂ with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, ih]; rfl
  | ask x k ih =>
    simp only [Prog.serve, Prog.serve_bind, ih, Prog.map_bind', Prog.bind_map']

/-- The result is never true, whatever host answers the calls. -/
def Prog.Never (p : Prog Q R Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), (lawWith h p s).toOuterMeasure {x | x.1} = 0
namespace Prog.Never
theorem le {p : Prog Q R Prop} (n : p.Never) (q : Prog Q R Prop) : p.Le q := fun σ h s => by rw [n σ h s]; exact zero_le
theorem ret {P : Prop} (hP : ¬ P) : (Prog.ret P : Prog Q R Prop).Never := fun σ h s => by
  simp [lawWith, PMF.toOuterMeasure_pure_apply, hP]
theorem bind {p : Prog Q R α} {k : α → Prog Q R Prop} (hk : Leaves (fun a => (k a).Never) p) : (p.bind k).Never := by
  induction p with
  | ret a => exact hk
  | draw p f ih => intro σ h s; simp only [Prog.bind, lawWith, PMF.toOuterMeasure_bind_apply]
                   exact ENNReal.tsum_eq_zero.2 fun b => by rw [ih b (hk b) σ h s, mul_zero]
  | ask x f ih => intro σ h s; simp only [Prog.bind, lawWith, PMF.toOuterMeasure_bind_apply]
                  exact ENNReal.tsum_eq_zero.2 fun r => by rw [ih r.1 (hk r.1) σ h r.2, mul_zero]
end Prog.Never

namespace Prog.Le
theorem draw {β : Type} (d : PMF β) {k k' : β → Prog Q R Prop} (hk : ∀ b, (k b).Le (k' b)) :
    (Prog.draw d k).Le (.draw d k') := fun σ h s => by
  simp only [lawWith, PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (hk b σ h s) _
theorem ask (x : Q) {k k' : R x → Prog Q R Prop} (hk : ∀ r, (k r).Le (k' r)) : (Prog.ask x k).Le (.ask x k') :=
  fun σ h s => by
    simp only [lawWith, PMF.toOuterMeasure_bind_apply]
    exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hk r.1 σ h r.2) _
/-- Two continuations compared on the results that the first program can give. -/
theorem bind_leaves {P : α → Prop} {p : Prog Q R α} {k k' : α → Prog Q R Prop} (hp : Leaves P p)
    (hk : ∀ a, P a → (k a).Le (k' a)) : (p.bind k).Le (p.bind k') := by
  induction p with
  | ret a => exact hk a hp
  | draw d f ih => exact Prog.Le.draw d fun b => ih b (hp b)
  | ask x f ih => exact Prog.Le.ask x fun r => ih r (hp r)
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

/-- The simulation lemma. The two answers may differ once the bad event has happened. -/
theorem Prog.Le.serve_sim (h₁ : (x : Q) → σ₁ → Prog Q' R' (R x × σ₁)) (h₂ : (x : Q) → σ₂ → Prog Q' R' (R x × σ₂))
    (Rel : σ₁ → σ₂ → Prop) (Bad : σ₁ → Prop)
    (agree : ∀ x s₁ s₂, Rel s₁ s₂ → ¬ Bad s₁ → ∃ P : Prog Q' R' ((R x × σ₁) × (R x × σ₂)),
      h₁ x s₁ = Prod.fst <$> P ∧ h₂ x s₂ = Prod.snd <$> P ∧
      Leaves (fun r => (r.1.1 = r.2.1 ∧ Rel r.1.2 r.2.2) ∨ Bad r.1.2) P)
    (stay : ∀ x s₁, Bad s₁ → Leaves (fun r => Bad r.2) (h₁ x s₁))
    (K₁ : α → σ₁ → Prog Q' R' Prop) (K₂ : α → σ₂ → Prog Q' R' Prop)
    (hK : ∀ a s₁ s₂, Rel s₁ s₂ → ¬ Bad s₁ → (K₁ a s₁).Le (K₂ a s₂)) (hB : ∀ a s₁, Bad s₁ → (K₁ a s₁).Never)
    (p : Prog Q R α) (s₁ : σ₁) (s₂ : σ₂) (hs : Rel s₁ s₂ ∨ Bad s₁) :
    ((p.serve h₁ s₁).bind fun r => K₁ r.1 r.2).Le ((p.serve h₂ s₂).bind fun r => K₂ r.1 r.2) := by
  induction p generalizing s₁ s₂ with
  | ret a =>
    by_cases hb : Bad s₁
    · exact (hB a s₁ hb).le _
    · exact hK a s₁ s₂ (hs.resolve_right hb) hb
  | draw d f ih => exact Prog.Le.draw d fun b => ih b s₁ s₂ hs
  | ask x f ih =>
    by_cases hb : Bad s₁
    · exact (Prog.Never.bind ((Leaves.serve h₁ stay (.ask x f) s₁ hb).mono fun r hr => hB r.1 r.2 hr)).le _
    · obtain ⟨P, e₁, e₂, hP⟩ := agree x s₁ s₂ (hs.resolve_right hb) hb
      simp only [Prog.serve, e₁, e₂, Prog.bind_map', Prog.bind_assoc]
      refine Prog.Le.bind_leaves hP fun r hr => ?_
      rcases hr with ⟨e, hr⟩ | hr
      · rw [← e]; exact ih r.1.1 r.1.2 r.2.2 (.inl hr)
      · exact (Prog.Never.bind ((Leaves.serve h₁ stay _ _ hr).mono fun r' hr' => hB r'.1 r'.2 hr')).le _
end Common
