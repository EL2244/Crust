import Graupel.Proof.UpTool
/-! # One-sided simulations between distributions -/
noncomputable section
namespace Graupel.Falls
open Classical Function Common Common.Hop Graupel.Proof
open scoped ENNReal
variable {α β α' β' γ : Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p : PMF α} {p' : PMF β}

/-- Each test of p lies below each test of p' that dominates it along Rel. -/
def Sim (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F a ≤ F' b) → avg p F ≤ avg p' F'
namespace Sim
theorem mono {R₀ : α → β → Prop} (c : Sim R₀ p p') (h : ∀ a b, R₀ a b → Rel a b) : Sim Rel p p' :=
  fun F F' l => c F F' fun a b r => l a b (h a b r)
theorem pure {a : α} {b : β} (r : Rel a b) : Sim Rel (.pure a) (.pure b) := fun F F' l => by
  rw [avg_pure, avg_pure]; exact l a b r
theorem all (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b) : Sim Rel p p' := fun _ F' l =>
  (avg_le_avg fun a ha => (avg_const p' _).ge.trans (avg_le_avg fun b hb => l a b (h a ha b hb))).trans (avg_const p (avg p' F')).le
theorem same (p : PMF α) {Rel : α → α → Prop} (h : ∀ a ∈ p.support, Rel a a) : Sim Rel p p :=
  fun _ _ l => avg_le_avg fun a ha => l a a (h a ha)
theorem bind {f : α → PMF α'} {f' : β → PMF β'} (c : Sim Rel p p') (k : ∀ a b, Rel a b → Sim Rel' (f a) (f' b)) :
    Sim Rel' (p.bind f) (p'.bind f') := fun F F' l => by
  rw [avg_bind, avg_bind]; exact c _ _ fun a b r => k a b r F F' l
/-- The same draw on both sides. -/
theorem draw (p : PMF α) {f : α → PMF α'} {f' : α → PMF β'} (k : ∀ a ∈ p.support, Sim Rel' (f a) (f' a)) :
    Sim Rel' (p.bind f) (p.bind f') := fun F F' l => by
  rw [avg_bind, avg_bind]; exact avg_le_avg fun a h => k a h F F' l
theorem left {f : α → PMF α'} {q : PMF β'} (k : ∀ a ∈ p.support, Sim Rel' (f a) q) : Sim Rel' (p.bind f) q := fun F F' l => by
  rw [avg_bind]; exact (avg_le_avg fun a h => k a h F F' l).trans (avg_const ..).le
theorem right {f : β → PMF β'} {q : PMF α'} (k : ∀ b ∈ p'.support, Sim Rel' q (f b)) : Sim Rel' q (p'.bind f) := fun F F' l => by
  rw [avg_bind]; exact (avg_const ..).ge.trans (avg_le_avg fun a h => k a h F F' l)
theorem map {f : α → α'} {f' : β → β'} (c : Sim (fun a b => Rel' (f a) (f' b)) p p') : Sim Rel' (p.map f) (p'.map f') :=
  c.bind fun _ _ r => pure r
/-- The support of the left side may be used. -/
theorem supp (c : Sim Rel p p') : Sim (fun a b => a ∈ p.support ∧ Rel a b) p p' := fun F F' l => by
  refine le_trans (avg_le_avg fun a h => ?_) (c (fun a => if a ∈ p.support then F a else 0) F' fun a b r => ?_)
  · rw [if_pos h]
  · split_ifs with h; exacts [l a b ⟨h, r⟩, zero_le]
/-- Uniform draws that a bijection joins. -/
theorem equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) {f : α → PMF α'} {f' : β → PMF β'}
    (k : ∀ a, Sim Rel' (f a) (f' (e a))) : Sim Rel' ((unif α).bind f) ((unif β).bind f') := by
  have : (unif β).bind f' = (unif α).bind fun a => f' (e a) := (Reprogram.unif_equiv e f').symm
  rw [this]; exact draw _ fun a _ => k a
theorem congr {q : PMF α} {q' : PMF β} (c : Sim Rel q q') (e : p = q) (e' : p' = q') : Sim Rel p p' := e ▸ e' ▸ c
end Sim

/-- Equal replies with related states, or a state on the left that has lost. -/
def Along {ρ σ τ : Type} (Rel : σ → τ → Prop) (dead : σ → Prop) (a : ρ × σ) (b : ρ × τ) : Prop := dead a.2 ∨ a.1 = b.1 ∧ Rel a.2 b.2
theorem worth_le {I Q : Type} {R : Q → Type} (M M' : Up.Fix I R α) (Rel : M.σ → M'.σ → Prop) (dead : M.σ → Prop)
    (stay : ∀ x s, dead s → ∀ r ∈ (M.host x s).support, dead r.2) (lost : ∀ a s, dead s → M.fin a s = 0)
    (first : Sim (Along Rel dead) M.first M'.first) (step : ∀ x s t, Rel s t → ¬ dead s → Sim (Along Rel dead) (M.host x s) (M'.host x t))
    (last : ∀ a s t, Rel s t → ¬ dead s → M.fin a s ≤ M'.fin a t) (A) : M.worth A ≤ M'.worth A := by
  have use {ρ : Type} {F : ρ × M.σ → ℝ≥0∞} {F' : ρ × M'.σ → ℝ≥0∞} (l : ∀ r s t, Rel s t → F (r, s) ≤ F' (r, t))
      (z : ∀ r s, dead s → F (r, s) = 0) (a b) (h : Along Rel dead a b) : F a ≤ F' b := by
    rcases a with ⟨r, s⟩; rcases b with ⟨r', t⟩
    rcases h with d | ⟨rfl, h⟩; exacts [(z r s d).trans_le zero_le, l _ s t h]
  refine Up.Fix.le M M' Rel dead stay lost (fun F F' l z => first F F' (use l z)) (fun x s t F F' r l z => ?_) (fun a s t r => ?_) A
  · by_cases d : dead s
    · exact (avg_le_avg fun r h => (z r.1 r.2 (stay x s d r h)).le).trans ((avg_const ..).trans_le zero_le)
    · exact step x s t r d F F' (use l z)
  · by_cases d : dead s; exacts [(lost a s d).trans_le zero_le, last a s t r d]
end Graupel.Falls
