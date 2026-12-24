import Common.Tools.Law
/-! # Two hosts that answer alike until a bad event

A program served by two hosts that are functions of their states gives, at each path, the same answers until the second
host's state turns bad, which it then stays. So a test on the first run is at most the same test on the second, plus the
chance that the second ends bad. -/
noncomputable section
namespace Refine.Stateless
open Common Classical
open scoped ENNReal

variable {Q Q' β σ τ ν : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → ν → PMF (R' y × ν))
/-- A host that is a function of its state. -/
abbrev fnHost (f : (x : Q) → σ → R x × σ) : (x : Q) → σ → Prog Q' R' (R x × σ) := fun x s => pure (f x s)
variable {f₂ : (x : Q) → τ → R x × τ} {bad : τ → Prop}

theorem serve_fn_ask (f : (x : Q) → σ → R x × σ) (x : Q) (k : R x → Prog Q R β) (s : σ) :
    (Prog.ask x k).serve (fnHost (Q' := Q') (R' := R') f) s = (k (f x s).1).serve (fnHost f) (f x s).2 := rfl

/-- A bad state stays bad along a run. -/
theorem bad_stays (mono : ∀ x t, bad t → bad (f₂ x t).2) (p : Prog Q R β) {t : τ} (ht : bad t) (u : ν) :
    ∀ r ∈ (lawWith g (p.serve (fnHost f₂) t) u).support, bad r.1.2 := by
  induction p generalizing t u with
  | ret b => intro r hr; simp [Prog.serve, lawWith] at hr; subst hr; exact ht
  | draw q k ih =>
    intro r hr
    simp only [Prog.serve, lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨c, -, hr⟩ := hr
    exact ih c ht u r hr
  | ask x k ih => intro r hr; rw [serve_fn_ask] at hr; exact ih _ (mono x t ht) u r hr

/-- **Identical until bad.** -/
theorem mean_couple (f₁ : (x : Q) → σ → R x × σ) (Rel : σ → τ → Prop)
    (mono : ∀ x t, bad t → bad (f₂ x t).2)
    (step : ∀ x s t, Rel s t → ¬ bad t → ¬ bad (f₂ x t).2 → (f₁ x s).1 = (f₂ x t).1 ∧ Rel (f₁ x s).2 (f₂ x t).2)
    (φ₁ : β × σ → ℝ≥0∞) (φ₂ : β × τ → ℝ≥0∞) (h1 : ∀ r, φ₁ r ≤ 1)
    (imp : ∀ b s t, Rel s t → ¬ bad t → φ₁ (b, s) ≤ φ₂ (b, t)) (p : Prog Q R β) {s : σ} {t : τ} (h : Rel s t ∨ bad t)
    (u : ν) : mean (lawWith g (p.serve (fnHost f₁) s) u) (fun r => φ₁ r.1) ≤
      mean (lawWith g (p.serve (fnHost f₂) t) u) (fun r => φ₂ r.1 + ind (bad r.1.2)) := by
  induction p generalizing s t u with
  | ret b =>
    simp only [Prog.serve, lawWith, mean_pure]
    by_cases hb : bad t
    · rw [ind_pos hb]; exact (h1 _).trans le_add_self
    · exact (imp b s t (h.resolve_right hb) hb).trans le_self_add
  | draw q k ih =>
    simp only [Prog.serve, lawWith, mean_bind]
    exact mean_mono _ fun c _ => ih c h u
  | ask x k ih =>
    rw [serve_fn_ask, serve_fn_ask]
    by_cases hb : bad (f₂ x t).2
    · refine (mean_le_one _ fun (r : (β × σ) × ν) => h1 r.1).trans (le_mean _ fun r hr => ?_)
      rw [ind_pos (bad_stays g mono _ hb u r hr)]; exact le_add_self
    · have ht : ¬ bad t := fun b => hb (mono x t b)
      obtain ⟨e, hr⟩ := step x s t (h.resolve_right ht) ht hb
      rw [e]; exact ih _ (.inl hr) u

/-- The same in an environment, for events. -/
theorem pr_couple {Q' : Type} {R' : Q' → Type} (E : Env Q' R') (f₁ : (x : Q) → σ → R x × σ) (Rel : σ → τ → Prop)
    (mono : ∀ x t, bad t → bad (f₂ x t).2)
    (step : ∀ x s t, Rel s t → ¬ bad t → ¬ bad (f₂ x t).2 → (f₁ x s).1 = (f₂ x t).1 ∧ Rel (f₁ x s).2 (f₂ x t).2)
    (E₁ : β × σ → Prop) (E₂ : β × τ → Prop) (imp : ∀ b s t, Rel s t → ¬ bad t → E₁ (b, s) → E₂ (b, t))
    (p : Prog Q R β) {s : σ} {t : τ} (h : Rel s t ∨ bad t) :
    E.law (E₁ <$> p.serve (fnHost f₁) s) True ≤
      E.law (E₂ <$> p.serve (fnHost f₂) t) True + E.law ((bad ·.2) <$> p.serve (fnHost f₂) t) True := by
  simp only [Env.law_true, mean_lawWith_map, ← mean_add]
  refine mean_mono _ fun u _ => ?_
  exact mean_couple E.answer f₁ Rel mono step (fun r => ind (E₁ r)) (fun r => ind (E₂ r)) (fun _ => ind_le_one _)
    (fun b s t hr hb => ind_mono (imp b s t hr hb)) p h u

end Refine.Stateless
