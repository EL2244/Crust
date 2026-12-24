import Ml87.Glaze.Centred.Game.Proof.Pool.SimTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameLoops` at the constants of ML-DSA-87.
/-! # Loops under a host -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Function Classical
variable {Q Q' α σ τ Ω : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {n : ℕ}

/-- A loop whose passes draw nothing and keep the state. -/
theorem lawWith_each_still {s : σ} {f : Fin n → Prog Q R α} {v : Fin n → α} (hf : ∀ j, lawWith h (f j) s = .pure (v j, s)) :
    lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, lawWith_seq, hf, PMF.pure_bind, ih (v := fun j => v j.succ) fun j => hf j.succ, lawWith_pure]
    exact congrArg (fun x => PMF.pure (x, s)) (Fin.cons_self_tail v)
/-- A loop in which the first pass that reads a cell draws it. -/
theorem lawWith_each_lazy (ν : PMF Ω) (T : Ω → σ) {s : σ} {f : Fin n → Prog Q R α} (reads : Fin n → Prop) (v : Ω → Fin n → α)
    (v₀ : Fin n → α) (after : ∀ ω j, lawWith h (f j) (T ω) = .pure (v ω j, T ω))
    (first : ∀ j, reads j → lawWith h (f j) s = ν.map fun ω => (v ω j, T ω))
    (other : ∀ j, ¬ reads j → lawWith h (f j) s = .pure (v₀ j, s) ∧ ∀ ω, v ω j = v₀ j) (some : ∃ j, reads j) :
    lawWith h (each n f) s = ν.map fun ω => (v ω, T ω) := by
  induction n with
  | zero => exact some.elim fun j => j.elim0
  | succ n ih =>
    rw [each_succ, lawWith_seq]
    by_cases r : reads 0
    · rw [first 0 r, PMF.bind_map]
      refine congrArg ν.bind (funext fun ω => ?_)
      simp only [Function.comp, lawWith_seq, lawWith_each_still (v := fun j => v ω j.succ) fun j => after ω j.succ, PMF.pure_bind,
        lawWith_pure]
      exact congrArg (fun x => PMF.pure (x, T ω)) (Fin.cons_self_tail (v ω))
    · rw [(other 0 r).1, PMF.pure_bind, lawWith_seq, ih (fun j => reads j.succ) (fun ω j => v ω j.succ) (fun j => v₀ j.succ)
        (fun ω j => after ω j.succ) (fun j => first j.succ) (fun j => other j.succ) ((Fin.exists_fin_succ.1 some).resolve_left r),
        PMF.bind_map]
      refine congrArg ν.bind (funext fun ω => congrArg (fun x => PMF.pure (x, T ω)) ?_)
      rw [← (other 0 r).2 ω]; exact Fin.cons_self_tail (v ω)
/-- Two loops whose passes give equal values and keep a relation. -/
theorem coupled_each {Inv : σ → τ → Prop} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α}
    (step : ∀ j s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h (f j) s) (lawWith h' (f' j) t))
    {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h (each n f) s) (lawWith h' (each n f') t) := by
  induction n generalizing s t with
  | zero => exact Coupled.pure ⟨rfl, hs⟩
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
    refine Coupled.bind' (step 0 s t hs) fun r r' e => ?_
    rw [lawWith_seq, lawWith_seq]
    exact Coupled.bind' (ih (fun j => step j.succ) e.2) fun y y' e' => Coupled.pure ⟨by rw [e.1, e'.1], e'.2⟩
/-- A loop that draws nothing, keeps an invariant, and in which pass `j` makes a lasting fact `P j` true. -/
theorem lawWith_each_grow {Inv : σ → Prop} {P : Fin n → σ → Prop} {f : Fin n → Prog Q R α} {K : σ → σ → Prop}
    (refl : ∀ s, K s s) (trans : ∀ a b c, K a b → K b c → K a c) (stays : ∀ j a b, K a b → P j a → P j b)
    (step : ∀ j s, Inv s → ∃ a s', lawWith h (f j) s = .pure (a, s') ∧ Inv s' ∧ K s s' ∧ P j s') {s : σ} (hs : Inv s) :
    ∃ v s', lawWith h (each n f) s = .pure (v, s') ∧ Inv s' ∧ K s s' ∧ ∀ j, P j s' := by
  induction n generalizing s with
  | zero => exact ⟨_, s, rfl, hs, refl s, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨a, s₁, e₁, i₁, k₁, p₁⟩ := step 0 s hs
    obtain ⟨v, s₂, e₂, i₂, k₂, p₂⟩ := ih (fun j => stays j.succ) (fun j => step j.succ) i₁
    exact ⟨Fin.cons a v, s₂, by simp only [each_succ, lawWith_seq, e₁, e₂, PMF.pure_bind, lawWith_pure], i₂, trans _ _ _ k₁ k₂,
      Fin.cases (stays 0 _ _ k₂ p₁) p₂⟩

end Glaze.Game.Hybrid
