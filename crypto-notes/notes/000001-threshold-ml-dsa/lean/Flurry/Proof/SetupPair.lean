import Flurry.Proof.SetupBase
/-! # Two acts under two kernels, with related values -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function
open scoped ENNReal
variable {Q σ σ' τ τ' α α' β β' : Type} {R : Q → Type} {L : Kernel R τ} {L' : Kernel R τ'}
  {Pre Fail : σ × τ → σ' × τ' → Prop}

/-- From states that meet Pre, both acts give values and states that meet Post, or both refuse in states that meet Fail. -/
structure Both (L : Kernel R τ) (L' : Kernel R τ') (Pre : σ × τ → σ' × τ' → Prop) (p : Act σ R α) (p' : Act σ' R α')
    (Post : α → α' → σ × τ → σ' × τ' → Prop) (Fail : σ × τ → σ' × τ' → Prop) : Prop where
  out : ∀ s s', Pre s s' → ∀ (F : (Option α × σ) × τ → ℝ≥0∞) (F' : (Option α' × σ') × τ' → ℝ≥0∞),
    (∀ a a' t t', Post a a' t t' → F ((some a, t.1), t.2) ≤ F' ((some a', t'.1), t'.2)) →
    (∀ t t', Fail t t' → F ((none, t.1), t.2) ≤ F' ((none, t'.1), t'.2)) →
    mean (Flurry.run L (p.run s.1) s.2) F ≤ mean (Flurry.run L' (p'.run s'.1) s'.2) F'
namespace Both
variable {Mid : α → α' → σ × τ → σ' × τ' → Prop} {Post : β → β' → σ × τ → σ' × τ' → Prop}
theorem bind {p : Act σ R α} {p' : Act σ' R α'} {f : α → Act σ R β} {f' : α' → Act σ' R β'} (h : Both L L' Pre p p' Mid Fail)
    (hf : ∀ a a', Both L L' (Mid a a') (f a) (f' a') Post Fail) : Both L L' Pre (p >>= f) (p' >>= f') Post Fail :=
  ⟨fun s s' hs F F' h1 h2 => by
    simp only [act_run_bind, run_bind, mean_bind]
    exact h.1 s s' hs _ _ (fun a a' t t' m => (hf a a').1 t t' m F F' h1 h2) fun t t' m => by simpa using h2 t t' m⟩
theorem pre {Pre' : σ × τ → σ' × τ' → Prop} {p : Act σ R β} {p' : Act σ' R β'} (h : Both L L' Pre' p p' Post Fail)
    (i : ∀ s s', Pre s s' → Pre' s s') : Both L L' Pre p p' Post Fail := ⟨fun s s' hs => h.1 s s' (i s s' hs)⟩
theorem post {Post' : β → β' → σ × τ → σ' × τ' → Prop} {p : Act σ R β} {p' : Act σ' R β'} (h : Both L L' Pre p p' Post' Fail)
    (i : ∀ a a' s s', Post' a a' s s' → Post a a' s s') : Both L L' Pre p p' Post Fail :=
  ⟨fun s s' hs F F' h1 h2 => h.1 s s' hs F F' (fun a a' t t' m => h1 a a' t t' (i a a' t t' m)) h2⟩
/-- A fact that reads no state may be taken out of Pre. -/
theorem fact {c : Prop} {p : Act σ R β} {p' : Act σ' R β'} (h : c → Both L L' Pre p p' Post Fail) :
    Both L L' (fun s s' => Pre s s' ∧ c) p p' Post Fail := ⟨fun s s' hs => (h hs.2).1 s s' hs.1⟩
theorem pure {a : β} {a' : β'} (h : ∀ s s', Pre s s' → Post a a' s s') :
    Both L L' Pre (Pure.pure a) (Pure.pure a') Post Fail := ⟨fun s s' hs F F' h1 _ => by simpa using h1 a a' s s' (h s s' hs)⟩
theorem need (o : Option α) {f : α → Act σ R β} {f' : α → Act σ' R β'} (hn : ∀ s s', Pre s s' → Fail s s')
    (h : ∀ a, o = some a → Both L L' Pre (f a) (f' a) Post Fail) : Both L L' Pre (need o >>= f) (need o >>= f') Post Fail := by
  cases o with
  | none => exact ⟨fun s s' hs F F' _ h2 => by simpa [act_run_bind] using h2 s s' (hn s s' hs)⟩
  | some a => exact h a rfl
theorem test {c c' : Prop} (e : c ↔ c') {f : Unit → Act σ R β} {f' : Unit → Act σ' R β'} (hn : ∀ s s', Pre s s' → Fail s s')
    (h : c → Both L L' Pre (f ()) (f' ()) Post Fail) : Both L L' Pre (test c >>= f) (test c' >>= f') Post Fail := by
  cases propext e
  exact need _ hn fun _ u => h (by by_contra n; simp [n] at u)
theorem get {f : σ → Act σ R β} {f' : σ' → Act σ' R β'}
    (h : ∀ s s', Pre s s' → Both L L' (fun t t' => Pre t t' ∧ t.1 = s.1) (f s.1) (f' s'.1) Post Fail) :
    Both L L' Pre (get >>= f) (get >>= f') Post Fail := ⟨fun s s' hs => (h s s' hs).1 s s' ⟨hs, rfl⟩⟩
theorem last (o : Option α) (hn : ∀ s s', Pre s s' → Fail s s') :
    Both L L' Pre (Flurry.need o) (Flurry.need o) (fun a a' s s' => Pre s s' ∧ a = a') Fail := by
  cases o with
  | none => exact ⟨fun s s' hs F F' _ h2 => by simpa using h2 s s' (hn s s' hs)⟩
  | some a => exact pure (a := a) (a' := a) fun _ _ h => ⟨h, rfl⟩
theorem modify {e : σ → σ} {e' : σ' → σ'} {Post : Unit → Unit → σ × τ → σ' × τ' → Prop}
    (h : ∀ s s', Pre s s' → Post () () (e s.1, s.2) (e' s'.1, s'.2)) : Both L L' Pre (modify e) (modify e') Post Fail :=
  ⟨fun s s' hs F F' h1 _ => by simpa using h1 () () _ _ (h s s' hs)⟩
theorem ite (c : Prop) {_ : Decidable c} {p q : Act σ R β} {p' q' : Act σ' R β'} (h : c → Both L L' Pre p p' Post Fail)
    (h' : ¬ c → Both L L' Pre q q' Post Fail) : Both L L' Pre (if c then p else q) (if c then p' else q') Post Fail := by
  split_ifs with hc; exacts [h hc, h' hc]
/-- Two programs whose runs are images of one distribution. -/
theorem up {γ : Type} {p : Prog Q R β} {p' : Prog Q R β'} (h : ∀ s s', Pre s s' → ∃ (μ : PMF γ) (e : γ → β × τ) (e' : γ → β' × τ'),
    Flurry.run L p s.2 = μ.map e ∧ Flurry.run L' p' s'.2 = μ.map e' ∧
      ∀ x ∈ μ.support, Post (e x).1 (e' x).1 (s.1, (e x).2) (s'.1, (e' x).2)) : Both L L' Pre (up p) (up p') Post Fail :=
  ⟨fun s s' hs F F' h1 _ => by
    obtain ⟨μ, e, e', h2, h3, h4⟩ := h s s' hs
    simp only [up_run, run_map, h2, h3, mean_map]
    exact mean_mono _ fun x hx => h1 _ _ _ _ (h4 x hx)⟩
theorem each {n : ℕ} {f : Fin n → Act σ R α} {f' : Fin n → Act σ' R α'} {E : Fin n → α → α' → Prop}
    (h : ∀ i, Both L L' Pre (f i) (f' i) (fun a a' s s' => Pre s s' ∧ E i a a') Fail) :
    Both L L' Pre (each n f) (each n f') (fun v v' s s' => Pre s s' ∧ ∀ i, E i (v i) (v' i)) Fail := by
  induction n with
  | zero => exact pure fun _ _ h => ⟨h, fun i => i.elim0⟩
  | succ n ih =>
    exact (h 0).bind fun _ _ => fact fun e => (ih fun i => h i.succ).bind fun _ _ => fact fun e' =>
      pure fun _ _ h => ⟨h, Fin.cases e e'⟩
end Both
end Flurry.Setup
