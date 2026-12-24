import ExactSeeds.Robust.Proof.ProgressLogic
/-! # Paths of the coordinator beside a written program of the faulty parties

Each end of positive chance of the game on points is the end of a path of the coordinator on one table of `H'`, on which the program of the faulty
parties reads the same table and the game answers anything. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Many
open Classical Finset Function Common Engine
open Proof.Progress (Rel Path rel_bind path_bind path_map path_call path_pure)

section General
variable {Q Q' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem rel_pure {step : (x : Q) → σ → R x → σ → Prop} {a b : α} {s s' : σ} : Rel step (pure a) s b s' ↔ b = a ∧ s' = s := Iff.rfl
theorem rel_map {step : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R α} {f : α → β} {b : β} {s s' : σ} :
    Rel step (f <$> p) s b s' ↔ ∃ a, Rel step p s a s' ∧ b = f a :=
  (rel_bind (f := fun a => pure (f a))).trans ⟨fun ⟨a, _, h, e, e'⟩ => ⟨a, e' ▸ h, e⟩, fun ⟨a, h, e⟩ => ⟨a, _, h, e, rfl⟩⟩
theorem rel_call {step : (x : Q) → σ → R x → σ → Prop} {x : Q} {y : R x} {s s' : σ} : Rel step (call x) s y s' ↔ step x s y s' :=
  ⟨fun ⟨_, _, e, h, h'⟩ => h ▸ h' ▸ e, fun e => ⟨y, s', e, rfl, rfl⟩⟩
theorem rel_mono {step : (x : Q) → σ → R x → σ → Prop} {step' : (x : Q) → τ → R x → τ → Prop} (φ : σ → τ)
    (h : ∀ x s y s', step x s y s' → step' x (φ s) y (φ s')) {p : Prog Q R α} {a : α} {s s' : σ} (r : Rel step p s a s') :
    Rel step' p (φ s) a (φ s') := by
  induction p generalizing s with
  | ret b => exact ⟨r.1, congrArg φ r.2⟩
  | draw l k ih => exact let ⟨b, r⟩ := r; ⟨b, ih b r⟩
  | ask x k ih => exact let ⟨y, s₁, e, r⟩ := r; ⟨y, φ s₁, h _ _ _ _ e, ih y r⟩
theorem rel_serve {step : (x : Q') → Unit → R' x → Unit → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} {a : α} {s s' : σ}
    (r : Rel step (p.serve h s) () (a, s') ()) : Rel (fun x s y s₁ => Rel step (h x s) () (y, s₁) ()) p s a s' := by
  induction p generalizing s with
  | ret b => exact Prod.mk.inj r.1
  | draw l k ih => exact let ⟨b, r⟩ := r; ⟨b, ih b r⟩
  | ask x k ih =>
    obtain ⟨y, _, r₁, r₂⟩ := (rel_bind (p := h x s) (f := fun r => (k r.1).serve h r.2)).1 r
    exact ⟨y.1, y.2, r₁, ih _ r₂⟩
theorem rel_of_law (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R α} {a : α} {s s' : σ} (m : (a, s') ∈ (lawWith h p s).support) :
    Rel (fun _ _ _ _ => True) p () a () := by
  induction p generalizing s with
  | ret b => exact ⟨congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 m), rfl⟩
  | draw l k ih =>
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ⟨b, ih b m⟩
  | ask x k ih =>
    obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ⟨y.1, (), trivial, ih _ m⟩
/-- The calls of the second family read the table. -/
def reads (T : Tab R') : (x : Q ⊕ Q') → Unit → Two R R' x → Unit → Prop
  | .inl _, _, _, _ => True
  | .inr z, _, y, _ => T z = some y
theorem rel_keeps (ν : (z : Q') → PMF (R' z)) {p : Prog (Q ⊕ Q') (Two R R') α} {a : α} {T T' : Tab R'}
    (r : Rel (fun x s y s₁ => Rel (fun _ _ _ _ => True) (keeps ν x s) () (y, s₁) ()) p T a T') :
    (∀ z y, T z = some y → T' z = some y) ∧ ∀ T'' : Tab R', (∀ z y, T' z = some y → T'' z = some y) → Rel (reads T'') p () a () := by
  induction p generalizing T with
  | ret b => exact ⟨fun _ _ => r.2 ▸ id, fun _ _ => ⟨r.1, rfl⟩⟩
  | draw l k ih => exact let ⟨b, r⟩ := r; ⟨(ih b r).1, fun T'' e => ⟨b, (ih b r).2 T'' e⟩⟩
  | ask x k ih =>
    obtain ⟨y, T₁, e, r⟩ := r
    rcases x with z | z
    · obtain ⟨_, -, e⟩ := rel_map.1 e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact ⟨(ih y r).1, fun T'' e => ⟨y, (), trivial, (ih y r).2 T'' e⟩⟩
    · have : T₁ z = some y ∧ ∀ z y, T z = some y → T₁ z = some y := by
        rcases q : T z with _ | v
        · simp only [keeps, q] at e
          obtain ⟨v, -, e⟩ := rel_map.1 e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          refine ⟨by simp, fun z' y e' => ?_⟩
          have n : z' ≠ z := by
            rintro rfl
            rw [q] at e'
            cases e'
          simp [update_of_ne n, e']
        · simp only [keeps, q] at e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e.1
          exact ⟨q, fun _ _ => id⟩
      exact ⟨fun z y' e => (ih y r).1 z y' (this.2 z y' e), fun T'' e => ⟨y, (), e _ _ ((ih y r).1 _ _ this.1), (ih y r).2 T'' e⟩⟩
theorem rel_each {step : (x : Q) → σ → R x → σ → Prop} {s : σ} : ∀ {n : ℕ} {f : Fin n → Prog Q R α}
    {K : Fin n → α → Prop} {o : Fin n → α} {s' : σ},
    (∀ i y s', Rel step (f i) s y s' → s' = s ∧ K i y) → Rel step (each n f) s o s' → s' = s ∧ ∀ i, K i (o i)
  | 0, _, _, _, _, _, r => ⟨r.2, (·.elim0)⟩
  | n + 1, f, K', o, s', h, r => by
    obtain ⟨y, s₁, r₁, r⟩ := rel_bind.1 r
    obtain ⟨v, s₂, r₂, e, rfl⟩ := rel_bind.1 r
    obtain ⟨rfl, k⟩ := h 0 y s₁ r₁
    obtain ⟨e', k'⟩ := rel_each (f := fun i : Fin n => f i.succ) (K := fun i => K' i.succ) (fun i => h i.succ) r₂
    exact ⟨e', e ▸ Fin.cases k k'⟩
theorem path_each {T : Tab R} : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {o : Fin n → α}, Path T (each n f) o → ∀ i, Path T (f i) (o i)
  | 0, _, _, _ => (·.elim0)
  | n + 1, f, o, r => by
    obtain ⟨y, r₁, r⟩ := path_bind.1 r
    obtain ⟨v, r₂, e⟩ := path_bind.1 r
    exact (show o = _ from e) ▸ Fin.cases r₁ (path_each r₂)
end General

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {E : Rho → Mat} {α : Type}
/-- The answers to the calls of the coordinator: the table for `H'`, anything for the game, and a path of their program for the faulty parties. -/
def hears (H : Bytes → Out) (E : Rho → Mat) (A : G.Cheaters ρ) (T : Tab (Hash.Ans (G := G))) :
    (q : (((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) ⊕ G.Cue ρ) → A.σ →
      Two (Two (Two (World.plain H E).R Hash.Ans) fun _ => G.Answer ρ) (fun _ => G.H → G.Answer ρ) q → A.σ → Prop
  | .inl (.inl (.inl _)), s, _, s' => s' = s
  | .inl (.inl (.inr z)), s, y, s' => T z = some y ∧ s' = s
  | .inl (.inr _), s, _, s' => s' = s
  | .inr q, s, y, s' => Path T (A.act q s) (y, s')
/-- The same for a program that holds both. -/
def joint (H : Bytes → Out) (E : Rho → Mat) (ρ : Rule) (T : Tab (Hash.Ans (G := G))) : (q : ((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) → Unit →
      Two (Two (World.plain H E).R Hash.Ans) (fun _ => G.Answer ρ) q → Unit → Prop
  | .inl (.inr z), _, y, _ => T z = some y
  | _, _, _, _ => True
theorem path_of_joint {T : Tab (Hash.Ans (G := G))} {p : Prog G.Hash Hash.Ans α} {a : α}
    (r : Rel (joint H E ρ T) (p.via fun z => call (R := Two (Two _ Hash.Ans) fun _ => G.Answer ρ) (.inl (.inr z))) () a ()) : Path T p a := by
  induction p with
  | ret b => exact r.1
  | draw l k ih => exact let ⟨b, r⟩ := r; ⟨b, ih b r⟩
  | ask z k ih => exact let ⟨y, _, e, r⟩ := r; ⟨y, e, ih y r⟩
theorem link (A : G.Cheaters ρ) (P : G.Chair ρ H E α) (cap : ℕ) (a : Rho × Mat) (s : Pair) {y : Ends ρ α}
    (m : y ∈ ((World.plain H E).env.law (G.onPoints ρ _ cap a s (beside H E A P))).support) :
    ∃ T x, Rel (hears H E A T) P A.start y.1 x := by
  obtain ⟨e, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨⟨y', e'⟩, m', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  obtain ⟨hid, r⟩ := rel_of_law _ m'
  obtain ⟨⟨y'', T⟩, r, e⟩ := rel_map.1 r
  obtain ⟨⟨b, x⟩, r, e'⟩ := rel_map.1 ((rel_keeps _ (rel_serve _ r)).2 T fun _ _ => id)
  have r' : Rel (joint H E ρ T) (beside H E A P) () b () := rel_mono (fun _ => ()) (by
    rintro ((z | z) | q) s y s' h
    · trivial
    · obtain ⟨v, h, e⟩ := rel_map.1 h
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact rel_call.1 h
    · trivial) (rel_serve _ r)
  obtain ⟨⟨b', x'⟩, r'', e''⟩ := rel_map.1 r'
  refine ⟨T, x', ?_⟩
  have eb : y'.1 = b' := by rw [show y' = y'' from e, e']; exact e''
  refine eb ▸ rel_mono id ?_ (rel_serve _ r'')
  rintro (((z | z) | q) | q) s y s' h
  · exact z.elim
  · obtain ⟨v, h', e⟩ := rel_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨(rel_call.1 h' :), rfl⟩
  · obtain ⟨v, -, e⟩ := rel_map.1 h
    exact (Prod.mk.inj e).2
  · exact path_of_joint h
end ExactSeeds.Robust.Witness.Many
