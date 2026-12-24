import Rime.Estimates.Proof.Costs.Tool
open Rime.Estimates.Costs
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs.Assoc
open Classical Function Shared.Games Common
variable {Q Z₀ Z₁ Z₂ α β : Type} {R : Q → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}
def relabel : Prog (Q ⊕ (Z₀ ⊕ Z₁) ⊕ Z₂) (Two R (Two (Two V₀ V₁) V₂)) β → Prog (Q ⊕ Z₀ ⊕ Z₁ ⊕ Z₂) (Two R (Two V₀ (Two V₁ V₂))) β
  | .ret a => .ret a
  | .draw p k => .draw p fun b => relabel (k b)
  | .ask (.inl q) k => .ask (.inl q) fun r => relabel (k r)
  | .ask (.inr (.inl (.inl z))) k => .ask (.inr (.inl z)) fun r => relabel (k r)
  | .ask (.inr (.inl (.inr z))) k => .ask (.inr (.inr (.inl z))) fun r => relabel (k r)
  | .ask (.inr (.inr z)) k => .ask (.inr (.inr (.inr z))) fun r => relabel (k r)
theorem relabel_bind (p : Prog (Q ⊕ (Z₀ ⊕ Z₁) ⊕ Z₂) (Two R (Two (Two V₀ V₁) V₂)) α)
    (f : α → Prog (Q ⊕ (Z₀ ⊕ Z₁) ⊕ Z₂) (Two R (Two (Two V₀ V₁) V₂)) β) :
    relabel (p >>= f) = relabel p >>= fun a => relabel (f a) := by
  show relabel (p.bind f) = (relabel p).bind fun a => relabel (f a)
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => rcases y with q | (z | z) | z <;> exact congrArg _ (funext ih)
theorem right_bind' {p : Prog (Q ⊕ Z₂) (Two R V₂) α} (f : α → Prog (Q ⊕ Z₂) (Two R V₂) β) :
    right (V₀ := V₀) (p >>= f) = right p >>= fun a => right (f a) := by
  show right (p.bind f) = (right p).bind fun a => right (f a)
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => rcases y with q | z <;> exact congrArg _ (funext ih)
theorem right_map' (f : α → β) (p : Prog (Q ⊕ Z₂) (Two R V₂) α) : right (V₀ := V₀) (f <$> p) = f <$> right p :=
  right_bind' (p := p) _
theorem right_right (p : Prog (Q ⊕ Z₂) (Two R V₂) α) :
    right (V₀ := V₀) (right (V₀ := V₁) p) = relabel (right (V₀ := Two V₀ V₁) p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => rcases y with q | z <;> exact congrArg _ (funext ih)
theorem spends_relabel {c : Q → Bool} {p : Prog (Q ⊕ (Z₀ ⊕ Z₁) ⊕ Z₂) (Two R (Two (Two V₀ V₁) V₂)) α} {n : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends (every c) p n P) : Law.Spends (every c) (relabel p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => rcases y with q | (z | z) | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩

section
variable {I Q α I' Q' α' I'' Q'' α'' I''' Q''' α''' δ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {R''' : Q''' → Type} (A : Layer I R α I' R' α') (U : Layer I' R' α' I'' R'' α'') (B : Layer I'' R'' α'' I''' R''' α''')
theorem serve_bind' {Q₁ Q₂ σ γ ζ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} (h : (x : Q₁) → σ → Prog Q₂ R₂ (R₁ x × σ))
    (p : Prog Q₁ R₁ γ) (f : γ → Prog Q₁ R₁ ζ) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 :=
  Law.serve_bind p f s
theorem serve_map' {Q₁ Q₂ σ γ ζ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} (h : (x : Q₁) → σ → Prog Q₂ R₂ (R₁ x × σ))
    (f : γ → ζ) (p : Prog Q₁ R₁ γ) (s : σ) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  show (p >>= fun a => pure (f a)).serve h s = _
  rw [serve_bind']
  rfl
theorem serve_right (q : Prog (Q'' ⊕ U.Z) (Two R'' U.V) δ) (b : B.σ) :
    right (V₀ := A.V) (q.serve (B.inner U.V) b) = relabel ((right (V₀ := A.V) q).serve (B.inner (A.comp U).V) b) := by
  induction q generalizing b with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun x => ih x b)
  | ask y k ih =>
    rcases y with y | w
    · show right (right (B.host y b) >>= fun r => (k r.1).serve (B.inner U.V) r.2) =
        relabel (right (B.host y b) >>= fun r => (right (k r.1)).serve (B.inner (A.comp U).V) r.2)
      rw [right_bind', relabel_bind, right_right]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · exact congrArg _ (funext fun v => ih v b)
theorem inner_assoc (y : Q' ⊕ A.Z) (u : U.σ) (b : B.σ) : (U.comp B).inner A.V y (u, b) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> relabel ((U.inner A.V y u).serve (B.inner (A.comp U).V) b) := by
  rcases y with y | z
  · show right ((fun r => (r.1.1, r.1.2, r.2)) <$> (U.host y u).serve (B.inner U.V) b) = _
    rw [right_map', serve_right A U B]
    rfl
  · rfl
theorem serve_assoc (p : Prog (Q' ⊕ A.Z) (Two R' A.V) δ) (u : U.σ) (b : B.σ) :
    p.serve ((U.comp B).inner A.V) (u, b) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> relabel ((p.serve (U.inner A.V) u).serve (B.inner (A.comp U).V) b) := by
  induction p generalizing u b with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun x => ih x u b)
  | ask y k ih =>
    rw [show (Prog.ask y k).serve ((U.comp B).inner A.V) (u, b) =
      ((U.comp B).inner A.V y (u, b) >>= fun r => (k r.1).serve ((U.comp B).inner A.V) r.2) from rfl,
      show (Prog.ask y k).serve (U.inner A.V) u = (U.inner A.V y u >>= fun r => (k r.1).serve (U.inner A.V) r.2) from rfl,
      inner_assoc A U B]
    erw [serve_bind']
    rw [relabel_bind]
    exact (bind_map_left _ _ _).trans ((congrArg _ (funext fun (a : (Two R' A.V y × U.σ) × B.σ) => ih a.1.1 a.1.2 a.2)).trans
      (_root_.map_bind _ _ _).symm)
theorem spends_host {c : Q''' → Bool} (x : Q) (s : A.σ) (u : U.σ) (b : B.σ) {N : ℕ} {P : R x × A.σ × U.σ × B.σ → ℕ → Prop}
    (h : Law.Spends (every c) (((A.comp U).host x (s, u)).serve (B.inner (A.comp U).V) b) N
      fun r m => P (r.1.1, r.1.2.1, r.1.2.2, r.2) m) :
    Law.Spends (every c) ((A.comp (U.comp B)).host x (s, (u, b))) N P := by
  change Law.Spends _ (((fun r => (r.1.1, r.1.2, r.2)) <$> (A.host x s).serve (U.inner A.V) u).serve (B.inner (A.comp U).V) b) N _ at h
  erw [serve_map'] at h
  show Law.Spends _ ((fun r => (r.1.1, r.1.2, r.2)) <$> (A.host x s).serve ((U.comp B).inner A.V) (u, b)) N P
  rw [serve_assoc A U B]
  exact Law.spends_map.2 (Law.spends_map.2 (spends_relabel ((Law.spends_map.1 h).imp fun _ _ hh => hh)))
end
end Rime.Estimates.Repair.Costs.Assoc
