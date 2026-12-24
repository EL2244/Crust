import LowerBounds.Generic.Dispersed.Proof.Plan
/-! # Runs under related hosts, and private tables -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
variable {Q Z Z' α σ₁ σ₂ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- Two distributions on a value and a state give equal means to tests that agree on related states. -/
def Match (Rel : σ₁ → σ₂ → Prop) (p₁ : PMF (α × σ₁)) (p₂ : PMF (α × σ₂)) : Prop :=
  ∀ (ψ₁ : α × σ₁ → ℝ≥0∞) (ψ₂ : α × σ₂ → ℝ≥0∞), (∀ r t₁ t₂, Rel t₁ t₂ → ψ₁ (r, t₁) = ψ₂ (r, t₂)) → mean p₁ ψ₁ = mean p₂ ψ₂

theorem Match.pure {Rel : σ₁ → σ₂ → Prop} (a : α) {s₁ s₂} (h : Rel s₁ s₂) :
    Match Rel (PMF.pure (a, s₁)) (PMF.pure (a, s₂)) := fun ψ₁ ψ₂ hψ => by
  rw [mean_pure, mean_pure]; exact hψ _ _ _ h
theorem Match.map {β : Type} {Rel : σ₁ → σ₂ → Prop} (l : PMF β) (f : β → α) {g₁ : β → σ₁} {g₂ : β → σ₂}
    (h : ∀ b, Rel (g₁ b) (g₂ b)) : Match Rel (l.map fun b => (f b, g₁ b)) (l.map fun b => (f b, g₂ b)) := fun ψ₁ ψ₂ hψ => by
  rw [mean_map, mean_map]; exact congrArg _ (funext fun b => hψ _ _ _ (h b))

/-- Hosts that match call by call match along each run. -/
theorem Match.run {Rel : σ₁ → σ₂ → Prop} {h₁ : (x : Q) → σ₁ → PMF (R x × σ₁)} {h₂ : (x : Q) → σ₂ → PMF (R x × σ₂)}
    (H : ∀ x s₁ s₂, Rel s₁ s₂ → Match Rel (h₁ x s₁) (h₂ x s₂)) (p : Prog Q R α) {s₁ s₂} (hs : Rel s₁ s₂) :
    Match Rel (lawWith h₁ p s₁) (lawWith h₂ p s₂) := by
  induction p generalizing s₁ s₂ with
  | ret a => exact Match.pure a hs
  | draw l k ih =>
    intro ψ₁ ψ₂ hψ
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun b => ih b hs ψ₁ ψ₂ hψ)
  | ask x k ih =>
    intro ψ₁ ψ₂ hψ
    simp only [lawWith, mean_bind]
    exact H x s₁ s₂ hs _ _ fun r t₁ t₂ ht => ih r ht ψ₁ ψ₂ hψ

/-- Two tables that agree at the two points of a call match, if the relation survives a new entry. -/
theorem Match.ro {W : Type} {Rel : σ₁ → σ₂ → Prop} (ν : PMF W) {o : Option W} {s₁ s₂} {g₁ : W → σ₁} {g₂ : W → σ₂}
    {p₁ : PMF (W × σ₁)} {p₂ : PMF (W × σ₂)} (hs : Rel s₁ s₂) (hg : ∀ v, Rel (g₁ v) (g₂ v))
    (e₁ : p₁ = o.elim (ν.map fun v => (v, g₁ v)) fun v => PMF.pure (v, s₁))
    (e₂ : p₂ = o.elim (ν.map fun v => (v, g₂ v)) fun v => PMF.pure (v, s₂)) : Match Rel p₁ p₂ := by
  subst e₁ e₂
  cases o with
  | none => exact Match.map ν id hg
  | some v => exact Match.pure v hs

/-- The table with one more entry. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z y : Z} (h : y ≠ z) (v : V z) : put T z v y = T y := update_of_ne h ..

theorem ro_elim (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (T z).elim ((ν z).map fun v => (v, put T z v)) fun v => PMF.pure (v, T) := by
  rcases h : T z with _ | v
  exacts [ro_none ν h, ro_some ν h]

/-- The host of a private table beside a host below. -/
def side (g : (z : Z) → τ → PMF (V z × τ)) (ν : (z : Z') → PMF (V' z)) :
    (c : Z ⊕ Z') → Tab V' × τ → PMF (Two V V' c × Tab V' × τ)
  | .inl z, u => (g z u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (u.1 z).elim ((ν z).map fun v => (v, put u.1 z v, u.2)) fun v => PMF.pure (v, u)

theorem under_keeps (g : (z : Z) → τ → PMF (V z × τ)) (ν : (z : Z') → PMF (V' z)) : under g (keeps ν) = side g ν := by
  funext c u
  cases c with
  | inl z => simp only [under, keeps, side, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  | inr z =>
    simp only [under, keeps, side]
    rcases u.1 z with _ | v
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]; rfl

theorem mean_aside (g : (z : Z) → τ → PMF (V z × τ)) (ν : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (t : τ)
    (ψ : α × τ → ℝ≥0∞) :
    mean (lawWith g (aside ν p) t) ψ = mean (lawWith (side g ν) p (fun _ => none, t)) fun r => ψ (r.1, r.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, under_keeps]

/-- The host that answers no call. -/
abbrev nil : (x : Empty) → Unit → PMF ((fun _ => Unit) x × Unit) := Env.closed.answer
theorem pr_closed (p : Game Prop) : Env.closed.Pr p = (mean (lawWith nil p ()) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure _ _)
theorem pr_random (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (Env.random ν).Pr p = (mean (lawWith (ro ν) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure _ _)

/-- A program with no calls leaves each host's state as it is. -/
theorem lawWith_empty (h : (x : Q) → τ → PMF (R x × τ)) (p : Game α) (g : (x : Empty) → Prog Q R ((fun _ => Unit) x)) (t : τ) :
    lawWith h (p.via g) t = (law p).map (·, t) := by
  induction p with
  | ret a => rw [law_ret, PMF.pure_map]; rfl
  | draw l k ih => rw [law_draw, PMF.map_bind]; exact congrArg l.bind (funext ih)
  | ask x k _ => exact x.elim
theorem lawWith_nil (p : Game α) : lawWith nil p () = (law p).map (·, ()) := by
  rw [← lawWith_empty nil p call, via_self]

/-- One place of a uniform list may be drawn again. -/
theorem mean_unif_update {ι K : Type} [DecidableEq ι] [Fintype ι] [Fintype K] [Nonempty K] (i : ι) (G : (ι → K) → ℝ≥0∞) :
    mean (unif (ι → K)) G = mean (unif K) fun k => mean (unif (ι → K)) fun ks => G (update ks i k) := by
  let e : K × (ι → K) ≃ K × (ι → K) := Involutive.toPerm (fun u => (u.2 i, update u.2 i u.1)) fun u => by simp
  have h := mean_unif_equiv e fun u => G u.2
  rw [mean_unif_prod, mean_unif_prod] at h
  exact (h.trans (mean_const (unif K) (mean (unif (ι → K)) G))).symm

end LowerBounds.Generic.Dispersed
