import Common.Hops.Proof.On
import Common.Hops.Proof.Eval
import Common.Hops.Proof.HiddenBase
import Common.Tools.Law
/-! # General facts for the step to the ideal key -/
noncomputable section
namespace RimeCapped.Keygen.Mix
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q Z Z' α β γ σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- Private oracles beside random oracles are one family of random oracles. -/
theorem lazy_keeps (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V) (T' : Tab V') :
    lazy ν (Prod.fst <$> p.serve (keeps ν') T') T = lazy (laws ν ν') p (beside T T') := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T')
  | ask y k ih =>
    rcases y with z | z
    · show lazy ν (.ask z fun r => Prod.fst <$> (k r).serve (keeps ν') T') T = _
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some (z := Sum.inl z) (T := beside T T') _ h]; exact ih ..
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none (z := Sum.inl z) (T := beside T T') _ h]
        exact congrArg _ (funext fun v => (ih v _ _).trans (congrArg _ (@beside_left _ _ _ _ (_) T T' z v).symm))
    · cases h : T' z with
      | some v =>
        rw [lazy_ask_some (z := Sum.inr z) (T := beside T T') _ h, ← ih]
        simp only [Prog.serve, keeps, h]; rfl
      | none =>
        rw [lazy_ask_none (z := Sum.inr z) (T := beside T T') _ h]
        simp only [Prog.serve, keeps, h]
        exact congrArg (PMF.bind (ν' z)) (funext fun v => (ih v _ _).trans (congrArg _ (@beside_right _ _ _ _ (_) T T' z v).symm))
theorem pr_aside (ν' : (z : Z') → PMF (V' z)) (p : Prog (Bytes ⊕ Z') (Two (fun _ => Out) V') Prop) :
    Pr (aside ν' p) = (lazy (laws (fun _ => unif Out) ν') p (fun _ => none) True).toReal := by
  rw [Pr, law_eq_lazy, aside, lazy_keeps, beside_none]
theorem fixed_via (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (h z), PMF.pure_bind]; exact ih _)
theorem leaves_fixed (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
/-- A route whose calls a host answers by fixed values, with no change of its state. -/
theorem fixed_serve_via (g : (z : Z') → V' z) {H : (x : Q) → τ → Prog Z' V' (R x × τ)} {r : (z : Z) → Prog Q R (V z)} {t : τ}
    {g' : (z : Z) → V z} (h : ∀ z, fixed g ((r z).serve H t) = .pure (g' z, t)) (p : Prog Z V α) :
    fixed g ((p.via r).serve H t) = (fixed g' p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    refine (congrArg (fixed g) (Law.serve_bind ..)).trans ((fixed_bind g _ _).trans ?_)
    rw [h, PMF.pure_bind]; exact ih _

theorem on_le_fixed {I : Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (A : I → Prog Q R α)
    (e : ∀ g, avg (fixed g f) (fun y => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2) ≤
      avg (fixed g f') fun y => val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) (A y.1) y.2) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (e g).trans le_self_add
  simpa [lazy_pure] using this

variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
/-- The left host starts at s₀ and draws a value late, which the right host has drawn at the start. After the draw the states are related, or the left
host has lost. -/
theorem val_le_mix (μ : PMF γ) (s₀ : σ) (t₀ : γ → τ) (bad : σ → Prop) (Rel : σ → τ → Prop)
    (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0) (early : ∀ a, fin a s₀ = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F')
    (first : ∀ x F F', (∀ r, F (r, s₀) ≤ avg μ fun c => F' (r, t₀ c)) → (∀ r s', bad s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s₀) F ≤ avg μ fun c => avg (h' x (t₀ c)) F')
    (p : Prog Q R α) : val h fin p s₀ ≤ avg μ fun c => val h' fin' p (t₀ c) := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  have key (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
    induction p with
    | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
    | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
    | ask x k ih => intro s t r; rw [val_ask, val_ask]; exact step x s t _ _ r (fun r s' b => zero _ s' b) fun r s' t' e => ih r s' t' e
  induction p with
  | ret a => rw [val_ret, early]; exact zero_le
  | draw q k ih => simp only [val_draw]; rw [← Key.avg_comm]; exact avg_le_avg fun b _ => ih b
  | ask x k ih => simp only [val_ask]; exact first x _ _ ih (fun r s' b => zero _ s' b) fun r s' t' e => key _ s' t' e
end RimeCapped.Keygen.Mix
