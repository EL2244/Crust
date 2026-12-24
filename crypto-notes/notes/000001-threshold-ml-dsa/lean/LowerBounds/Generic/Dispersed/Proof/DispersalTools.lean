import LowerBounds.Generic.Dispersed.Proof.Plan
import LowerBounds.Generic.Proof.Smudge
/-! # Tools for the dispersal: two hosts along a run, smudging as a mean, and programs with no calls -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Dispersal
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal BigOperators
variable {Q Q' α β σ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type}

theorem mean_law_bind (p : Game α) (f : α → Game β) (g : β → ℝ≥0∞) :
    mean (law (p >>= f)) g = mean (law p) fun a => mean (law (f a)) g := by rw [law_bind, mean_bind]
theorem mean_law_map (p : Game α) (f : α → β) (g : β → ℝ≥0∞) : mean (law (f <$> p)) g = mean (law p) fun a => g (f a) := by
  rw [law_map, mean_map]
theorem mean_law_pure (a : α) (g : α → ℝ≥0∞) : mean (law (pure a : Game α)) g = g a := by rw [law_pure, mean_pure]
theorem pr_eq (p : Game Prop) : Env.closed.Pr p = (mean (law p) ind).toReal := by rw [mean_ind_true]; rfl

/-- Two hosts that keep a relation, at a loss of `δ` for each marked call. -/
theorem rel_le (o : Q → Bool) (h₁ : (x : Q) → σ₁ → Game (R x × σ₁)) (h₂ : (x : Q) → σ₂ → Game (R x × σ₂))
    (Rel : σ₁ → σ₂ → Prop) (δ : ℝ≥0∞)
    (step : ∀ x s₁ s₂, Rel s₁ s₂ → ∀ (φ₁ : R x × σ₁ → ℝ≥0∞) (φ₂ : R x × σ₂ → ℝ≥0∞) (c : ℝ≥0∞), (∀ r, φ₁ r ≤ 1) →
      (∀ r t₁ t₂, Rel t₁ t₂ → φ₁ (r, t₁) ≤ φ₂ (r, t₂) + c) →
      mean (law (h₁ x s₁)) φ₁ ≤ mean (law (h₂ x s₂)) φ₂ + c + (o x).toNat * δ)
    {φ₁ : α × σ₁ → ℝ≥0∞} {φ₂ : α × σ₂ → ℝ≥0∞} (one : ∀ r, φ₁ r ≤ 1)
    (ends : ∀ a t₁ t₂, Rel t₁ t₂ → φ₁ (a, t₁) ≤ φ₂ (a, t₂))
    (p : Prog Q R α) {n : ℕ} (hp : p.Calls o n) {s₁ : σ₁} {s₂ : σ₂} (hs : Rel s₁ s₂) :
    mean (law (p.serve h₁ s₁)) φ₁ ≤ mean (law (p.serve h₂ s₂)) φ₂ + n * δ := by
  induction p using Prog.induction_do generalizing n s₁ s₂ with
  | hp a => simp only [serve_pure, mean_law_pure]; exact (ends a _ _ hs).trans le_self_add
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_law_bind, law_sample]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hp b) hs
  | hc x k ih =>
    simp only [serve_seq, serve_call, mean_law_bind]
    refine (step x s₁ s₂ hs _ (fun r => mean (law ((k r.1).serve h₂ r.2)) φ₂) ((n - (o x).toNat : ℕ) * δ)
      (fun r => mean_le_one _ one) fun r t₁ t₂ ht => ih r (hp.2 r) ht).trans (le_of_eq ?_)
    rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]

/-- Smudging, for means. -/
theorem smudge_mean {m : ℕ} (B : ℕ) (a : Fin m → ℤ) (G : (Fin m → ℤ) → ℝ≥0∞) (hG : ∀ u, G u ≤ 1) {δ : ℝ}
    (hδ : ∑ ν, ((a ν).natAbs : ℝ) ≤ δ * (2 * B + 1)) :
    mean (unif (Fin m → Fin (2 * B + 1))) (fun e => G fun ν => ((e ν).val : ℤ) - B + a ν) ≤
      mean (unif (Fin m → Fin (2 * B + 1))) (fun e => G fun ν => ((e ν).val : ℤ) - B) + .ofReal δ := by
  have fin : ∀ u, G u ≠ ⊤ := fun u => ne_top_of_le_ne_top ENNReal.one_ne_top (hG u)
  have h := LowerBounds.Generic.smudge B a (fun u => (G u).toReal) fun u =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hG u)⟩
  have e : ∀ g : (Fin m → Fin (2 * B + 1)) → Fin m → ℤ, (mean (unif _) fun e => G (g e)).toReal =
      𝔼 e : Fin m → Fin (2 * B + 1), (G (g e)).toReal := fun g => by
    rw [mean_unif, expect_eq_sum_div_card, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => fin _,
      ENNReal.toReal_natCast, card_univ]
  have pos : (0 : ℝ) < 2 * B + 1 := by positivity
  have hd : ∑ ν, ((a ν).natAbs : ℝ) / (2 * B + 1) ≤ δ := by rw [← sum_div, div_le_iff₀ pos]; exact hδ
  have d0 : 0 ≤ δ := (sum_nonneg fun _ _ => by positivity).trans hd
  rw [← ENNReal.ofReal_toReal (mean_ne_top _ fun e => hG _), ← ENNReal.ofReal_toReal
    (a := mean (unif (Fin m → Fin (2 * B + 1))) fun e => G fun ν => ((e ν).val : ℤ) - B) (mean_ne_top _ fun e => hG _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg d0, e, e]
  exact ENNReal.ofReal_le_ofReal (h.trans (add_le_add le_rfl hd))

theorem via_elim_via (p : Game α) {Q'' : Type} {R'' : Q'' → Type} (g : (x : Empty) → Prog Q R Unit)
    (g' : (y : Q) → Prog Q'' R'' (R y)) : (p.via g).via g' = p.via (·.elim) := by
  rw [via_via]; exact congrArg (p.via ·) (funext fun x => x.elim)
theorem serve_elim (p : Game α) (g : (x : Empty) → Prog Q R Unit) (h : (x : Q) → σ → Game (R x × σ)) (s : σ) :
    (p.via g).serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k _ => exact x.elim
theorem elim_calls (p : Game α) (g : (x : Empty) → Prog Q R Unit) (o : Q → Bool) (m : ℕ) : (p.via g).Calls o m := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k _ => exact x.elim

/-- A table with one more value. -/
def put {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne {Z : Type} {V : Z → Type} (T : Tab V) {z z' : Z} (v : V z) (h : z' ≠ z) : put T z v z' = T z' := update_of_ne h ..
theorem bind_swap (h : (x : Q) → σ₁ × σ₂ → Game (R x × σ₁ × σ₂)) (h' : (x : Q) → σ₂ × σ₁ → Game (R x × σ₂ × σ₁))
    (e : ∀ x u, (fun r => (r.1, r.2.swap)) <$> h x u = h' x u.swap) (p : Prog Q R α) (s : σ₁) (t : σ₂)
    (f : α × σ₂ × σ₁ → Game β) : (p.serve h (s, t) >>= fun a => f (a.1, a.2.swap)) = p.serve h' (t, s) >>= f := by
  rw [show (t, s) = Prod.swap (s, t) from rfl, ← serve_abs Prod.swap e, bind_map_left]
/-- A look into a table of values that are drawn at their first use. -/
def look {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : Prog Q R (V z × Tab V) :=
  match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, put T z v)) <$> sample (ν z)
theorem keeps_inr {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    keeps (V := R) ν (.inr z) T = look ν z T := by
  unfold keeps look; rfl
theorem keeps_inl {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (y : Q) (T : Tab V) :
    keeps (V := R) ν (.inl y) T = (·, T) <$> call y := rfl
theorem look_serve {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : (look ν z T).serve h s = (·, s) <$> look ν z T := by
  unfold look; split <;> simp
theorem look_calls {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (o : Q → Bool) (m : ℕ) :
    (look ν z T : Prog Q R _).Calls o m := by
  unfold look; split
  · trivial
  · exact (Prog.Calls.sample _ _).map

end LowerBounds.Generic.Dispersed.Dispersal
