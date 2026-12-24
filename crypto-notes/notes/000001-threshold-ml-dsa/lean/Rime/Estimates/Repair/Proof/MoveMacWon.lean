import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Common
open scoped ENNReal
variable {I Q α β Z σ τ υ : Type} {R : Q → Type} {V : Z → Type}

section Val
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
  {fin' : α → τ → ℝ≥0∞}
theorem avg_add (p : PMF β) (F F' : β → ℝ≥0∞) : avg p (fun b => F b + F' b) = avg p F + avg p F' := mean_add p F F'
theorem val_won (Won : τ → Prop) (won_fin : ∀ a t, Won t → 1 ≤ fin' a t)
    (stay : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2) (p : Prog Q R α) : ∀ t, Won t → 1 ≤ val h' fin' p t := by
  induction p with
  | ret a => intro t w; rw [val_ret]; exact won_fin a t w
  | draw q k ih => intro t w; rw [val_draw]; exact (avg_const q 1).symm.le.trans (avg_le_avg fun b _ => ih b t w)
  | ask x k ih =>
    intro t w; rw [val_ask]
    exact (avg_const _ 1).symm.le.trans (avg_le_avg fun r hr => ih r.1 r.2 (stay x t w r hr))
theorem val_le_won (Rel : σ → τ → Prop) (Won : τ → Prop) (one : ∀ a s, fin a s ≤ 1)
    (won_fin : ∀ a t, Won t → 1 ≤ fin' a t) (stay : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2)
    (last : ∀ a s t, Rel s t → ¬ Won t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → ¬ Won t → (∀ r, F r ≤ 1) →
      (∀ r, Won r.2 → 1 ≤ F' r) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t ∨ Won t → val h fin p s ≤ val h' fin' p t := by
  have le1 (p : Prog Q R α) (s : σ) : val h fin p s ≤ 1 :=
    val_le_falls (fun _ => 1) one (fun _ _ => (avg_const ..).le) p s
  have won := val_won (h' := h') Won won_fin stay
  induction p with
  | ret a =>
    intro s t e
    by_cases w : Won t
    · exact (le1 _ s).trans (won _ t w)
    · rw [val_ret, val_ret]; exact last a s t (e.resolve_right w) w
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e
    by_cases w : Won t
    · exact (le1 _ s).trans (won _ t w)
    rw [val_ask, val_ask]
    exact step x s t _ _ (e.resolve_right w) w (fun r => le1 _ _) (fun r wr => won _ _ wr)
      fun r s' t' e' => ih r s' t' (.inl e')
theorem val_add (fin₁ fin₂ : α → τ → ℝ≥0∞) (p : Prog Q R α) (t : τ) :
    val h' (fun a t => fin₁ a t + fin₂ a t) p t = val h' fin₁ p t + val h' fin₂ p t := by
  induction p generalizing t with
  | ret a => simp only [val_ret]
  | draw q k ih => simp only [val_draw, ih, avg_add]
  | ask x k ih => simp only [val_ask, ih, avg_add]
end Val

variable [∀ z, Countable (V z)]
theorem on_le_won (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    {l₁ l₂ : α → τ → Prog Z V Bool} (Rel : ((z : Z) → V z) → σ → τ → Prop) (Won : ((z : Z) → V z) → τ → Prop)
    (first : ∀ g (F : I × σ → ℝ≥0∞) (F' : I × τ → ℝ≥0∞), (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) →
      avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel g s t → ¬ Won g t → (∀ r, F r ≤ 1) →
      (∀ r, Won g r.2 → 1 ≤ F' r) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (stay : ∀ g x t, Won g t → ∀ r ∈ (fixed g (h' x t)).support, Won g r.2)
    (won_last : ∀ g a t, Won g t → 1 ≤ fixed g (l₁ a t) true + fixed g (l₂ a t) true)
    (last : ∀ g a s t, Rel g s t → ¬ Won g t → fixed g (l a s) true ≤ fixed g (l₁ a t) true + fixed g (l₂ a t) true)
    (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l₁).chance A + (Game.on ν f' h' l₂).chance A := by
  rw [chance_on, chance_on, chance_on]
  have e := lazy_le ν (play f h l A) (play f' h' l₁ A) (play f' h' l₂ A) 1 0 fun g => by
    rw [play, play, play, fixed_bind, fixed_bind, fixed_bind, bind_true, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    rw [← avg_add]
    refine first g _ _ fun i s t r => ?_
    rw [← val_add]
    exact val_le_won (Rel g) (Won g) (fun _ _ => PMF.coe_le_one ..) (fun a t w => won_last g a t w) (stay g) (last g)
      (step g) (A i) s t (.inl r)
  have a := PMF.apply_ne_top (lazy ν (play f' h' l₁ A) fun _ => none) true
  have b := PMF.apply_ne_top (lazy ν (play f' h' l₂ A) fun _ => none) true
  rw [one_mul, add_zero] at e
  rw [← ENNReal.toReal_add a b]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) e
end Rime.Estimates.Repair.Moves.MacHop
