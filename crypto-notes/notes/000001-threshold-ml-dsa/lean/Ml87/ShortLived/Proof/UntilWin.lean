import Ml87.ShortLived.Proof.Until
-- A copy of `ShortLived.Proof.UntilWin` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A simulation up to a state in which the left game is lost or the right game is won

The right host may reach states from which it wins for sure. From there on nothing need match. -/
noncomputable section
namespace ShortLived
open Common Common.Hop Classical Function
open scoped ENNReal
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}

theorem val_one {h : (x : Q) → τ → PMF (R x × τ)} {fin : α → τ → ℝ≥0∞} (good : τ → Prop)
    (keep : ∀ x t, good t → ∀ r ∈ (h x t).support, good r.2) (won : ∀ a t, good t → fin a t = 1) (p : Prog Q R α) :
    ∀ t, good t → val h fin p t = 1 := by
  induction p with
  | ret a => exact fun t g => (val_ret ..).trans (won a t g)
  | draw q k ih => exact fun t g => by rw [val_draw]; simp [ih _ t g, avg_const]
  | ask x k ih =>
    intro t g; rw [val_ask]
    exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (keep x t g r hr)).le).trans (avg_const ..).le)
      ((avg_const _ (1 : ℝ≥0∞)).symm.le.trans (avg_le_avg fun r hr => (ih r.1 r.2 (keep x t g r hr)).ge))
theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (one : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) :
    ∀ s, val h fin p s ≤ 1 := by
  induction p with
  | ret a => exact fun s => (val_ret ..).trans_le (one a s)
  | draw q k ih => exact fun s => by rw [val_draw]; exact (avg_le_avg fun b _ => ih b s).trans (avg_const ..).le
  | ask x k ih => exact fun s => by rw [val_ask]; exact (avg_le_avg fun r _ => ih r.1 r.2).trans (avg_const ..).le
/-- The left host loses from each bad state, the right host wins from each good one, and elsewhere the right host follows
the left one. -/
theorem val_le_win {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (bad : σ → Prop) (good : τ → Prop) (Rel : σ → τ → Prop)
    (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0)
    (keep : ∀ x t, good t → ∀ r ∈ (h' x t).support, good r.2) (won : ∀ a t, good t → fin' a t = 1) (one : ∀ a s, fin a s ≤ 1)
    (step : ∀ x s t F F', Rel s t → ¬ bad s → (∀ r s', bad s' → F (r, s') = 0) → (∀ r t', good t' → F' (r, t') = 1) →
      (∀ r s', F (r, s') ≤ 1) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (last : ∀ a s t, Rel s t → ¬ bad s → fin a s ≤ fin' a t) (p : Prog Q R α) :
    ∀ s t, Rel s t ∨ good t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a =>
    intro s t e; rw [val_ret, val_ret]
    rcases e with e | g
    · by_cases b : bad s
      · rw [lost a s b]; exact zero_le
      · exact last a s t e b
    · rw [won a t g]; exact one a s
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e
    rcases e with e | g
    · by_cases b : bad s
      · rw [val_zero bad stay lost _ s b]; exact zero_le
      · rw [val_ask, val_ask]
        exact step x s t _ _ e b (fun r s' b' => val_zero bad stay lost _ s' b')
          (fun r t' g' => val_one good keep won _ t' g') (fun r s' => val_le_one one _ s') fun r s' t' e' => ih r s' t' (.inl e')
    · rw [val_one good keep won _ t g]; exact val_le_one one _ s
/-- The same for two games on one family of oracles, at each fixed table. -/
theorem on_le_win [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (bad : σ → Prop) (good : τ → Prop)
    (Rel : ((z : Z) → V z) → σ → τ → Prop)
    (first : ∀ g F F', (∀ i s t, Rel g s t ∨ good t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) (lost : ∀ g a s, bad s → fixed g (l a s) true = 0)
    (keep : ∀ g x t, good t → ∀ r ∈ (fixed g (h' x t)).support, good r.2) (won : ∀ g a t, good t → fixed g (l' a t) true = 1)
    (step : ∀ g x s t F F', Rel g s t → ¬ bad s → (∀ r s', bad s' → F (r, s') = 0) → (∀ r t', good t' → F' (r, t') = 1) →
      (∀ r s', F (r, s') ≤ 1) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
        avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, Rel g s t → ¬ bad s → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r =>
      val_le_win bad good (Rel g) (stay g) (lost g) (keep g) (won g) (fun a s => PMF.coe_le_one _ _) (step g) (last g)
        (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this
end ShortLived
