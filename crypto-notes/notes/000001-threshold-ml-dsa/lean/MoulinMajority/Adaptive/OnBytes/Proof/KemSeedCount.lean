import Common.Hops.Proof.On
import Common.Hops.Proof.HiddenBase
/-! # Simulations that read a count of calls -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.KemSeed
open Classical Function Common Common.Hop
open scoped ENNReal
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}

theorem val_le_count {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (c : Q → Bool) (Rel : ℕ → σ → τ → Prop) (last : ∀ m a s t, Rel m s t → fin a s ≤ fin' a t)
    (step : ∀ m x s t F F', Rel m s t → (c x).toNat ≤ m → (∀ r s' t', Rel (m - (c x).toNat) s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) : ∀ m s t, Law.Calls c p m → Rel m s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro m s t _ r; rw [val_ret, val_ret]; exact last m a s t r
  | draw q k ih => intro m s t n r; rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b m s t (n b hb) r
  | ask x k ih => intro m s t n r; rw [val_ask, val_ask]; exact step m x s t _ _ r n.1 fun y s' t' r' => ih y _ s' t' (n.2 y) r'
/-- A simulation at each fixed table, for a caller with at most m marked calls. -/
theorem on_le_count [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (c : Q → Bool) (Rel : ((z : Z) → V z) → ℕ → σ → τ → Prop) (m : ℕ)
    (first : ∀ g F F', (∀ i s t, Rel g m s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g m x s t F F', Rel g m s t → (c x).toNat ≤ m → (∀ r s' t', Rel g (m - (c x).toNat) s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g m a s t, Rel g m s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) (hA : ∀ i, Law.Calls c (A i) m) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => val_le_count c (Rel g) (last g) (step g) (A i) m s t (hA i) r).trans le_self_add
  simpa [lazy_pure] using this
/-- A simulation on states with the tables drawn so far, for a caller with at most m marked calls. -/
theorem chance_le_count (Γ : Game I R α) (Γ' : Game I R α) (c : Q → Bool) (Rel : ℕ → Γ.σ × Tab Γ.V → Γ'.σ × Tab Γ'.V → Prop) (m : ℕ)
    (first : ∀ F F' : I × _ → ℝ≥0∞, (∀ i s t, Rel m s t → F (i, s) ≤ F' (i, t)) →
      avg (lazyT Γ.ν (raise (Γ.first ())) fun _ => none) (fun y => F (y.1.1, y.1.2, y.2)) ≤
      avg (lazyT Γ'.ν (raise (Γ'.first ())) fun _ => none) fun y => F' (y.1.1, y.1.2, y.2))
    (step : ∀ m x s t F F', Rel m s t → (c x).toNat ≤ m → (∀ r s' t', Rel (m - (c x).toNat) s' t' → F (r, s') ≤ F' (r, t')) →
      avg (Γ.law x s) F ≤ avg (Γ'.law x t) F')
    (last : ∀ m a s t, Rel m s t → Γ.fin a s ≤ Γ'.fin a t) (A : I → Prog Q R α) (hA : ∀ i, Law.Calls c (A i) m) : Γ.chance A ≤ Γ'.chance A := by
  have n : 0 ≤ Γ'.chance A := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff n, valued, valued]
  exact first (fun y => val Γ.law Γ.fin (A y.1) y.2) (fun y => val Γ'.law Γ'.fin (A y.1) y.2)
    fun i s t r => val_le_count c Rel last step (A i) m s t (hA i) r
end MoulinMajority.Adaptive.OnBytes.KemSeed
