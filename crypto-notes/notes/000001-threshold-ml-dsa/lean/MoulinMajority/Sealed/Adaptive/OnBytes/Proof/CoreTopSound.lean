import MoulinMajority.Sessions.Proof.Fill
import Common.Hops.Proof.ToolsHold
import Common.Hops.Proof.On
/-! # A simulation at tables whose values have a chance above 0, until the left side is lost -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Function Common Common.Hop
open scoped ENNReal
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}

theorem val_dead {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (dead : σ → Prop)
    (stay : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2) (lost : ∀ a s, dead s → fin a s = 0) (p : Prog Q R α) : ∀ s, dead s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
  | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
  | ask x k ih =>
    intro s b; rw [val_ask]
    exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
theorem val_le_dead {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (o : Q → Bool) (Rel : ℕ → σ → τ → Prop) (dead : σ → Prop) (stay : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2)
    (lost : ∀ a s, dead s → fin a s = 0) (last : ∀ n a s t, Rel n s t → fin a s ≤ fin' a t)
    (step : ∀ n x s t F F', Rel (n + (o x).toNat) s t → (∀ r s', dead s' → F (r, s') = 0) → (∀ r s' t', Rel n s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) :
    ∀ n s t, Law.Calls o p n → Rel n s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro n s t _ e; rw [val_ret, val_ret]; exact last n a s t e
  | draw q k ih => intro n s t c e; rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b n s t (c b hb) e
  | ask x k ih =>
    intro n s t c e; rw [val_ask, val_ask]
    exact step (n - (o x).toNat) x s t _ _ (by rwa [Nat.sub_add_cancel c.1]) (fun r s' d => val_dead dead stay lost (k r) s' d)
      fun r s' t' u => ih r _ s' t' (c.2 r) u
/-- A value with chance 0 is replaced. -/
def mend (ν : (z : Z) → PMF (V z)) (z : Z) (v : V z) : V z := if v ∈ (ν z).support then v else (ν z).support_nonempty.some
theorem mend_mem (ν : (z : Z) → PMF (V z)) (z v) : mend ν z v ∈ (ν z).support := by
  unfold mend; split
  exacts [‹_›, (ν z).support_nonempty.some_mem]
theorem mend_law (ν : (z : Z) → PMF (V z)) (z) : (ν z).map (mend ν z) = ν z := by
  refine Eq.trans (PMF.ext fun b => ?_) (PMF.map_id _)
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases u : a ∈ (ν z).support
  · rw [mend, if_pos u]; rfl
  · rw [(PMF.apply_eq_zero_iff _ _).2 u, ite_self, ite_self]
theorem fixed_mend (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (p : Prog Z V α) :
    fixed g (p.via fun z => mend ν z <$> call z) = fixed (fun z => mend ν z (g z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _
theorem on_le_dead [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (o : Q → Bool) (N : ℕ) (Rel : ((z : Z) → V z) → ℕ → σ → τ → Prop) (dead : σ → Prop)
    (stay : ∀ g x s, dead s → ∀ r ∈ (fixed g (h x s)).support, dead r.2) (lost : ∀ g a s, dead s → fixed g (l a s) true = 0)
    (first : ∀ g F F', (∀ i s t, Rel g N s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g, (∀ z, g z ∈ (ν z).support) → ∀ n x s t F F', Rel g (n + (o x).toNat) s t → (∀ r s', dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel g n s' t' → F (r, s') ≤ F' (r, t')) → avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g n a s t, Rel g n s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α)
    (hA : ∀ i, Law.Calls o (A i) N) : (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e (p : Prog Z V Bool) := tools.tables.1 Z Z Bool V V ν ν id (mend ν) p injective_id (mend_law ν)
  rw [← e, ← e (play f' h' l' A)]
  have := lazy_le ν ((play f h l A).via fun z => mend ν z <$> call z) ((play f' h' l' A).via fun z => mend ν z <$> call z) (pure false) 1 0 fun g => by
    rw [fixed_mend, fixed_mend, play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first _ _ _ fun i s t r => val_le_dead o (Rel _) dead (stay _) (lost _) (last _) (step _ fun z => mend_mem ν z _) (A i) N s t (hA i) r).trans le_self_add
  simpa [lazy_pure] using this
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
