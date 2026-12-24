import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Estimates.Shown
open Classical Function Common Rime.Tool
open scoped ENNReal
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}
theorem val_dead {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {Dead : σ → Prop}
    (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0) (p : Prog Q R α) :
    ∀ s, Dead s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
  | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
  | ask x k ih =>
    intro s b; rw [val_ask]
    exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
theorem val_le_mix {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (Dead : σ → Prop) (Rel : σ → PMF τ → Prop)
    (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (last : ∀ a s m, Rel s m → fin a s ≤ avg m (fin' a))
    (step : ∀ x s m (F F' : _ → ℝ≥0∞), Rel s m → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' m', Rel s' m' → F (r, s') ≤ avg m' fun t => F' (r, t)) → avg (h x s) F ≤ avg m fun t => avg (h' x t) F')
    (p : Prog Q R α) : ∀ s m, Rel s m → val h fin p s ≤ avg m (val h' fin' p) := by
  induction p with
  | ret a => exact fun s m r => (val_ret ..).trans_le ((last a s m r).trans_eq (congrArg _ (funext fun _ => (val_ret ..).symm)))
  | draw q k ih =>
    refine fun s m r => (val_draw ..).trans_le ((Hyb.avg_mono _ fun b => ih b s m r).trans_eq ?_)
    exact (Hyb.avg_comm ..).trans (congrArg _ (funext fun _ => (val_draw ..).symm))
  | ask x k ih =>
    refine fun s m r => (val_ask ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun _ => (val_ask ..).symm)))
    exact step x s m _ _ r (fun r s' d => val_dead stay lost _ s' d) fun r s' m' => ih r s' m'
theorem on_mix [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Dead : σ → Prop) (Rel : ((z : Z) → V z) → σ → PMF τ → Prop)
    (first : ∀ g (F F' : _ → ℝ≥0∞), (∀ i s m, Rel g s m → F (i, s) ≤ avg m fun t => F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (stay : ∀ g x s, Dead s → ∀ r ∈ (fixed g (h x s)).support, Dead r.2) (lost : ∀ g a s, Dead s → fixed g (l a s) true = 0)
    (last : ∀ g a s m, Rel g s m → fixed g (l a s) true ≤ avg m fun t => fixed g (l' a t) true)
    (step : ∀ g x s m (F F' : _ → ℝ≥0∞), Rel g s m → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' m', Rel g s' m' → F (r, s') ≤ avg m' fun t => F' (r, t)) →
      avg (fixed g (h x s)) F ≤ avg m fun t => avg (fixed g (h' x t)) F') (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s m r => val_le_mix Dead (Rel g) (stay g) (lost g) (last g) (step g) (A i) s m r).trans le_self_add
  simpa [lazy_pure] using this
end Rime.Estimates.Shown
