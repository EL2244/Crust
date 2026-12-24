import Common.Hops.Proof.LawVal
import Rime.BoundSessions.Proof.Game.Sessions.MoveBase
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

section
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem serve_named {e : Q → Q'} {back : (x : Q) → R' (e x) → R x} (f : α → β) (φ : σ → τ)
    {H : (x : Q) → σ → Prog Z V (R x × σ)} {H' : (x : Q') → τ → Prog Z V (R' x × τ)}
    (same : ∀ x s, (fun r => (back x r.1, r.2)) <$> H' (e x) (φ s) = (fun r => (r.1, φ r.2)) <$> H x s) (p : Prog Q R α) (s : σ) :
    (f <$> p.via fun x => .ask (e x) fun r => .ret (back x r)).serve H' (φ s) = (fun r => (f r.1, φ r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    let K (r : R x × τ) := (f <$> (k r.1).via fun x => .ask (e x) fun r => .ret (back x r)).serve H' r.2
    have a : ((fun r => (back x r.1, r.2)) <$> H' (e x) (φ s)) >>= K = H' (e x) (φ s) >>= fun r => K (back x r.1, r.2) :=
      bind_map_left ..
    refine a.symm.trans ?_
    rw [same, bind_map_left]
    exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (_root_.map_bind _ (H x s) _).symm
theorem serve_map (f : α → β) (H : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve H s = (fun r => (f r.1, r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (_root_.map_bind _ (H x s) _).symm
theorem map_then (f : α → β) (p : Prog Q R σ) (g : σ → Prog Q R α) : f <$> (p >>= g) = p >>= fun a => f <$> g a :=
  Law.bind_assoc ..
theorem lazy_test (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (T : Tab V) (E : β → Prop) [DecidablePred E] :
    lazy ν ((fun b => decide (E b)) <$> q) T true = avg (lazyT ν q T) fun r => if E r.1 then 1 else 0 := by
  refine (congrArg (· true) (lazy_bind q _ T)).trans ((bind_true _ _).trans (congrArg _ (funext fun r => ?_)))
  show PMF.pure (decide (E r.1)) true = _
  by_cases e : E r.1 <;> simp [e]
theorem lazy_union {ι : Type} (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (T : Tab V) (E : β → Prop) (l : Finset ι)
    (F : ι → β → Prop) [DecidablePred E] [∀ i, DecidablePred (F i)] (c : ∀ b, E b → ∃ i ∈ l, F i b) :
    (lazy ν ((fun b => decide (E b)) <$> q) T true).toReal ≤
      ∑ i ∈ l, (lazy ν ((fun b => decide (F i b)) <$> q) T true).toReal := by
  rw [← ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => PMF.apply_ne_top _ _) ?_
  simp only [lazy_test]
  refine (avg_le_avg (F' := fun r => ∑ i ∈ l, if F i r.1 then 1 else 0) fun r _ => ?_).trans (le_of_eq ?_)
  · split
    · obtain ⟨i, hi, e⟩ := c _ ‹_›
      exact le_of_eq_of_le (if_pos e).symm
        (single_le_sum (f := fun i => if F i r.1 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hi)
    · exact zero_le
  · unfold avg
    simp only [mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
end

theorem under_mv (l : Log ρ W) (gid : Dig) : under (G := setting ρ (counting W h)) (mvLog h l) gid =
    (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl

end Rime.BoundSessions.Model.Moves
