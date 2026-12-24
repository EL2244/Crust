import Graupel.Moves.Proof.GateTop
import Graupel.Moves.Quantum.Proof.LowerPlan
/-! # Across resharing: the rules with calls that keep the state, where the coin's oracle is a table -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {Q σ : Type} {R : Q → Type} {E : Evaluator} {L : Line} (P : Setting E) (m : Memory E L)

/-- The request x reads coins before the corruption of their party has ended. -/
def Hasty (x : Call E L) : Prop := ∃ r i t u y, x = .read r (.coins i t u y) ∧ ¬ (m.falling = none ∧ i ∈ (m.book r).marked)
variable {m} (c : Code (Two R (Table'.Ans (L := L))) E L σ) (s : σ) {x : Call E L}
/-- Such a read gets a fixed value here. -/
theorem serve_hasty (h : Hasty m x) : ∃ a : x.Reply, ∀ {Q σ : Type} {R : Q → Type} (c : Code R E L σ) q s, serve P c q x (m, s) = pure (a, m, s) := by
  obtain ⟨r, i, t, u, y, rfl, n⟩ := h
  exact ⟨_, fun _ _ _ => (congrArg _ (if_neg n)).trans (map_pure ..)⟩
/-- It sets the flag under the classical rules. -/
theorem hasty_bad (h : Hasty m x) : Leaves (·.2.1.bad) (c.serve P x (m, s)) := by
  obtain ⟨r, i, t, u, y, rfl, n⟩ := h
  exact leaves_map _ fun _ => by simp only [n, not_false_eq_true, decide_true, Bool.or_true]
/-- All other requests are answered as under the classical rules. -/
theorem serve_calm (coin : ∀ tid l p, c.coin m tid l p s = (·, s) <$> table (.coin (tid, l, p))) (h : ¬ Hasty m x) :
    serve P c plainly x (m, s) = c.serve P x (m, s) := by
  cases x
  case ora z =>
    cases z
    case coin => simp only [serve, oracle, plainly, Code.serve, Code.oracle, coin, Functor.map_map]
    all_goals exact (Functor.map_map ..).trans (Functor.map_map ..)
  case read r y =>
    rcases y with _ | _ | ⟨i, t, u, y⟩
    iterate 2 exact bind_pure (c.serve P _ (m, s))
    have ok : m.falling = none ∧ i ∈ (m.book r).marked := by_contra fun n => h ⟨_, _, _, _, _, rfl, n⟩
    have e : { m with bad := m.bad || decide ¬ (m.falling = none ∧ i ∈ (m.book r).marked) } = m := by
      rw [decide_eq_false (not_not.2 ok), Bool.or_false]
    refine (congrArg _ (if_pos ok)).trans ((Functor.map_map ..).trans ((Functor.map_map ..).trans ?_))
    exact congrArg (fun m' => (·, m', s) <$> _) e.symm
  all_goals exact bind_pure (c.serve P _ (m, s))
end Graupel.Reshare.Moves.Wide.Steady
