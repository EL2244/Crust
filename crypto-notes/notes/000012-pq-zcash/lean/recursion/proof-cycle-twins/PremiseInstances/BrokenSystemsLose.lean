import PremiseInstances.FoldPremiseLastStep
import PremiseInstances.CountClause
import Twins.JudgeConcedes
import Twins.LedgerDefinitions
/-! The games of the four ends have content: in the same games, with the same budgets, broken systems lose with certainty. -/
open Classical LazyTwins LazyTwins.Sys
namespace LazyTwins
section
variable {T : Ty} {α : Type}
/-- the party that makes the calls of P and then has its object checked -/
def WorldMemo.thenCheck (u : α → Node T) : Sys.P T α → WorldMemo T
  | .ret a => .check (u a) [] fun _ => .stop
  | .fail => .stop
  | .call c k => .call c fun v => thenCheck u (k v)
theorem WorldMemo.thenCheck_ends {S : Sys T} {b M u} {P : Sys.P T α} {D r E} (x : Ends ((WorldMemo.thenCheck u P).prog S b M) D r E) :
    ∃ r' G, Ends P D r' G ∧ G <:+ E := by
  induction P generalizing D with
  | ret a => exact ⟨_, _, .ret, x.suf⟩
  | fail => exact ⟨_, _, .fail, x.suf⟩
  | call c k ih =>
    cases x with
    | old g y => obtain ⟨_, _, a, s⟩ := ih _ y; exact ⟨_, _, .old g a, s⟩
    | new g y => obtain ⟨_, _, a, s⟩ := ih _ y; exact ⟨_, _, .new g a, s⟩
theorem ex_run [Fintype T.V] {φ} {P : Sys.P T α} {D a} (h : run (get D) P = some a) : ex φ P D = φ (some a) D := by
  induction P with
  | ret _ => cases h; rfl
  | fail => cases h
  | call c k ih => obtain ⟨v, g, y⟩ := Option.bind_eq_some_iff.1 h; simp only [ex, g]; exact ih v y
theorem run_try_some {C V} {B : C → Option V} {P : Prog C V α} {a} (h : run B P = some a) : run B P.try = some (some a) := by
  induction P with
  | ret _ => cases h; rfl
  | fail => cases h
  | call c k ih => obtain ⟨v, g, y⟩ := Option.bind_eq_some_iff.1 h; exact Option.bind_eq_some_iff.2 ⟨v, g, ih v y⟩
theorem Sys.judH_nil {U} (S : Sys T) (n) : S.judH (U := U) [] n = S.jud n := by
  induction n with
  | zero => rfl
  | succ n ih => funext u s; rw [judH, jud, ih]; rfl
end
namespace FoldNeeded
variable {α K : Type} [Fintype K] [Inhabited K] {a : Par K}
theorem bound_of {P : P (T K) α} {n u} (t : TotFold P n) : (WorldMemo.thenCheck u P).Bound n 1 ∧ (WorldMemo.thenCheck u P).Cheap (S a) 8 := by
  induction t with
  | ret => exact ⟨⟨one_pos, fun _ => trivial⟩, len_verH fun _ => le_of_eq rfl, fun _ => trivial⟩
  | call _ ih => exact ⟨⟨Nat.succ_pos _, fun v => (ih v).1⟩, fun v => (ih v).2⟩
/-- **The verifier's game.** With an unsound fold, a party with 19 calls and one check breaks the conclusion of `full_twins` and of `light_twins` in every run. -/
theorem verifier_loses {U} (ln : a.ln) {r} (n : ∀ y, a.F y ≠ r) : ∃ W : WorldMemo (T K), W.Bound 19 1 ∧ W.Cheap (S a) 8 ∧
    pr (W.prog (S a) (b a) ∅) [] (fun E => ¬ (S a).AlwaysLast ((S a).AccBoth (b a)) [] E) = 1 ∧
    ∀ br, pr (W.prog (S a) (b a) ∅) [] (fun E => ¬ (S a).EndL (U := U) (b a) [] br [] E) = 1 := by
  have k : ∀ o E, Ends ((WorldMemo.thenCheck (fun s : St K => nd s.k) (cheat a r)).prog (S a) (b a) ∅) [] o E →
      ¬ (S a).AlwaysLast ((S a).AccBoth (b a)) [] E := fun o E x h => by
    obtain ⟨_, G, y, s⟩ := WorldMemo.thenCheck_ends x
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 ((cheat_tot r).ends y).1
    obtain ⟨z, c⟩ := cheat_ok y.ran
    obtain ⟨w, e⟩ := unfLast_light ln ((h G List.nil_suffix s).1 _ c).1
    exact n w (e.trans z)
  exact ⟨_, (bound_of (a := a) (cheat_tot r)).1, (bound_of (cheat_tot r)).2, pr_one k, fun _ => pr_one fun o E x h => k o E x h.1⟩
end FoldNeeded
namespace BindingToy
variable {K : Type} [Fintype K] [Inhabited K]
/-- **The judge's game.** From a log with a repeated digest, one check makes the judge concede, and the conclusion of `full_game` and `light_game` fails. -/
theorem judge_loses {U} : ∃ (D : L (T K)) (W : World (T K)), (∃ a ∈ D, ∃ b ∈ D, a.1 ≠ b.1 ∧ a.2 = b.2) ∧ W.Bound 0 1 ∧
    ex (fun r E => if (S fun _ => True).UpheldH (U := U) [] D r E then 0 else 1) (W.courtH (U := U) (S fun _ => True) [] (D, []) []) D = 1 := by
  obtain ⟨D, u, p, -, h⟩ := concedes (K := K)
  refine ⟨D, .check u [] fun _ => .stop, p, ⟨one_pos, fun _ => trivial⟩, ?_⟩
  have e : run (get D) (World.courtH (U := U) (S fun _ => True) [] (.check u [] fun _ => .stop) (D, []) []) = some none :=
    run_bind_some.2 ⟨_, run_logged (run_try_some (by simpa only [hearH, judH_nil, hear] using h)), rfl⟩
  rw [ex_run e, if_neg fun ⟨⟨_, x, _⟩, _⟩ => nomatch x]
end BindingToy
/-- A break is a true collision or a true preimage. -/
theorem break_real {I J : Type} {h : I → J} {z l} (i : ∀ a ∈ l, ∀ b ∈ l, h a = h b → a = b) (n : ∀ a ∈ l, h a ≠ z) : ¬ Break h z l :=
  fun ⟨a, m, x⟩ => x.elim (n a m) fun ⟨b, k, d, e⟩ => d (i a m b k e)
end LazyTwins
#print axioms LazyTwins.break_real
#print axioms LazyTwins.FoldNeeded.verifier_loses
#print axioms LazyTwins.BindingToy.judge_loses
