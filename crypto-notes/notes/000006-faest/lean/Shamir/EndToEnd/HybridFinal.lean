import Shamir.EndToEnd.Hybrid
/-! One collision finder serves all instances. -/
namespace Faest.Shamir.E2E.Hybrid
open Prog hiding pure bind
variable (D : Scenario) (M : Simulation D.G)

def logged : Handler (Boxes D.G) Sig.empty (Scenario.Boxed D.G × List (Job D.G)) := fun (m : Move D.G) s =>
  (D.idealBoxes M D.runProgram m s.1).bind fun x => .pure (x.1, x.2, m.job :: s.2)

def found (s : Scenario.Boxed D.G × List (Job D.G)) : Msg × Msg :=
  ((s.2.filterMap (D.pairOf M s.1)).find? (D.frame .keyGen).collides).getD ([], [])

theorem boxes_other (m : Move D.G) (s) : All (fun x => ∀ j, j ≠ m.job → x.2 j = s j) (D.idealBoxes M D.runProgram m s) :=
  all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ _ h => update_other _ _ h) _)) _)

theorem logged_le (X : Prog (Boxes D.G) Bool) (s l) (h : ∀ j, (s j).1.streams.isSome = true → j ∈ l) :
    (X.simulate (D.idealBoxes M D.runProgram) s).expect (fun r => ind (¬ NoColl D M (fun _ => true) r.2)) ≤
      (X.simulate (logged D M) (s, l)).expect fun r => ind ((D.frame .keyGen).collides (found D M r.2) = true) := by
  induction X generalizing s l with
  | pure =>
    refine ind_mono fun no => ?_
    simp only [NoColl, true_imp_iff, Classical.not_forall, Bool.not_eq_false] at no
    obtain ⟨j, x, p, c⟩ := no
    have m : j ∈ l := h j (by simp only [Scenario.pairOf, Scenario.simulatorOf] at p; cases e : (s j).1.streams <;> simp_all)
    have : ((l.filterMap (D.pairOf M s)).find? (D.frame .keyGen).collides).isSome = true :=
      List.find?_isSome.2 ⟨x, List.mem_filterMap.2 ⟨j, m, p⟩, c⟩
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this
    show (D.frame .keyGen).collides (found D M (s, l)) = true
    simp only [found, e, Option.getD_some]
    exact List.find?_some e
  | unif n k ih => simp only [simulate_unif, expect_unif]; exact avg_mono fun i => ih i s l h
  | query m k ih =>
    simp only [simulate_query, logged, expect_bind, expect_pure]
    refine expect_mono_on (boxes_other D M m s) fun x hx => ih _ _ _ fun j e => ?_
    by_cases c : j = m.job
    · exact c ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h j (hx j c ▸ e))

theorem few_corrupt (hD : D.Standard) : D.corrupted.size ≤ D.d := by
  obtain ⟨-, -, -, a, b, -⟩ := hD
  have : D.corrupted.size ≤ D.corrupt.length := by
    rw [Members.size, List.countP_eq_length_filter]
    exact length_le ((List.nodup_finRange _).filter _) fun i hi => by simpa [Scenario.corrupted] using hi
  omega

end Hybrid
open Hybrid Prog

theorem hybridStep (D : Scenario) (M) : D.HybridStep M := fun hD ε ε0 R strong A => by
  have h := replace_all D M hD (few_corrupt D hD) ε0 R (D.experiment strong A) (s := fun _ => ({}, none)) (.start hD D.qp)
    (few_experiment D strong A) fun _ _ => ⟨rfl, rfl⟩
  simp only [List.not_mem_nil, decide_false, ← value_real, ← value_ideal, List.length_nil, Nat.sub_zero] at h
  have c := logged_le D M (D.experiment strong A) (fun _ => ({}, none)) [] nofun
  have e : D.advHash M strong A = ((D.experiment strong A).simulate (logged D M) (fun _ => ({}, none), [])).expect
      fun r => ind ((D.frame .keyGen).collides (found D M r.2) = true) := by
    simp only [Scenario.advHash, Scenario.finder, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure]; rfl
  simp only [Scenario.distinguisher, prob_eq, lift_bind, lift_pure, expect_bind, expect_pure, Scenario.idealWins, e]
  generalize ((D.experiment strong A).simulate D.givenStreams fun _ => {}).lift (S := Rep3.E2E.Streams) bits = p at h ⊢
  generalize (D.experiment strong A).simulate (D.idealBoxes M D.runProgram) (fun _ => ({}, none)) = q at h c ⊢
  have hp : p.expect (fun r => ind (r.1 = true)) + p.expect (fun r => ind (r.1 = false)) = 1 := by
    rw [← expect_add, ← expect_const p 1]
    exact congrArg _ (funext fun r => by cases r.1 <;> simp [ind, Rat.add_zero, Rat.zero_add])
  have hq : 1 ≤ q.expect (fun r => loseAll D M r.1 r.2) + (q.expect (fun r => ind (r.1 = true ∨ D.Clash r.2)) +
      q.expect fun r => ind (¬ NoColl D M (fun _ => true) r.2)) := by
    rw [← expect_add, ← expect_add, ← expect_const q 1]
    refine expect_mono _ fun r => ?_
    unfold loseAll
    generalize (r.1 = true ∨ D.Clash r.2) = a
    generalize NoColl D M _ r.2 = b
    by_cases x : a <;> by_cases y : b <;> simp [ind, x, y] <;> decide +kernel
  grind

end Faest.Shamir.E2E
