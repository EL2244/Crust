import Refine.MoulinUnaided.Proof.Program.Order
import Refine.MoulinUnaided.Statement.Programs
/-! # The model's program of a key session, with the test on dealt shares -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

theorem steps_later {G : Moulin.Engine.Setup} (P : Placing) (dst : Option ℕ) :
    ∀ f n V, 4 < n → steps (G := G) P dst f n V = steps P none f n V
  | 0, _, _, _ => rfl
  | f + 1, n, V, hn => by
    have e : ¬ n = 4 := by omega
    simp only [steps, e, decide_false, Bool.false_and, false_imp_iff, steps_later P dst f (n + 1) _ (by omega)]
theorem sums_first {V : View} (hk : V.k.Deals) : ∃ l, V.order (placing V.k) 4 = sums ++ l := by
  rw [order_eq (by rcases hk with h | h <;> rw [h] <;> trivial) le_rfl, round]
  rcases hk with h | h <;> rw [h] <;> exact ⟨_, by simp only [keygenRound, reshareRound, List.append_assoc]; rfl⟩
theorem withTest : WithTest := fun G k r ρ cells g hk => by
  obtain ⟨f, hf⟩ : ∃ f, k.last - 3 = f + 1 := by rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
  simp only [rounds, Placing.layout, hf]
  split_ifs
  swap
  · rfl
  generalize hV : (⟨k, r, _, _, 0⟩ : View) = V
  have e : V.k = k := hV ▸ rfl
  subst e
  obtain ⟨l, hl⟩ := sums_first hk
  simp only [steps, tested, steps_later _ (some ρ) f 5 _ (by omega)]
  congr 1
  funext h
  have y : (fun j : Fin 6 => (V.hear (V.order (placing V.k) 4) h.v).sh (.Y j)) = fun j : Fin 6 => h.v.getD j 0 := by
    funext j
    rw [hl]
    fin_cases j <;> simp [View.hear, sums, List.idxOf_cons_ne, List.idxOf_cons_self]
  simp only [y, true_imp_iff, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, true_and, ite_and]
end Refine.MoulinUnaided.Prog
