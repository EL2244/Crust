import Refine.SeedEngine.Statement.Getters
import Refine.SeedEngine.Proof.Plan.Sizes
/-! # The calls that read a field of a plan -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)

theorem rowsIn_le {l l' : List Line} (h : l.Sublist l') (bits : Bool) : rowsIn l bits ≤ (l'.map (·.count.val)).sum :=
  ((List.filter_sublist.trans h).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem rows_spec (P : Plan) (h : (P.lines.val.map (·.count.val)).sum ≤ Usize.max) :
    Plan.rows P ⦃ a b => a.val = rowsIn P.lines.val true ∧ b.val = rowsIn P.lines.val false ⦄ := by
  unfold Plan.rows Plan.rows_loop
  refine list_loop P.lines.val _ (fun l (s : Usize × Usize) => s.1.val = rowsIn l true ∧ s.2.val = rowsIn l false) _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨I, J⟩ sub
    have b1 := rowsIn_le sub true
    have b2 := rowsIn_le sub false
    simp only [Plan.rows_loop.body, e, bind_tc_ok, ringEq_eq]
    step as ⟨l, hl⟩
    rw [← hl] at b1 b2 ⊢
    simp only [rowsIn, List.filter_append, List.map_append, List.sum_append, List.filter_singleton] at *
    by_cases c : l.ring = .Bit <;> simp only [c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, cond_true, List.map_singleton,
      List.sum_singleton] at b1 b2 ⊢
    all_goals
      step as ⟨l', hl'⟩
      rw [← hl] at hl'
      subst hl'
      step as ⟨d, hd⟩
      exact ⟨_, rfl, by simp [hd, I], by simp [hd, J]⟩
  · rintro it it' ⟨a, b⟩ e I
    simp only [Plan.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem getters_holds : Getters := ⟨members_spec, product_spec, linear_spec, fun P => ⟨terms_spec P, parties_spec P, rounds_spec P,
  fun i => ⟨fun h => ⟨count_spec P i h, ready_spec P i h⟩, ready_public_spec P i, round_spec P i⟩, weights_ready_spec P, rows_spec P⟩⟩

end Refine.SeedEngine.Batch.Proof
