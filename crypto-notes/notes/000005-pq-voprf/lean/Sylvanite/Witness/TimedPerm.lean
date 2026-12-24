import Sylvanite.Witness.Timed
/-! The hypotheses of the fields `poprf` and `omuAll` of `SharpP` can be met. -/
namespace Sylvanite.Witness.Timed
open Final Cost Model Scheme Sylvanite.Comp
variable {L α : Type}

/-- Asks for a key, ticks, calls the permutation and sends a request. -/
def turner (x : Shake.sponge.rpm.E) (a : α) : timedP.Adv Srv (Srv.Ans L) α :=
  .query (.inr (.key none)) fun _ => .query (.inl (.inl (.inl (5 : ℕ)))) fun _ =>
    .query (.inl (.inl (.inr x))) fun _ => .query (.inr (.eval 0 [] [1])) fun _ => .pure a

theorem turner_hyps (d x) (a : α) : let A := turner (L := L) x a; let n : Count := ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    AtServersP d (silent A) n (2 ^ 59) ∧ Says A srvStrs corrupts 0 10 ∧
      WideP A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n 5 10 := by
  have e : silent (turner (L := L) x a) = .query (.inr (.key none)) fun _ => .query (.inl (.inl x)) fun _ =>
      .query (.inr (.eval 0 [] [1])) fun _ => .pure a := rfl
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, by norm_num⟩
  · rw [e]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    case refine_12 =>
      exact Cost.query' (n := 2 ^ 58) (fun _ => Cost.query' (n := 2 ^ 57) (fun _ => Cost.query' (n := 0) (fun _ => .pure ..)
        (show 2 ^ 57 + 0 + 2 ^ 57 * 0 + 0 ≤ _ by norm_num)) (show 1 + _ ≤ _ by norm_num))
        (show 2 ^ 57 + 0 + 2 ^ 57 * 0 + _ ≤ _ by norm_num)
    all_goals
      iterate 3 refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => ?_
      exact .pure ..
  case refine_5 =>
    intro w
    unfold turner
    refine pay 1 ?_ fun _ => ?_; rotate_left
    refine pay 0 (by exact le_rfl) fun _ => ?_
    refine pay 0 (by exact le_rfl) fun _ => ?_
    refine pay 4 ?_ fun _ => ?_; rotate_left
    all_goals simp [w, srvNums, srvStrs, size, Comp.Bound]
  all_goals
    iterate 4 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [srvStrs, size, Srv.wCheck]) fun _ => ?_
    exact .pure ..

end Sylvanite.Witness.Timed
