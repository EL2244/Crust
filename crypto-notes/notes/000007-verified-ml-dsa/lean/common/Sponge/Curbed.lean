import Sponge.Games
import Orc.GenBaseA
/-! The simulator keeps short paths and asks for short strings. -/
namespace MlDsa.Sponge
open Skel

theorem length_lt (d : Dom) (M : Bytes) : M.length < rate d * ((padded d M).length / rate d) := by
  rw [padded_blocks]; rcases rate_cases d with r | r <;> rw [r] <;> omega
theorem ends_map {Q A α β : Type} {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (T : Prog Q A α) : Ends P (T.map f) := by
  induction T with
  | ret a => exact h a
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b
theorem step_curbed (L : Nat) (s : Sim) (p) : Ends (fun r => ∀ n ∈ r.2.nodes, n ∈ s.nodes ∨ n.2.length ≤ L) (s.step (capped L) p) ∧
    (s.step (capped L) p).Budget (fun x => if x.2.1.length < rate x.1 * L ∧ x.2.2 < 3 * L + 4 then 0 else 1) 0 := by
  obtain ⟨_ | _, x⟩ := p <;> rw [Sim.step] <;> split
  · exact ⟨fun _ => .inl, trivial⟩
  · exact ⟨fun _ _ _ => .inl, fun _ _ => trivial⟩
  · exact ⟨fun _ => .inl, trivial⟩
  · cases e : capped L s x with
    | none => exact ⟨fun _ _ _ => .inl, fun _ _ => trivial⟩
    | some q =>
      have l : q.length ≤ L := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
      refine ⟨fun u _ => ends_map (fun _ => List.forall_mem_cons.2 ⟨.inr l, fun _ => .inl⟩) _, fun u _ => Orc.budget_map ?_ _⟩
      rcases z : parse q with _ | ⟨d, M, i⟩
      · trivial
      rw [← path_parse z, path_length] at l
      refine Orc.budget_map ((Cover.budget_mapM_mem (k := 0) _ fun j hj => ?_).mono (Nat.le_of_eq (Nat.zero_mul _))) _
      have a := length_lt d M
      have a' := Nat.mul_le_mul_left (rate d) (show (padded d M).length / rate d ≤ L by omega)
      have b := Nat.mul_le_mul_right i (rate_le d).2.1
      have c := (List.mem_range'_1.1 hj).2
      generalize (padded d M).length / rate d = g at *
      exact ⟨Nat.le_of_eq (if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩), fun _ => trivial⟩
end MlDsa.Sponge
