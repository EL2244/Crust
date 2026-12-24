import Faest.Proof.IdealBase
import Faest.Proof.Resources
/-! The statement `IdealCipherUniform`. -/
namespace Faest
open Ideal

theorem idealCipherUniform : IdealCipherUniform := fun κ n => by
  refine ⟨all_valid.always, fun t e => ?_⟩
  let ent (e : BitVec κ × BitVec n × BitVec n) : Ent κ n := ⟨true, e.1, e.2.1, e.2.2⟩
  have hw (t : List (BitVec κ × BitVec n × BitVec n)) :
      (icm fun E => if t.all fun e => E.enc e.1 e.2.1 == e.2.2 then 1 else 0) = wt (t.map ent) := by
    unfold wt; congr 1; funext E
    rw [ind_bool]; exact ind_congr (by simp only [Agrees, List.forall_mem_map, ent, List.all_eq_true, beq_iff_eq])
  intro pr h
  simp only [pr, hw]
  refine ⟨wt_nil, ?_⟩
  have := wt_cons (e := ent e) (t := t.map ent) (List.pairwise_map.2 (h.imp fun h hc => by
    rcases hc with ⟨h1, h2 | h2⟩
    · exact (h h1).1 h2
    · exact (h h1).2 h2) : WF ((e :: t).map ent))
  simpa [cnt, List.countP_map, Function.comp_def, ent, Bool.beq_eq_decide_eq] using this

end Faest
