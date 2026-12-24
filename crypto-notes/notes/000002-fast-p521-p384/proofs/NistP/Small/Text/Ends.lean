import NistP.Small.Text.Time
/-! # A refused text does not meet `Steady` -/
namespace NistP.Small.Text
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym

/-- STATUS: the empty program, which is the reading of a refused text, is not steady where it can be called. -/
theorem empty_not_steady {u : Sum} {m args x} (I : Sym.Ins m u.objs u.params args x) (pw : (u.params.zip args).Pairwise (PairOk u)) : ¬Steady ⟨[], []⟩ u := fun ⟨_, h⟩ => by
  obtain ⟨v, m', seen, r⟩ := (h (fun _ _ _ => none) m args x nofun I pw).2
  obtain ⟨k, r⟩ := runs_iff.1 r
  cases k with
  | zero => simp [run, stuck, act_run] at r
  | succ k => rw [run_none rfl] at r; cases r

end NistP.Small.Text
