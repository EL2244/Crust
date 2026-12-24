import Model.AX.Game
import Model.SK.Eff
/-! Processes keep their heads. -/
namespace E2E.AX
open MM Classical Skel E2E E2E.RO E2E.SK
variable {K : Kem1}

/-- Some process names the committee of q. -/
def Read (s : RWorld K) (q : Party) : Prop := ∃ P ∈ s.procs, P.hd.desc = q.1 ∨ P.hd.newDesc = q.1
theorem Read.eff {U named c} {s t : RWorld K} {q} (a : Read s q) (h : L.Eff U named c s t) : Read t q := by
  obtain ⟨Q, m, a⟩ := a
  have set : ∀ {i : Nat} {P P' : RProc K}, s.procs[i]? = some P → L.Fix P P' → t.procs = s.procs.set i P' → Read t q := fun {i P P'} g f e => by
    obtain ⟨j, y⟩ := List.getElem?_of_mem m
    by_cases c : i = j
    · subst c; cases g.symm.trans y
      exact ⟨P', e ▸ List.mem_set (List.getElem?_eq_some_iff.1 g).1 _, f.2.1 ▸ a⟩
    · exact ⟨Q, List.mem_of_getElem? (i := j) (by rw [e, List.getElem?_set_ne c, y]), a⟩
  cases h with
  | same e => exact ⟨Q, e ▸ m, a⟩
  | put _ _ _ g f e => exact set g f.fix e
  | approve _ _ _ _ e => exact ⟨Q, e ▸ m, a⟩
  | task P _ _ _ _ _ _ _ _ _ e => exact ⟨Q, e ▸ List.mem_append_left _ m, a⟩
  | copy _ _ _ _ e => exact ⟨Q, e ▸ List.mem_append_left _ m, a⟩
  | first _ _ _ _ _ _ _ g _ f _ _ _ _ e => exact set g f e
  | emit _ _ _ _ _ _ _ g _ f _ _ _ _ _ _ e => exact set g f e
  | fail _ _ _ _ _ g _ f _ _ _ e => exact set g f.fix e
  | begin _ _ _ _ _ _ _ _ _ _ g _ f _ _ _ _ _ _ _ _ _ _ _ e => exact set g f e
theorem read_ctrl (U cap E np named) (s : RWorld K) (c) : All (fun r => ∀ q, Read s q → Read r.2 q) (rctrl U cap E np named s c) :=
  (L.rctrl_all U cap E np named s c).mono fun _ h q a => Read.eff (s := s.wake c) (by cases c <;> exact a) h

end E2E.AX
