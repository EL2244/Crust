import Lang.PrintOnce
/-! For the static check of a list E of entries: the procedures that E calls, one for each name, and a lemma on names. -/
namespace Threshold.Lang.Kit
variable (E : List Proc)

/-- One procedure for each name. -/
def gather (l : List (Nat × Proc)) : Stmt → List (Nat × Proc)
  | .seq a b | .ite _ a b => gather (gather l a) b
  | .for _ _ _ b => gather l b
  | .call g body res .. => if (l.lookup (key g.name)).isSome then l else (key g.name, ⟨g, body, res⟩) :: gather l body
  | _ => l
def known : List (Nat × Proc) := E.foldl (fun l p => gather l p.body) []
theorem not_mem {l : List String} {n : String} (h : (!(l.map key).contains (key n)) = true) : n ∉ l := fun m => by
  rw [List.contains_iff_mem.2 (List.mem_map_of_mem m)] at h; cases h

end Threshold.Lang.Kit
