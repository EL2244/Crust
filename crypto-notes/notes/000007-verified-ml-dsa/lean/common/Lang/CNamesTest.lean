import Lang.CNames
/-! Controls for Names: a local that hides a global, and a variable that has the name of another. -/
namespace MlDsa.Lang.C
def oneVar (n : String) : Proc := ⟨⟨"f", 0, [⟨n, .u64, .pub⟩, ⟨"y", .u64, .pub⟩], [], []⟩, .seq (.set 0 (.lit 1)) (.set 1 (.var 0)), .lit 0⟩
/-- The tree of oneVar "x" reads x under the names of the head. -/
example : ((ids (oneVar "x")).map (·.1)) = ["x", "y", "x"] := by rw [ids, tree]; simp [declared, oneVar, toS, obj, update, into, toC, S.ids, E.ids, Obj.id, Head.var, result, isLit, name, reserved, String.any, String.contains_char_eq, String.contains_bool_eq]; decide
/-- A variable that has the name of another one breaks Names. -/
example : ¬ Names ⟨[], [oneVar "y"], []⟩ := fun h => by
  have m0 : (name "y", Key.var 0) ∈ ids (oneVar "y") := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have m1 : (name "y", Key.var 1) ∈ ids (oneVar "y") :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  cases ((h.2.2.2.2 _ List.mem_cons_self _ m0).2.2.1 _ m1).1 rfl
/-- An array p of any length hides a table named len. -/
example : ¬ Names ⟨[⟨"len", .u8, #[]⟩], [⟨⟨"f", 0, [], [⟨"p", .u8, .pub, none, false⟩], []⟩, .skip, .lit 0⟩], []⟩ := fun h =>
  (h.2.2.2.2 _ List.mem_cons_self ("p" ++ "_len", .len 0)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))).2.1 (by decide +kernel)
#guard good (outerKeys [] [] []) (oneVar "x") && !good (outerKeys [] [] []) (oneVar "y")
end MlDsa.Lang.C
