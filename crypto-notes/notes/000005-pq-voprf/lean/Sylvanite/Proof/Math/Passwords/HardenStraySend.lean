import Sylvanite.Proof.Math.Passwords.HardenStrayTr
/-! A lemma on lists: a pair found by `List.lookup` is a member of the list. -/
namespace Sylvanite.Pw.Harden.Stray
open Final Final.Uc Sylvanite.Comp

theorem mem_of_lookup {β} {l : List (Bytes × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

end Sylvanite.Pw.Harden.Stray
