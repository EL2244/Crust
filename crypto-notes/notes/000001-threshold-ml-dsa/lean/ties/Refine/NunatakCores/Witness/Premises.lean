import Refine.NunatakCores.Statement.Circuit
import Refine.NunatakCores.Statement.Honest
import Refine.NunatakCores.Witness.Party
/-! # Lawful gates, and a team of signers -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical

/-- Gates on bits in the clear. -/
def clear : circuit.Gates Unit Bool Bool where
  coremarkerCopyInst := ⟨{ clone := .ok }⟩
  HandleInst := ⟨⟨{ clone := .ok }⟩⟩
  ready _ _ := .ok 0#usize
  xor c a b := .ok (a ^^ b, c)
  not c a := .ok (!a, c)
  and c a p := .ok (a && p, c)
  flip c a p := .ok (a ^^ p, c)
  keep c l e := .ok (l.val.foldr (fun x y => (x.1 && x.2) ^^ y) (e.getD false), c)
def bit (b : Bool) : Bit := b.toNat
/-- **Gates in the clear are lawful,** and the script for a carry returns on them. -/
theorem lawful : Lawful clear (fun _ => True) bit bit ∧ Gate.carry clear [true] [] [true] () = .ok (true, ()) := by
  have x : ∀ a b, bit (a ^^ b) = bit a + bit b := by decide
  have m : ∀ a b, bit (a && b) = bit a * bit b := by decide
  have inj {a b : Bool × Unit} (h : (.ok a : Result _) = .ok b) : a = b := by simpa using h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by
    simp [Gate.carry, Gate.group, Gate.and, Gate.flip, item, clear, List.range_succ, Bind.bind, StateT.bind, pure, StateT.pure]⟩
  · rintro c a b _ _ h -; cases inj h; exact ⟨trivial, x a b⟩
  · rintro c a _ _ h -; cases inj h; exact ⟨trivial, by cases a <;> decide⟩
  · rintro c a b _ _ h -; cases inj h; exact ⟨trivial, m a b⟩
  · rintro c a b _ _ h -; cases inj h; exact ⟨trivial, x a b⟩
  · rintro c l e _ _ h -
    cases inj h
    refine ⟨trivial, ?_⟩
    induction l.val with
    | nil => cases e <;> simp [bit]
    | cons a l ih => rw [List.foldr_cons, x, m, ih, List.map_cons, List.sum_cons, add_assoc]

/-- **Two of three form a team,** with shares that fit. -/
theorem team : ∃ g sh layer, Team g 3 sh layer ∧ ∀ j ∈ members 3, FitShare (sh j) := by
  obtain ⟨sh, -, hs, -, -, ep, -⟩ := share oneBlock oneBlock_row 0#usize (by decide)
  have two : members 3 = {0, 1} := by decide +kernel
  refine ⟨sh.group, fun j => { sh with me := if j = 0 then 0#usize else 1#usize }, fun _ => [], ⟨ep ▸ oneBlock_row, ?_, ?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · rw [ep]; exact ⟨by show (members 3).card = 2; decide +kernel, by show 3 < 2 ^ 3; omega⟩
  · simp [two]
  · intro j _
    refine { hs with me := ?_ }
    show (if j = 0 then 0#usize else 1#usize).val < sh.group.profile.n.val
    rw [ep]; split_ifs <;> decide
end Refine.NunatakCores.Witness
