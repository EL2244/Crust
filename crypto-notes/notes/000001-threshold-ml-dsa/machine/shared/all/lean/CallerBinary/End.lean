import MoulinBinary.Lift
import MoulinBinary.Wide
import MoulinBinary.ShownOf
import Steps.KeptAll
import Steps.KeptFacts
import CallerProg.Ship
import CallerBinary.SrcOk
import CallerBinary.Binaries
import CallerBinary.Bin.ChecksX64Ok
import CallerBinary.Bin.ChecksA64Ok
/-! The tests of the calling program on machine code. -/
namespace Threshold.CCode.On
open Lang Processor Caller
open Small (Data wide_lowers lanedM held srcChecks onStore)

noncomputable def shows : Bool → Test → Processor.Place → List Nat → Tr
  | false => ChecksX64.data.lift Small.X64.full fun e => ChecksX64.data.held ChecksX64.keeps ChecksX64.data.wide srcChecks (entry e)
  | true => ChecksA64.data.lift Small.A64.view fun e => ChecksA64.data.held ChecksA64.keeps ChecksA64.data.wide srcChecks (entry e)
theorem entry_mem (e : Test) : entry e ∈ srcChecks.E.map (·.2) := Small.ChecksSrc.entries ▸ List.mem_map_of_mem (mem_entries e)
theorem store (e : Test) : onStore true (entry e).body = true := by cases e <;> decide +kernel
theorem ends {D : Data} (h : srcChecks.E.all (fun x => D.endsOk D.wide x.2) = true) (e : Test) : D.endsOk D.wide (entry e) = true ∨ False :=
  have ⟨x, hx, k⟩ := List.mem_map.1 (entry_mem e)
  .inl (k ▸ List.all_eq_true.1 h x hx)
/-- **Both binaries carry out the tests and keep the sheet**, in constant time, and calling programs that keep their rules exist. -/
theorem carried (i : Bool) : HoldsAll (checks entry i) entry (fun _ => False) (shows i) := by
  have c := fun e => List.all_eq_true.1 checked _ (List.mem_map_of_mem (mem_entries e))
  cases i
  · exact held (wide_lowers (ChecksX64.data.cfg fun _ => none) lanedM) Small.ChecksSrc.ok ChecksX64.ok ChecksX64.kept ChecksX64.places ChecksX64.small entry_mem store
      (ends ChecksX64.ending) c (by decide +kernel) (V := Small.X64.full) (.inl ⟨Small.X64.fast_eq, rfl⟩)
  · exact held (wide_lowers (ChecksA64.data.cfg fun _ => none) lanedM) Small.ChecksSrc.ok ChecksA64.ok ChecksA64.kept ChecksA64.places ChecksA64.small entry_mem store
      (ends ChecksA64.ending) c (by decide +kernel) (V := Small.A64.view) (.inr ⟨Small.A64.fast_eq, rfl⟩)
/-- The same on runs that count no steps, and all that a call shows is computed from public data. -/
theorem ended (i : Bool) : EndsAll (checks entry i) entry (fun _ => False) (shows i) ∧ EndsShown (checks entry i) entry (fun _ => False) (shows i) :=
  have h := carried i
  ⟨⟨Free.endsInPlace h.1, Free.endsSteady h.1 h.2.1, h.2.2⟩,
    Free.endsShown h.1 (shown_in h.1 fun e => List.all_eq_true.1 checked _ (List.mem_map_of_mem (mem_entries e)))⟩
/-- On strings on which the program does not fault, a call of a binary ends with the events of the program, and leaves stack, workspace and free registers zero. -/
theorem runs (i : Bool) (e : Test) (ins : List Bytes) (n : Ev.fault ∉ marks keccakOracle (entry e) ins) :
    Ended (checks entry i) entry e ins (· = marks keccakOracle (entry e) ins) := fun P junk s O r => by
  have n := fun m => n (Free.fault_marks.2 m)
  obtain ⟨G, h⟩ := (carried i).1
  obtain ⟨a, b⟩ := (h e P ins junk s O { r with } nofun).2 n
  exact ⟨_, Free.ends_real (carried i).1 r nofun n, by rw [a, marks_replace, ((h e P ins junk s _ { r with } nofun).1 n).1], b⟩
end Threshold.CCode.On
