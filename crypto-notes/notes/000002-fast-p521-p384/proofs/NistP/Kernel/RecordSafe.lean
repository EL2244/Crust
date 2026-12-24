import NistP.Kernel.Places
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Machine.Safe.Entry
import Isa.AbiExtract
import NistP.Machine.Compiled
/-! # Recording the jobs and wrappers that the search of the safety checker finds (not trusted), to be checked in the kernel -/
namespace Isa.Safe
open NistP
open NistP.Kernel Isa.Kernel Isa.Core X86

def foundJobs (p : Program) (text : String) : List (String × Job) :=
  (findJobs { prog := p, dataLabels := [], notes := [], lines := [] } text).toOption.getD []

def foundEntries (p : Program) (text : String) (entries : List (String × List Arg × Nat)) : List (String × Entry) :=
  let jobs := foundJobs p text
  entries.filterMap fun x => (findEntry p jobs x.1 x.2.1 x.2.2).toOption.map (x.1, ·)

/-- Recorded jobs and wrappers that go through, in the place of `safeRecorded`. -/
noncomputable def safeRecorded.chosen (p : Program) (_text : String) (entries : List (String × List Arg × Nat)) :
    List Job × List (String × Entry) :=
  Classical.epsilon fun r => safeGiven p entries r = true

@[kernel_rule] theorem safeLibrary_rule {p text entries jobs es} (_ : Hint ((foundJobs p text).map (·.2)) jobs)
    (_ : Hint (foundEntries p text entries) es) (h : safeGiven p entries (jobs, es) = true)
    (e : @safeRecorded = @safeRecorded.chosen) : safeLibrary p text entries = true := by
  simp only [safeLibrary, Bool.or_eq_true, e]
  exact .inr (Classical.epsilon_spec (p := fun r => safeGiven p entries r = true) ⟨_, h⟩)

kernelize checkWith
kernelize Top.check

end Isa.Safe
