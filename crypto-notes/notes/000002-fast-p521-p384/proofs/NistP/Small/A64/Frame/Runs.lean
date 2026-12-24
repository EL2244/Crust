import NistP.Small.A64.Ends.Framed384
import NistP.Small.A64.Ends.Framed521
import NistP.Small.A64.Ends.Framed384w
import NistP.Small.A64.Ends.Framed384s
import NistP.Small.A64.Ends.Framed521s
/-! # The runs on secrets clear the frame of the machine -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000
variable {env : Env}

/-- STATUS: on all fields and in all modes, with out apart from the inputs, each run on secrets leaves zeros in the frame of the machine and in 16 KiB below it. -/
theorem frame_cleared (hl : Loaded env machine) : ∀ x ∈ five, ∀ m ∈ modes, ∀ cpu pace, ∀ i < 19, (x.2.run i).secret → Emptied env machine (call machine x.1 ((inMode x.2 m.1 cpu pace).run i)) m.2 := by
  have b := base_loaded hl
  simp only [five, List.forall_mem_cons (a := (_, _))]
  exact ⟨fun m h u v i k s => (base_call ▸ framed_base (framedRuns384 b m h u v i k s)).emptied, fun m h u v i k s => (base_call ▸ framed_base (framedRuns521 b m h u v i k s)).emptied,
    fun m h u v i k s => (base_call ▸ framed_base (framedRuns384w b m h u v i k s)).emptied, fun m h u v i k s => (framedRuns384s hl m h u v i k s).emptied,
    fun m h u v i k s => (framedRuns521s hl m h u v i k s).emptied, nofun⟩

/-- STATUS: the stack that these runs, and END 1 alone, have and clear is 16 KiB below a frame of 640 bytes. -/
theorem frame_deep : ∀ x ∈ five, ∀ m cpu pace, let E := inMode x.2 m cpu pace
    ∀ r ∈ wipeRun E :: ((List.range 19).map E.run).filter (·.secret), deep (call machine x.1 r).toRun = 16384 ∧ (call machine x.1 r).stack = 16384 + 640 := fun x hx m cpu pace => by
  have a : frame machine = 624 := by kernel_decide
  have b : five.all (fun x => (List.range 19).all fun i => !(x.2.run i).secret || (decode ((x.2.run i).prog.getLastD 0)).n == 1) = true := by kernel_decide
  have one (r : Run) (h : (decode (r.prog.getLastD 0)).n = 1) : deep (call machine x.1 r).toRun = 16384 ∧ (call machine x.1 r).stack = 16384 + 640 := by simp only [call, deep, h, a]; simp
  refine List.forall_mem_cons.2 ⟨one _ (by simp [wipeRun, decode]), fun r hr => one r ?_⟩
  obtain ⟨hr, s⟩ := List.mem_filter.1 hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  have := List.all_eq_true.1 (List.all_eq_true.1 b x hx) i hi
  rw [show (inMode x.2 m cpu pace).run i = _ from run_with x.2 _ i] at s ⊢
  simpa [show (x.2.run i).secret = true from s] using this

end NistP.Small.A64
