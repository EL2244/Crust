import NistP.Small.Served.A64
import NistP.Small.A64.Left384
import NistP.Small.A64.Left384w
import NistP.Small.A64.Left521
/-! # What public runs of the fields without SVE leave, on the text as it is assembled -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
variable {env : Env}

theorem settled_base {A F r f} (h : Settled (onlyEnv plain env) base A (call base F r) f) : Settled env machine A (call machine F r) f := by
  rw [base_call, ← base_eq] at h
  exact h.imp fun _ h => ⟨only_valid h.1, h.2⟩

/-- STATUS: `leavesN` of neon384, neon521 and words384, where the premise is the text itself. -/
theorem leaves_machine (hl : Loaded env machine) : ∀ m ∈ modes, ∀ cpu pace, ∀ x ∈ [(field384, Dumps.neon384), (field521, Dumps.neon521), (field384w, Dumps.words384)],
    ∀ r ∈ publicRuns (inMode x.2 m.1 cpu pace), ∃ f, Settled env machine (aapcs m.2) (call machine x.1 r) f := fun m hm cpu pace =>
  List.forall_mem_cons.2 ⟨fun r hr => (leaves384 (base_loaded hl) m hm cpu pace r hr).imp fun _ => settled_base,
    List.forall_mem_cons.2 ⟨fun r hr => (leaves521 (base_loaded hl) m hm cpu pace r hr).imp fun _ => settled_base,
      List.forall_mem_cons.2 ⟨fun r hr => (leaves384w (base_loaded hl) m hm cpu pace r hr).imp fun _ => settled_base, nofun⟩⟩⟩

end NistP.Small.A64
