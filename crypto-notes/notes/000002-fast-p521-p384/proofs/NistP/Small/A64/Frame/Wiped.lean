import NistP.Small.A64.Frame.Sound
import NistP.Small.A64.Frame.Wipe384
import NistP.Small.A64.Frame.Wipe521
import NistP.Small.A64.Frame.Wipe384w
import NistP.Small.A64.Frame.Wipe384s
import NistP.Small.A64.Frame.Wipe521s
/-! # END 1 alone clears the frame of the machine -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000
variable {env : Env}

theorem framed384 (hl : Loaded env base) : ∀ m ∈ modes, ∀ cpu pace, Framed env base (call base field384 (wipeRun (inMode Dumps.neon384 m.1 cpu pace))) m.2 := fun m hm cpu pace =>
  let ⟨ms, s, hs⟩ := List.mem_flatten.1 (show m ∈ groups384.flatten from hm)
  (call_in (wipeRun Dumps.neon384)).symm ▸ framePasses_sound hl baseQ_eq (quietly384 (baseQ_eq ▸ only_loaded hl)) (List.all_eq_true.1 frameWipe384 ms s) m hs

theorem framed521 (hl : Loaded env base) : ∀ m ∈ modes, ∀ cpu pace, Framed env base (call base field521 (wipeRun (inMode Dumps.neon521 m.1 cpu pace))) m.2 := fun m hm cpu pace =>
  let ⟨ms, s, hs⟩ := List.mem_flatten.1 (show m ∈ groups521.flatten from hm)
  (call_in (wipeRun Dumps.neon521)).symm ▸ framePasses_sound hl baseQ_eq (quietly521 (baseQ_eq ▸ only_loaded hl)) (List.all_eq_true.1 frameWipe521 ms s) m hs

theorem framed384w (hl : Loaded env base) : ∀ m ∈ modes, ∀ cpu pace, Framed env base (call base field384w (wipeRun (inMode Dumps.words384 m.1 cpu pace))) m.2 := fun m hm cpu pace =>
  let ⟨ms, s, hs⟩ := List.mem_flatten.1 (show m ∈ groups384w.flatten from hm)
  (call_in (wipeRun Dumps.words384)).symm ▸ framePasses_sound hl baseQ_eq (quietly384w (baseQ_eq ▸ only_loaded hl)) (List.all_eq_true.1 frameWipe384w ms s) m hs

theorem framed384s (hl : Loaded env machine) : ∀ m ∈ modes, ∀ cpu pace, Framed env machine (call machine field384s (wipeRun (inMode Dumps.sve384 m.1 cpu pace))) m.2 := fun m hm cpu pace =>
  let ⟨ms, s, hs⟩ := List.mem_flatten.1 (show m ∈ groups384s.flatten from hm)
  (call_in (wipeRun Dumps.sve384)).symm ▸ framePasses_sound hl machineQ_eq (quietly384s (machineQ_eq ▸ only_loaded hl)) (List.all_eq_true.1 frameWipe384s ms s) m hs

theorem framed521s (hl : Loaded env machine) : ∀ m ∈ modes, ∀ cpu pace, Framed env machine (call machine field521s (wipeRun (inMode Dumps.sve521 m.1 cpu pace))) m.2 := fun m hm cpu pace =>
  let ⟨ms, s, hs⟩ := List.mem_flatten.1 (show m ∈ groups521s.flatten from hm)
  (call_in (wipeRun Dumps.sve521)).symm ▸ framePasses_sound hl machineQ_eq (quietly521s (machineQ_eq ▸ only_loaded hl)) (List.all_eq_true.1 frameWipe521s ms s) m hs

/-- STATUS: on all fields and in all modes, END 1 alone leaves zeros in the frame of the machine, where the runs before it kept columns of products, and in 16 KiB below it. -/
theorem frame_wiped (hl : Loaded env machine) : ∀ x ∈ five, ∀ m ∈ modes, ∀ cpu pace, Emptied env machine (call machine x.1 (wipeRun (inMode x.2 m.1 cpu pace))) m.2 := by
  have b := base_loaded hl
  simp only [five, List.forall_mem_cons]
  exact ⟨fun m h u v => (base_call ▸ framed_base (framed384 b m h u v)).emptied, fun m h u v => (base_call ▸ framed_base (framed521 b m h u v)).emptied,
    fun m h u v => (base_call ▸ framed_base (framed384w b m h u v)).emptied, fun m h u v => (framed384s hl m h u v).emptied, fun m h u v => (framed521s hl m h u v).emptied, nofun⟩

end NistP.Small.A64
