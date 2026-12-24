import NistP.Small.Init.Handed
import NistP.Small.Clang.Mulx384Peer
import NistP.Small.Text.Mulx384Clang2
/-! # fastp_init, fastp_prepare_peer and fastp_ecdh_prepared in a row, over the assembly -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
variable {env : Isa.Core.Env}

/-- STATUS: init, prepare_peer and ecdh_prepared in a row (mulx384, cpu 2), all as clang reads it. -/
theorem handed_peer (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 2
    Handed env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D [0, 4]
      (written% (Mulx384.maker 2 1)) (written% (Clang.Mulx384.writer 2 0 3 none)) (written% (Text.Mulx384.clang 2 7 5 0)) (Text.Mulx384.head 2) (Mulx384.known 2) 5 0 :=
  .of (.inr rfl) (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) ⟨by decide, by kernel_decide⟩ (joined_mulx384 hl 2) (Prep.joined_mulx384 hl 2 3 (by decide)) (Text.joined_mulx384 hl 2)
    Mulx384.init2 Clang.Mulx384.peer_2_0_none Text.Mulx384.clang5_2_0

end NistP.Small.Init
