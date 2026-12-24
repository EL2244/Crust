import NistP.GoSmall.Asm.Witness
import NistP.GoSmall.Asm.Forks
import NistP.GoSmall.Asm.Small
import NistP.GoSmall.Asm.SlowCode
/-! # drainSlowly -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- drainSlowly(w *uint64): as drain, with 64 words of the stack. -/
def slowCall (nD entry : Nat) : Contract :=
  ⟨entry, [⟨nD, 0, 520, true⟩, ⟨nD, 520, 536, false⟩, ⟨nD + 1, 0, 8, true⟩], [], [(.reg 4, .ptr nD 520), (.reg 5, .inp 0), (.cell nD 66, .ptr (nD + 1) 0), (.cell nD 65, .inp 1)],
    (.cell (nD + 1) 0, .c 0) :: (List.range 64).map (fun i => (.cell nD i, .c 0)) ++ (.cell nD 64, .inp 0) :: (.reg 4, .ptr nD 528) :: (.reg 5, .inp 0) ::
      regs ([0, 1, Loc.cf, Loc.zf, Loc.sf, Loc.of, Loc.v 0 0, Loc.v 0 1].map (·, .any)), .inp 1, [0]⟩

/-- STATUS: drainSlowly stores zero to its word and to its frame of 64 words, and returns; besides, it changes only the word that saves BP, AX, CX, X0 and the flags. -/
theorem drainSlowly_ok {env : Env} (hl : Loaded env slow) : ∃ entry, slow.labels.lookup "Lgo_drainslowly" = some entry ∧
    Meets env slow (slowCall slow.data.length entry) fun _ _ => True := by
  have : (slow.labels.lookup "Lgo_drainslowly").any (fun e => (under slow (slowCall slow.data.length e)
    (value% (stepsOf slow (slowCall slow.data.length (entryOf slow "Lgo_drainslowly"))))).isSome) = true := by kernel_decide
  obtain ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 this
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
  exact ⟨e, he, _, under_sound hl hf (total f), fun _ => trivial⟩

/-- STATUS: the premises of this contract can be met. -/
theorem slow_met (e : Nat) : Met slow (slowCall slow.data.length e) := .of (c1 := slowCall slow.data.length 0) (by kernel_decide)

/-- STATUS: what forks_ok and fences_ok say of the other programs. -/
theorem slow_plain : (forks slow = true ∧ slow.code.all (!·.forPublic) = true) ∧ Fenced slow := ⟨by decide +kernel, .of (by decide +kernel)⟩

end NistP.GoSmall.Asm
