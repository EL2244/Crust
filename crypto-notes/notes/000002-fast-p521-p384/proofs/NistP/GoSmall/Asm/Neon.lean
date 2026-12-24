import NistP.GoSmall.Asm.Look
import NistP.GoSmall.Asm.Runs.Three
/-! # Two units of words_arm64.s -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- STATUS: scanThree, as Go linked it, looks three limbs of four entries up in constant time. -/
theorem scanThree_ok {env : Env} (hl : Loaded env armv8) : ∃ entry, armv8.labels.lookup "Lgo_scanthree" = some entry ∧
    ∀ groups ∈ [1, 2, 4, 8, 16, 32, 64], ∀ limbs ∈ [6, 9], Meets env armv8 (threeCall armv8.data.length entry groups limbs) (threeLook groups).Holds := by
  obtain ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 Runs.three
  exact ⟨e, he, threeOk_sound hl h⟩

/-- STATUS: zeroRegistersArm zeroes x0–x17, x19–x27 and the vector registers, sets the flags to constants, and changes nothing else. -/
theorem zeroRegistersArm_ok {env : Env} (hl : Loaded env armv8) : ∃ entry, armv8.labels.lookup "Lgo_zeroregistersarm" = some entry ∧
    Meets env armv8 (zeroCallArm entry) fun _ _ => True := by
  have : (armv8.labels.lookup "Lgo_zeroregistersarm").any (fun e => (under armv8 (zeroCallArm e)
    (value% (stepsOf armv8 (zeroCallArm (entryOf armv8 "Lgo_zeroregistersarm"))))).isSome) = true := by kernel_decide
  obtain ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 this
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
  exact ⟨e, he, _, under_sound hl hf (total f), fun _ => trivial⟩

end NistP.GoSmall.Asm
