import NistP.Small.A64.Setup384w
import NistP.Small.A64.Setup521
import NistP.Small.A64.Machine
import NistP.Small.Check.SettleA64
import Isa.Text
/-! # Injected faults: each is refused (label, first line behind it that starts so, its replacement, what is checked: a program of a field, its exit of INVERT or its wipe) -/
namespace NistP.Small.A64
open Isa

def faults : List (String × String × String × String) := [
  ("WMUL_row", "adcs", "nop", "384"), ("CHECK", "ccmp", "nop", "384"), ("reduce", "csel", "nop", "384"), ("reverse", "and w5", "nop", "384"),
  ("INVERT_step6", "ccmp x26", "ccmp x26, #0, #8, ne", "384"), ("INVERT_rest", "csinv", "csneg x26, x17, x17, ge", "384"), ("INVERT_steps", "ssra", "nop", "384"), ("INVERT_last", "mov x5", "mov x5, #0x400000", "384"),
  ("INVERT", "add x25, x25, #8", "add x25, x25, #4", "384"), ("scan384", "ushr v20", "ushr v20.4h, v20.4h, #2", "384"), ("scan384_negate", "sbfx", "sbfx x5, x5, #1, #1", "384"),
  ("scan384_negate", "sbfx", "tbz x5, #0, Lm_scan384_negate_st", "384"), ("DIGITS", "eor", "nop", "384"), ("DIGITS", "orr x13, x13, x8, lsl #15", "orr x13, x13, x8, lsl #14", "384"), ("END", "movi v7", "nop", "384"), ("clear_memory", "add x1, x27", "add x1, x27, #14", "wipe"), ("clear_stack", "str q0, [sp, #16]", "nop", "384"), ("END", "mov x27", "mov x27, #3", "384"),
  ("clear_memory", "stp", "add x28, x28, #32", "384"), ("return_kept", "ldp x21", "nop", "384"), ("return", "msr", "nop", "384"), ("MOV384", "ldp", "ldp q0, q1, [x0]", "384"),
  ("enter", ".inst 0xd503415f", "nop", "384"), ("enter_barrier", ".inst", "nop", "384"), ("enter", "mov x11", "ldr x11, [x3]", "384"), ("CHECK", "ccmp", "msr s3_3_c4_c2_5, xzr", "384"),
  ("STORE", "ubfx", "ldr x5, [sp, #400]\n  ldrb w5, [x5]\n  ubfx x5, x4, #16, #16", "384"), ("return_kept", "ldp x21", "ldp x21, x22, [x5]", "384"),
  ("INVERT_count", "umov", "umov w9, v0.s[0]", "exit"), ("INVERT_count", "orr v0.16b, v0.16b, v20", "nop", "exit"), ("INVERT_above", "umov w22", "umov w22, v10.s[1]", "384"), ("INVERT_close", "asr x8", "asr x8, x8, #32", "384"),
  ("INVERT_split", "eor x15", "nop", "384"), ("INVERT_last", "tst", "tst w9, #1", "384"), ("products384", "ldr x13", "ldr x13, [sp, #192]", "384"), ("reverse", "strb", "strb w5, [x0], #1", "384"),
  ("products384", "smlal2", "nop", "384"), ("squares384", "smull", "nop", "384+"), ("ADD384", "sshr", "nop", "384"), ("join384", "and", "nop", "384"), ("SET384", "ubfx", "ubfx x14, x5, #0, #47", "384"),
  ("status", "add", "nop", "wipe"), ("MUL384", "mov", "ptrue p0.d, vl2\n  mov x30, #64", "384"), ("END", "mov x17", "nop", "521s"), ("END", "movi v20", "nop", "wipe"),
  ("products384s", "sqrdmlah", "nop", "384s"), ("squares384s", "adr", "nop", "384s"), ("twice384s", "mla", "nop", "384s+"), ("MUL384s", "ptrue", "ptrue p0.d, vl1", "384s"), ("ADD384s", "sshr", "nop", "384s"),
  ("products521s", "smulh", "nop", "521s"), ("twice521s", "sqrdmulh", "nop", "521s+"), ("carry521s", "and", "nop", "521s"), ("scan521s_negate", "sub v0", "nop", "521s"), ("twice521", "smlal", "nop", "521+"),
  ("END", "movi v16", "ptrue p0.d, vl2\n  mul z16.d, z17.d, z17.d", "384s"),
  ("step384w", "bl Lm_plus384w", "bl Lm_minus384w", "384w"), ("step384w", "add x1", "add x1, x8, #0", "384w"), ("step384w", "sub x0", "nop", "384w"), ("twice384w_cut", "extr", "nop", "384w+"),
  ("single384w", "adcs", "nop", "384w"), ("GET384w", "stp", "nop", "384w"), ("scan384w_negate", "bic", "nop", "384w"),
  ("return_kept", "ldp x21", "mrs x9, s3_3_c4_c2_5\n  mov x9, #0\n  ldp x21, x22, [x29, #-128]", "modes"), ("enter", "mov x11", "str x19, [x28, #4000]\n  mov x11, #-1", "left"), ("enter_dsb", "dsb", ".inst 0xd50330ff\n  dsb nsh", "modes"), ("CHECK", "ccmp", ".inst 0xd50330ff\n  ccmp x5, #0, #4, cc", "384")]

def fields := [("384", setup384, Dumps.neon384), ("521", setup521, Dumps.neon521), ("384s", setup384s, Dumps.sve384), ("521s", setup521s, Dumps.sve521), ("384w", setup384w, Dumps.words384)]

/-- Signing, or (+) the comb of a point seen once, with DIT and SB. -/
def accepted (p : Isa.Core.Program) (how : String) : Bool :=
  let (U, D) := (fields.lookup (how.dropEndWhile '+').toString).getD (setup384, Dumps.neon384)
  let p := if U.F.name.endsWith "s" then p else only plain p
  let (pe, ps, p0, ms, i) := (only early p, only steady p, only (offered 0) p, if how == "modes" then [(256, 0), (264, 0), (272, 0)] else [(280, 0)], if how.endsWith "+" then 10 else 2)
  if how == "left" then
    let start := Done.start (.replicate bases.length ⟨0, [], []⟩)
    ((findUnits p U [] [(0, (forMode D 280).run 4)]).toOption.bind fun l => bareUnits p bases.length [] (widenAll p start l)).any fun d => d.ok && leftPasses p U d D ms (·.run 4)
  else if how == "exit" then (U.contracts p D (publicInverts p U.F D.programs)).all (U.early p D) else
  ((findUnits p U [] [(0, (forMode D 280).run i)]).toOption.bind (U.plan p0 [])).any fun d => d.ok && if how == "wipe" then wipePasses p pe ps p0 (only (offered 8) p) (only (offered 16) p) U d D ms else programPasses p pe ps p0 (only (offered 8) p) (only (offered 16) p) U d D ms i

/-- Judges the text with each fault, side by side; "?" stands for no fault. -/
def judged {α} [ToString α] (faults : List (String × String × String × α)) (accepted : Isa.Core.Program → α → Bool) : IO Unit := do
  let lines := (include_str "machine.S").splitOn "\n"
  let dir ← IO.FS.createTempDir
  let tasks ← faults.zipIdx.mapM fun ((label, old, new, how), k) => IO.asTask do
    let a := lines.idxOf s!"Lm_{label}:"
    let i := a + (lines.drop a).findIdx (·.trimAscii.startsWith old)
    if old != "?" && i == lines.length then return some s!"no {old} behind {label}"
    IO.FS.writeFile (dir / s!"{k}.S") ("\n".intercalate (lines.set i ("  " ++ new)))
    let p := (← Isa.Core.readFiles [(dir / s!"{k}.S").toString] (a64 := true)).prog
    return if accepted p how == (old == "?") then none else some s!"{label} {old} {how}: wrong verdict"
  let wrong ← tasks.filterMapM fun t => do IO.ofExcept (← IO.wait t)
  IO.FS.removeDirAll dir
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))

#eval judged (["384", "521", "384s", "521s", "384w", "384+", "384s+", "521s+", "521+", "384w+", "exit", "wipe", "modes", "left"].map ("END", "?", "", ·) ++ faults) accepted

end NistP.Small.A64
