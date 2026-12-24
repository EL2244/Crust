import NistP.GoSmall.Check.Dump
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Kernel.Loops
import Isa.ReachTactic
import NistP.Machine.X86.Twins
/-! # The programs of the theorems are those of the texts

Lean's elaborator reads ifma.S, avx2.S and neon.S with compiled code.  Here the kernel reads them again, with the parsers of `Twins`. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Lean Meta Elab

set_option maxRecDepth 100000

set_option maxHeartbeats 0
set_option Elab.async false

/-- All but the instructions; `code` are their lines, and `names` those of the data. -/
def framed (lines code : List Str) (names : List String) (p : Program) : Bool :=
  (Dump.blocks (lines.dropWhile (!Dump.isData ·)).reverse [] []).any fun data =>
    p.data == data.map (·.2) && p.labels == Dump.labels (lines.takeWhile (!Dump.isData ·)) 0 && decide (p.labels.map (·.1) ++ data.map (·.1)).Nodup &&
    (names == data.map (·.1) && code == (lines.takeWhile (!Dump.isData ·)).filter (!Dump.isLabel ·) && code.length == p.code.length)
def reads (raw : Str → P RawInstr) (code : List Str) (names : List String) (p : Program) (a k : Nat) : Bool :=
  (((code.zip p.code).drop a).take k).all fun x => Dump.instr raw p.labels names x.1 == some x.2

theorem reads_add {raw code names p a k n} (h : reads raw code names p a k = true) (r : reads raw code names p (a + k) n = true) : reads raw code names p a (k + n) = true := by
  unfold reads at *; rw [List.take_add, List.all_append, h, List.drop_drop, r]; rfl

theorem holds_sound {raw} {header : String} {more text p} (lines code : List Str) (names) (e : text = lines.map String.ofList)
    (ends : text[0]? = some s!"#include \"{header}\"" ∧ (text[1]?.any (Dump.isComment ·.toList) ∧ text[2]? = some "FASTP_TEXT go_small" ∧ (text.drop 3).take more.length = more) ∧ text.getLast? = some "")
    (h : framed (lines.drop (3 + more.length)).dropLast code names p = true) {n} (len : code.length ≤ n) (f : reads raw code names p 0 n = true) : Dump.Holds raw header more text p := by
  unfold Dump.Holds
  rw [show (text.drop (3 + more.length)).dropLast.map String.toList = (lines.drop (3 + more.length)).dropLast by simp [e, ← List.map_drop, ← List.map_dropLast, Function.comp_def]]
  refine ⟨ends.1, ends.2.1, ends.2.2, ?_⟩
  simp only [framed, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨data, a, ⟨⟨b, c⟩, d⟩, ⟨rfl, rfl⟩, l⟩ := h
  rw [reads, List.drop_zero, List.take_of_length_le (by rw [List.length_zip]; omega), List.all_eq_true] at f
  refine ⟨data, a, b, c, d, List.ext_getElem (by simpa using l) fun i h1 h2 => ?_⟩
  simp only [List.length_map] at h1 h2
  simpa using f (_, _) (List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip]; omega, List.getElem_zip⟩)

elab "include_chars " f:str : term => return toExpr (((← Isa.readSource f.getString).splitOn "\n").map (·.toList))
elab "include_code " f:str : term => return toExpr (((((← Isa.readSource f.getString).splitOn "\n").map (·.toList)).takeWhile (!Dump.isData ·)).filter fun l => l.take 2 == [' ', ' '] || l.take 10 == "FASTP_ADR ".toList)
elab "include_names " f:str : term => return toExpr ((((← Isa.readSource f.getString).splitOn "\n").filter (Dump.isData ·.toList)).map fun l => String.ofList ('L' :: l.toList.drop 13))

end NistP.GoSmall.Asm
