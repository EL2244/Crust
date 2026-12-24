import NistP.GoSmall.Asm.Offset
import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Asm.Avx2Code
/-! # drain, zeroRegisters and the fences -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- STATUS: drain stores zero to its word and to its frame of 80 words, and returns; besides, it changes only the word that saves BP, AX, CX, X0 and the flags. -/
theorem drain_ok {env : Env} (hl : Loaded env ifma) : ∃ entry, ifma.labels.lookup "Lgo_drain" = some entry ∧
    Meets env ifma (drainCall ifma.data.length entry) fun _ _ => True := by
  have : (ifma.labels.lookup "Lgo_drain").any (fun e => (under ifma (drainCall ifma.data.length e)
    (value% (stepsOf ifma (drainCall ifma.data.length (entryOf ifma "Lgo_drain"))))).isSome) = true := by kernel_decide
  obtain ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 this
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
  exact ⟨e, he, _, under_sound hl hf (total f), fun _ => trivial⟩

/-- STATUS: zeroRegisters zeroes the registers of each level, sets the flags to constants, returns, and changes nothing else. -/
theorem zeroRegisters_ok {env : Env} (hl : Loaded env ifma) : ∃ entry, ifma.labels.lookup "Lgo_zeroregisters" = some entry ∧
    ∀ level ∈ [0, 1, 2], Meets env ifma (zeroCall ifma.data.length entry level) fun _ _ => True := by
  have : (ifma.labels.lookup "Lgo_zeroregisters").any (fun e => allWith (fun l k => (under ifma (zeroCall ifma.data.length e l) k).isSome) [0, 1, 2]
    (value% ([0, 1, 2].map fun l => stepsOf ifma (zeroCall ifma.data.length (entryOf ifma "Lgo_zeroregisters") l)))) = true := by kernel_decide
  obtain ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 this
  refine ⟨e, he, fun l m => ?_⟩
  obtain ⟨_, h⟩ := allWith_spec h l m
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, under_sound hl hf (total f), fun _ => trivial⟩

/-- An lfence follows each ldmxcsr and vldmxcsr. -/
def Fenced (p : Program) : Prop :=
  ∀ i < p.code.length, (p.code[i]?.map (·.mn)) ∈ [some (.v .ldmxcsr), some (.v .vldmxcsr)] → (p.code[i + 1]?.map (·.mn)) = some (.s .lfence)

theorem Fenced.of {p : Program} (h : ((p.code.zip (p.code.tail.map some ++ [none])).zipIdx.all fun x => 
    (![.v .ldmxcsr, .v .vldmxcsr].contains x.1.1.mn || x.1.2.map (·.mn) == some (.s .lfence))) = true) : Fenced p := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  refine fun i hi m => (h ((p.code[i], p.code[i + 1]?), i) (List.mem_zipIdx_iff_getElem?.2 ?_)).resolve_left fun k => k ?_
  · rw [List.getElem?_zip_eq_some]
    refine ⟨List.getElem?_eq_getElem hi, ?_⟩
    by_cases c : i + 1 < p.code.length
    · rw [List.getElem?_append_left (by simp; omega)]; simp [c]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_none (l := p.code) (by omega)]
      simp [show i - (p.code.length - 1) = 0 by omega]
  · simpa [hi] using m

/-- STATUS: an lfence follows each ldmxcsr and vldmxcsr in both programs; the models give lfence no effect, so this is said of the texts. -/
theorem fences_ok : Fenced ifma ∧ Fenced avx2 := ⟨.of (by decide +kernel), .of (by decide +kernel)⟩

/-- STATUS: the models perform a load under a mask in full, so this is said of the text: the two loads of digits are under K7, set from all ones cut to the count in CX. -/
theorem masks_ok : (ifma.code.zipIdx.filter (·.1.mn == .v .vmovdqu16)).map (fun x => (ifma.code.drop (x.2 - 3)).take 4) = List.replicate 2
    [{ mn := .s .mov, ops := [.r 0 64, .imm (-1)] }, { mn := .s .bzhi, ops := [.r 0 64, .r 0 64, .r 1 64] }, { mn := .v .kmovw, ops := [.k 7, .r 0 32] },
     { mn := .v .vmovdqu16, ops := [.v 0 128, .mem { base := some 2, disp := 0 }], mask := 7, zero := true }] := by decide +kernel

end NistP.GoSmall.Asm
