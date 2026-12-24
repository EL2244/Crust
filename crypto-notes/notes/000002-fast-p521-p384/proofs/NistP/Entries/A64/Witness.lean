import NistP.Entries.Premises
import Isa.A64.Abi
/-! # The premises of the AArch64 statements can be met -/
namespace NistP.Entries.A64.Witness
open NistP Isa Isa.Core Isa.X86 NistP.Entries.Witness Isa.Witness

def reg (l : Loc) : W := if l = 285 then BitVec.ofNat 64 (2^62) else if l = 20 then 0 else BitVec.ofNat 64 (2^60 + 2^32 * (l % 128))

/-- STATUS: for every program and signature of moderate size there is a state at which the program is loaded and the premises of
`Aapcs` hold (FPCR is 0). -/
theorem premises64 (p : Program) (g : Sig) (h : moderate p g = true) (hx : g.mx = none ∨ g.mx = some 0) :
    Loaded (env p) p ∧ A64.Pre (env p) p g ⟨reg, mem p, BitVec.ofNat 64 g.entry⟩ := by
  have old := premises p g h
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hD⟩, ha⟩, hA⟩, hs⟩, hm⟩ := h
  have hrsp : (reg A64.spLoc).toNat = 2^62 := by decide
  have hfl : (A64.floor g reg).toNat = 2^62 - g.stack := by
    rw [A64.floor, BitVec.toNat_sub, hrsp, BitVec.toNat_ofNat]; omega
  have harg : ∀ i, i < 6 → (reg (A64.argReg i)).toNat = 2^60 + 2^32 * (39 + 8 * i) := by
    intro i hi; interval_cases i <;> decide
  have hdat : ∀ j, j < 2^16 → ((env p).sym (.data j)).toNat = 2^32 * (j+1) := by
    intro j hj; simp only [env, BitVec.toNat_ofNat]; omega
  refine ⟨old.1, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (reg A64.spLoc).toNat % 16 = 0
    rw [hrsp]; decide
  · intro v hv; show reg A64.fpcrLoc = v
    rcases hx with e | e <;> rw [e] at hv
    · cases hv
    · cases hv; decide
  · show g.stack ≤ (reg A64.spLoc).toNat
    rw [hrsp]; omega
  · intro j d hj
    have hjl : j < p.data.length := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨h1, h2⟩ := hD d (List.mem_of_getElem? hj)
    have e := hdat j (by omega)
    have o := old.2.data j d hj
    refine ⟨o.1, o.2.1, o.2.2.1, ?_, ?_⟩
    · show Apart _ _ (A64.floor g reg) _
      simp only [Apart, e, hfl]; omega
    · intro i a hi _
      have hil : i < g.args.length := (List.getElem?_eq_some_iff.1 hi).1
      have := harg i (by omega)
      show Apart _ _ (reg (A64.argReg i)) _
      simp only [Apart, e, this]; omega
  · intro i a hi
    have hil : i < g.args.length := (List.getElem?_eq_some_iff.1 hi).1
    have h1 := harg i (by omega)
    have h2 := hA a (List.mem_of_getElem? hi)
    refine ⟨?_, ?_, ?_⟩
    · show (reg (A64.argReg i)).toNat + _ ≤ _
      rw [h1]; omega
    · show Apart (reg (A64.argReg i)) _ (A64.floor g reg) _
      simp only [Apart, h1, hfl]; omega
    · intro j b hj hne _ _
      have hjl : j < g.args.length := (List.getElem?_eq_some_iff.1 hj).1
      have h3 := harg j (by omega)
      have h4 := hA b (List.mem_of_getElem? hj)
      show Apart (reg (A64.argReg i)) _ (reg (A64.argReg j)) _
      simp only [Apart, h1, h3]; omega

end NistP.Entries.A64.Witness
