import Isa.Realizable
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Order.Interval.Finset.Nat
/-! # For every program and signature of moderate size there are an environment in which the program is loaded and a state that meets the precondition -/
namespace NistP.Entries.Witness
open Isa.Witness
open Isa hiding rsp
open Isa.Core
open Isa.X86 hiding rsp
local notation "rsp" => Isa.rsp

def env (p : Program) : Env := ⟨fun a => (p.code[a.toNat]?).map (·, a + 1), fun | .code i => BitVec.ofNat 64 i | .data j => BitVec.ofNat 64 (2^32 * (j+1))⟩
def reg (g : Sig) (l : Loc) : W := if l = 4 then BitVec.ofNat 64 (2^62+8) else if l = 20 then g.mx.getD 0 else if l = 24 then g.k0.getD 0 else BitVec.ofNat 64 (2^60 + 2^32 * (l % 16))
def mem (p : Program) : Mem := fun a => byteOf ((p.data.getD (a.toNat / 2^32 - 1) default).words) (if a.toNat % 2^32 = 0 then 0 else a.toNat % 2^32)

/-- STATUS: for programs and signatures of moderate size, `Loaded` and the precondition of `SysV` hold together of some environment
and state. -/
theorem premises (p : Program) (g : Sig) (h : moderate p g = true) :
    Loaded (env p) p ∧ g.Pre (env p) p ⟨reg g, mem p, BitVec.ofNat 64 g.entry⟩ := by
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hD⟩, ha⟩, hA⟩, hs⟩, hm⟩ := h
  have hrsp : (reg g rsp).toNat = 2^62+8 := by simp [reg, Isa.rsp]
  have hfl : (g.floor (reg g)).toNat = 2^62+8 - g.stack := by
    rw [Sig.floor, BitVec.toNat_sub, hrsp, BitVec.toNat_ofNat]; omega
  have harg : ∀ i, i < 6 → (reg g (argReg i)).toNat = 2^60 + 2^32 * argReg i ∧ argReg i < 10 := by
    intro i hi; interval_cases i <;> simp [reg, argReg]
  have hinj : ∀ i j, i < 6 → j < 6 → i ≠ j → argReg i ≠ argReg j := by
    intro i j hi hj; interval_cases i <;> interval_cases j <;> simp [argReg]
  have hdat : ∀ j, j < 2^16 → ((env p).sym (.data j)).toNat = 2^32 * (j+1) := by
    intro j hj; simp only [env, BitVec.toNat_ofNat]; omega
  refine ⟨?_, rfl, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i ins hi
    have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [env, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  · show (reg g rsp).toNat % 16 = 8
    rw [hrsp]; decide
  · intro _; show (reg g Loc.mxcsr).toNat < _
    simpa [reg, Loc.mxcsr] using hm
  · exact fun v hv => ⟨show reg g Loc.mxcsr = v by simp [reg, Loc.mxcsr, hv], fun k hk => show reg g (Loc.k 0) = k by simp [reg, Loc.k, hk]⟩
  · show g.stack ≤ (reg g rsp).toNat ∧ (reg g rsp).toNat + 8 ≤ _
    rw [hrsp]; omega
  · intro j d hj
    have hjl : j < p.data.length := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨h1, h2⟩ := hD d (List.mem_of_getElem? hj)
    have e := hdat j (by omega)
    refine ⟨?_, by rw [e]; omega, ?_, ?_, ?_⟩
    · rw [e]; exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h1) _)
    · intro o ho
      have : ((env p).sym (.data j) + BitVec.ofNat 64 o).toNat = 2^32 * (j+1) + o := by
        rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
      show mem p _ = _
      rw [mem, this]
      have a1 : (2^32 * (j+1) + o) / 2^32 - 1 = j := by omega
      have a2 : (2^32 * (j+1) + o) % 2^32 = o := by omega
      rw [a1, a2, List.getD_eq_getElem?_getD, hj]
      split <;> simp_all
    · show Apart _ _ (g.floor (reg g)) _
      simp only [Apart, e, hfl]; omega
    · intro i a hi _
      have hil : i < g.args.length := (List.getElem?_eq_some_iff.1 hi).1
      have := harg i (by omega)
      show Apart _ _ (reg g (argReg i)) _
      simp only [Apart, e, this.1]; omega
  · intro i a hi
    have hil : i < g.args.length := (List.getElem?_eq_some_iff.1 hi).1
    have h1 := harg i (by omega)
    have h2 := hA a (List.mem_of_getElem? hi)
    refine ⟨?_, ?_, ?_⟩
    · show (reg g (argReg i)).toNat + _ ≤ _
      rw [h1.1]; omega
    · show Apart (reg g (argReg i)) _ (g.floor (reg g)) _
      have hl := h1.2
      simp only [Apart, h1.1, hfl]; generalize argReg i = x at *; simp only [Loc] at *; omega
    · intro j b hj hne _ _
      have hjl : j < g.args.length := (List.getElem?_eq_some_iff.1 hj).1
      have h3 := harg j (by omega)
      have h4 := hA b (List.mem_of_getElem? hj)
      have h5 := hinj i j (by omega) (by omega) hne
      show Apart (reg g (argReg i)) _ (reg g (argReg j)) _
      simp only [Apart, h1.1, h3.1]
      have : argReg i < argReg j ∨ argReg j < argReg i := Nat.lt_or_gt_of_ne h5
      generalize argReg i = x at *; generalize argReg j = y at *
      simp only [Loc] at *; omega

end NistP.Entries.Witness
