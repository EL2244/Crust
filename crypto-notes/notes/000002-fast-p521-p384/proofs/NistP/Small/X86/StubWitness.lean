import NistP.Small.X86.StrictAvx2384
import NistP.Small.X86.StrictAvx2521
import NistP.Small.X86.StrictIfma384
import NistP.Small.X86.StrictIfma521
import NistP.Small.X86.StrictIfma128384
import NistP.Small.X86.StrictIfma128521
import NistP.Small.X86.StrictMulx384
import NistP.Small.X86.StrictMulx521
import NistP.Entries.Premises
/-! # The premises of the statements on the stubs can be met -/
namespace NistP.Small.X86.StubWitness
open Isa hiding rsp rax
open Isa.Core
open Isa.X86 hiding rsp rax
open Isa.Witness (moderate)
open NistP.Entries.Witness (env reg mem premises)
set_option maxRecDepth 100000

theorem slot_free {p : Program} {g : Sig} (h : moderate p g = true) (x) (w : Isa.Within x (reg g Isa.rsp) 8) : ¬ InData (env p) p x := by
  rintro ⟨j, d, hj, a, b⟩
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hd⟩, hD⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hl : j < 2^16 := Nat.lt_trans (List.getElem?_eq_some_iff.1 hj).1 hd
  have e : ((env p).sym (.data j)).toNat = 2^32 * (j + 1) := by simp only [env, BitVec.toNat_ofNat]; omega
  have r : (reg g Isa.rsp).toNat = 2^62+8 := by simp [reg, Isa.rsp]
  have := (hD d (List.mem_of_getElem? hj)).2
  have := w.1
  omega

/-- The program is loaded, and from a state that meets the precondition it runs to its return on the watched machine while others write `a`. -/
def ReturnsWatched (p : Program) (name : String) (args : List Isa.Arg) (stack : Nat) (a : Isa.Writes) : Prop :=
  ∃ e v s n r tr w, let g : Sig := { entry := e, args, stack, «alias» := true }
    p.labels.lookup name = some e ∧ Loaded v p ∧ g.Pre v p s ∧
    watched v p g s.reg n (fun _ _ => 0) a s (.start s) = some (r, tr, w) ∧ w.calls = [] ∧ r.rip = s.mem.word (s.reg Isa.rsp) 8 0

theorem strict_runs {p name args stack spec} (h : ∀ env, Loaded env p → PublicStrict env p name args stack spec)
    (m : moderate p { entry := 0, args, stack, «alias» := true } = true) (a : Isa.Writes) : ReturnsWatched p name args stack a := by
  obtain ⟨e, l, ⟨_, _, _, _, k⟩, -⟩ := h _ (premises _ _ m).1
  have m' : moderate p { entry := e, args, stack, «alias» := true } = true := m
  obtain ⟨mm, n, s', hh, w, hm, en, wt, rp, -, -, hc, -⟩ := k _ (fun _ _ => 0) a (premises _ _ m').2 (slot_free m')
  refine ⟨e, _, _, n, hh, _, w, l, (premises _ _ m).1, (premises _ _ m').2, wt, hc, ?_⟩
  rw [rp, en.2.1.rip]
  have z : ∀ x, Isa.Within x (reg { entry := e, args, stack, «alias» := true } Isa.rsp) 8 → mm x = mem p x := fun x hx =>
    (hm x).elim id fun ⟨o, _⟩ => by
      have r : (reg { entry := e, args, stack, «alias» := true } Isa.rsp).toNat = 2^62+8 := by simp [reg, Isa.rsp]
      have hs : stack ≤ 2^32 := by simp only [moderate, Bool.and_eq_true, decide_eq_true_eq] at m; exact m.1.2
      have := o.2.1 (by
        have f : (Sig.floor { entry := e, args, stack, «alias» := true } (reg { entry := e, args, stack, «alias» := true })).toNat = 2^62+8 - stack := by
          rw [Sig.floor, BitVec.toNat_sub, r, BitVec.toNat_ofNat]; simp only []; omega
        have := hx.1; have := hx.2
        exact ⟨by simp only [] at *; omega, by simp only [] at *; omega⟩)
      have := hx.1
      simp only [redZone] at *; omega
  have r : reg { entry := e, args, stack, «alias» := true } Isa.rsp = BitVec.ofNat 64 (2^62+8) := by simp [reg, Isa.rsp]
  simp only [r] at z ⊢
  simp only [Mem.word, Mem.readNat, show min 8 (8 - 8 * 0) = 8 from rfl]
  repeat rw [z _ (by decide +kernel)]


def Returns (p : Program) (f : String) (D : Dump) : Prop :=
  ∀ i < 112, ∀ a, ReturnsWatched p (Stub.name f i) (Stub.args (Stub.case D i)) (Stub.stack (Stub.case D i)) a

def fits (p : Program) (D : Dump) : Bool :=
  (List.range 112).all fun i => moderate p { entry := 0, args := Stub.args (Stub.case D i), stack := Stub.stack (Stub.case D i), «alias» := true }

theorem returns {p f D} (h : ∀ env, Loaded env p → ∀ i < 112, Stub.Kept env p f i (Stub.case D i)) (m : fits p D = true) : Returns p f D :=
  fun i hi a => strict_runs (fun e l => (h e l i hi).1) (List.all_eq_true.1 m i (List.mem_range.2 hi)) a

/-- STATUS: witness: for each of the 896 stubs there are an environment and a state that meet the premises of strict_f, and from there, whatever
others write, a watched run to the return. -/
theorem stubs_return : Returns StrictAvx2384.prog "avx2384" Dumps.avx2384 ∧
    Returns StrictAvx2521.prog "avx2521" Dumps.avx2521 ∧
    Returns StrictIfma384.prog "ifma384" Dumps.ifma384 ∧
    Returns StrictIfma521.prog "ifma521" Dumps.ifma521 ∧
    Returns StrictIfma128384.prog "ifma128384" Dumps.ifma128384 ∧
    Returns StrictIfma128521.prog "ifma128521" Dumps.ifma128521 ∧
    Returns StrictMulx384.prog "mulx384" Dumps.mulx384 ∧
    Returns StrictMulx521.prog "mulx521" Dumps.mulx521 :=
  ⟨returns (fun _ => StrictAvx2384.strict_avx2384) (by decide +kernel),
    returns (fun _ => StrictAvx2521.strict_avx2521) (by decide +kernel),
    returns (fun _ => StrictIfma384.strict_ifma384) (by decide +kernel),
    returns (fun _ => StrictIfma521.strict_ifma521) (by decide +kernel),
    returns (fun _ => StrictIfma128384.strict_ifma128384) (by decide +kernel),
    returns (fun _ => StrictIfma128521.strict_ifma128521) (by decide +kernel),
    returns (fun _ => StrictMulx384.strict_mulx384) (by decide +kernel),
    returns (fun _ => StrictMulx521.strict_mulx521) (by decide +kernel)⟩

end NistP.Small.X86.StubWitness
