import NistP.Small.Cpu.Sound
/-! # The choice of a field -/
namespace NistP.Small.Text
open Isa NistP.Edge NistP.Edge.Sym NistP.SmallBase.Words NistP.Small.Cpu

def choice (bits : ℕ) : Sum := ⟨"curve.c:choose", [.num bits, .word], [], false, true, 0, none⟩
/-- For all words cpu, choose of curve.c returns the field that the bits of cpu name. -/
def Chooses (P : Program) (bits : ℕ) (want : (ℕ → Bool) → ℕ) : Prop :=
  Acts P (choice bits) fun x y => y.getD 0 0 = .ofNat 64 (want (x.getD 0 0).toNat.testBit)

def leftOut (s : ℕ) : String := " ".intercalate ((["IFMA", "AVX2", "MULX", "ASM384", "ASM521", "ASM"].zipIdx.filter (s.testBit ·.2)).map ("FASTP_NO_" ++ ·.1))
/-- On x86-64, with the parts left out that the bits of s name: a field is chosen only if it is there.  The bits are IFMA 0, MULX 1, AVX2 5 and NARROW 14. -/
def fieldWithout (s wide : ℕ) (b : ℕ → Bool) : ℕ :=
  let has (i : ℕ) := !s.testBit i && !s.testBit (3 + wide) && !s.testBit 5
  if b 0 && has 0 then wide + (if b 14 then 14 else 4) else wide + if b 1 && b 5 && has 1 then 6 else if b 1 && has 2 then 2 else 0
/-- On AArch64, under a switch.  The bits are A64 2, PAIRS 8 and SVE2 11. -/
def fieldA64 (s : String) (wide : ℕ) (b : ℕ → Bool) : ℕ :=
  wide + if !b 2 || s == "FASTP_NO_ASM" then 0 else if b 11 && s != "FASTP_NO_SVE" then 10 else if b 8 && wide == 0 then 12 else 8
def bitsX86 : List ℕ := [0, 1, 5, 14]
def bitsA64 : List ℕ := [2, 8, 11]

def chosen (l : List ℕ) (want : (ℕ → Bool) → ℕ) (w : Way) : Bool := l.sublists.all fun s =>
  w.π.length ≤ w.outs.length && Sets.ok ⟨l.map fun i => (0, 1, (s.contains i).toNat, i), -1, .ofNat 64 (want s.contains)⟩ w.π { w.fn with outs := w.outs.take w.π.length ++ .c 0 :: w.outs.drop w.π.length }

theorem chooses {P bits l want} (only : ∀ b : ℕ → Bool, want (l.filter b).contains = want b) (c : Walks P rules [] (choice bits) (fans 0 0 (fun _ => true) (chosen l want))) : Chooses P bits want := acts_ways c fun w h x on => by
  have h := List.all_eq_true.1 h _ (List.mem_sublists.2 (List.filter_sublist (p := (x.getD 0 0).toNat.testBit)))
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have e : Fn.eval none' { w.fn with outs := w.outs.take w.π.length ++ .c 0 :: w.outs.drop w.π.length } x = (w.fn.eval none' x).take w.π.length ++ 0 :: (w.fn.eval none' x).drop w.π.length := by
    simp [Fn.eval, Way.fn, Fn.nodes, Atom.eval]
  have l : ((w.fn.eval none' x).take w.π.length).length = w.π.length := by simpa [Fn.eval, Way.fn] using h.1
  have := Sets.sound h.2 (x := x) (fun z m => on z (by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hn
    have lt := (List.getElem?_eq_some_iff.1 q).1
    rw [e, List.getElem?_append_left (lt.trans_eq l.symm), List.getElem?_take_of_lt lt] at p
    exact List.mem_iff_getElem?.2 ⟨n, List.getElem?_zip_eq_some.2 ⟨p, q⟩⟩)) (List.forall_mem_map.2 fun i hi => by simp [hi, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow])
  rw [e, List.drop_left' l, only] at this
  exact (BitVec.and_allOnes ..).symm.trans this

theorem only_x86 (s wide) (b : ℕ → Bool) : fieldWithout s wide (bitsX86.filter b).contains = fieldWithout s wide b := by simp [fieldWithout, bitsX86]
theorem only_a64 (s wide) (b : ℕ → Bool) : fieldA64 s wide (bitsA64.filter b).contains = fieldA64 s wide b := by simp [fieldA64, bitsA64]

end NistP.Small.Text
