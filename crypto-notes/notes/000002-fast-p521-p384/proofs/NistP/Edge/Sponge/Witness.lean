import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Edge.Spec.Shake
import NistP.Edge.Text.Shake
/-! # The premises of the statements on shake256.h can be met; runs on strings; other switches give the same program -/
namespace NistP.Edge.Shake
open NistP.Hash Text

/-- The constant data, then these blocks. -/
def memory (P : Program) (l : List (List Cell)) : Mem :=
  (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray ++
    (l.map fun c => (⟨c.toArray, true, 8, none⟩ : Block)).toArray

theorem memory_loaded (P : Program) (l : List (List Cell)) : P.Loaded (memory P l) := fun g d h => by
  have : g < P.data.length := (List.getElem?_eq_some_iff.1 h).1
  rw [memory, Array.getElem?_append_left (by simpa using this)]
  simp [h]

def text (j n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (7 * i + j)

/-- A state without values, a message and room for the output. -/
def single : Mem := memory shake [.replicate 384 .unset, (text 3 300).map .byte, .replicate 200 .unset]

theorem single_met : shake.Loaded single ∧ single.room ⟨3, 0, 384, 0⟩ 384 8 = true ∧ single.Holds ⟨4, 0, 300, 0⟩ (text 3 300) ∧
    single.room ⟨5, 0, 200, 0⟩ 200 1 = true := ⟨memory_loaded _ _, by kernel_decide, by unfold Mem.Holds; kernel_decide, by kernel_decide⟩

def calls (P : Program) (m : Mem) : List (String × List Val) → Option Mem
  | [] => some m
  | c :: r => (run P (fun _ _ _ => none) 1000 c.1 c.2 ⟨#[], m, []⟩).bind fun x => calls P x.2.mem r

#guard [shake, shakeSlow].all fun P =>
  let s := Val.ptr ⟨3, 0, 384, 0⟩
  (calls P single [("shake256_init", [s]), ("shake256_absorb", [s, .ptr ⟨4, 0, 300, 0⟩, .int 131]), ("shake256_absorb", [s, .int 0, .int 0]),
    ("shake256_absorb", [s, .ptr ⟨4, 0, 300, 131⟩, .int 169]), ("shake256_finish", [s]), ("shake256_squeeze", [s, .ptr ⟨5, 0, 200, 0⟩, .int 3]),
    ("shake256_squeeze", [s, .ptr ⟨5, 0, 200, 3⟩, .int 197])]).map (·.read ⟨5, 0, 200, 0⟩ 200) == some ((shake256 (text 3 300) 200).map .byte)

def ins (j : Nat) : Ptr := ⟨5, 400 * j, 400 * j + 272, 400 * j⟩
def outs (j : Nat) : Ptr := ⟨5, 400 * j + 272, 400 * j + 400, 400 * j + 272⟩
def points (N : Nat) (p : Nat → Ptr) : List Cell := (List.range N).flatMap fun j => (List.range 8).map (.part (.ptr (p j)))
/-- The pointers lie in the first two blocks after the data; the third has strings of 140 bytes with room behind them. -/
def several (P : Program) (N : Nat) : Mem :=
  memory P [points N ins, points N outs, (List.range N).flatMap fun j => (text j 140).map .byte ++ .replicate 260 .unset]

def Met (P : Program) (N : Nat) : Prop :=
  let (m, pin, pout) := (several P N, Ptr.mk 3 0 (8 * N) 0, Ptr.mk 4 0 (8 * N) 0)
  m.Points pin N ins ∧ m.Points pout N outs ∧
  (∀ j, j < N → m.Holds (ins j) (text j 140) ∧ (text j 140).length = 140 ∧ m.room (ins j) 272 1 = true ∧ m.room (outs j) 98 1 = true ∧
    pin.apart (8 * N) (ins j) 272 = true ∧ pout.apart (8 * N) (ins j) 272 = true ∧ pout.apart (8 * N) (outs j) 98 = true) ∧
  ∀ i, i < N → ∀ j, j < N → i ≠ j → (ins i).apart 272 (ins j) 272 = true

theorem several_met : (shake4.Loaded (several shake4 4) ∧ Met shake4 4) ∧ shake8.Loaded (several shake8 8) ∧ Met shake8 8 :=
  ⟨⟨memory_loaded _ _, by unfold Met Mem.Points Mem.Holds; kernel_decide⟩, memory_loaded _ _, by unfold Met Mem.Points Mem.Holds; kernel_decide⟩

#guard [(shake4, 4), (shake8, 8), (shake4Slow, 4), (shake8Slow, 8)].all fun (P, N) =>
  (calls P (several P N) [("shake256_many", [.ptr ⟨4, 0, 8 * N, 0⟩, .int 98, .ptr ⟨3, 0, 8 * N, 0⟩, .int 140])]).map
    (fun m => (List.range N).map fun j => m.read (outs j) 98) == some ((List.range N).map fun j => (shake256 (text j 140) 98).map .byte)

#guard ["gcc13", "gcc14", "clang"].all fun c => [("optimised", shake, shake4, shake8), ("unoptimised", shakeSlow, shake4Slow, shake8Slow)].all fun o =>
  let read (s : String) := cProgram s!"{c} {o.1} {s}" shakeText
  ["x86", "x86Avx512", "aarch64"].all (read · == o.2.1) && ["avx2", "avx512vl"].all fun t =>
    read s!"x86 SHAKE256_TARGET=\"{t}\"" == o.2.2.1 && read s!"x86 SHAKE256_TARGET=\"{t}\" SHAKE256_LANES=8" == o.2.2.2

end NistP.Edge.Shake
