import Proof.Bridge.Walk
import Proof.Bridge.X86.Look
import Proof.Bridge.X86.Tr
import Proof.X86.DecodeAppend

/-! # The check of an x86-64 code: both decoders read the same instructions -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core FrodoAsm.X86

/-- The instruction that both decoders read from all of the `n` bytes `b`. -/
def both (b : List Byte) (n : Nat) : Option (Nat × Instr) :=
  (decode b).bind fun x => (tr x.1).bind fun i =>
    if x.2 = [] ∧ 0 < n ∧ reads b n i then some (n, i) else none

def read (l : List Byte) : Option (Nat × Instr) :=
  (decode (l.take 15)).bind fun x => strict ((l.take 15).length - x.2.length) fun n =>
    spine (l.take n) fun b => both b n

def arch : Arch where
  c := convention
  ret := [0xc3]
  own l := l < Loc.mxcsr || Loc.v 0 0 ≤ l && l < Loc.count
  read := read

def fits (mc : List Byte) : Prop := ∃ k, passes arch mc k = true

theorem read_sound {l : List Byte} {n : Nat} {i : Instr} (h : read l = some (n, i)) :
    (l.take n).length = n ∧ n ≤ 15 ∧ Isa.X86.decode (l.take n) = some (i, n) ∧
      ∃ j, decodes_to (l.take n) j ∧ tr j = some i := by
  simp only [read, both, strict_eq, spine_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨x, -, ⟨j, _⟩, h1, _, ht, ⟨rfl, h0, h2⟩, e, rfl⟩ := h
  rw [e] at h0 h1 h2
  simp only [List.length_take] at e
  have len : (l.take n).length = n := by rw [List.length_take]; omega
  have := decode_of_reads (b := l.take n) (by rwa [len]) (by omega) (by omega)
  exact ⟨len, by omega, by rwa [len] at this, _, decodes_to_of_decode h1, ht⟩

theorem fetches : Fetches arch where
  dvd := Nat.one_dvd _
  sym _ := rfl
  code {l n i m a} h hm _ := by
    obtain ⟨h1, h2, h3, -⟩ := read_sound h
    have e : m.bytes a 15 = l.take n ++ (m.bytes a 15).drop n := by
      rw [← bytes_take hm n, h1]
      conv => lhs; rw [← List.take_append_drop n (m.bytes a 15)]
      simp only [Mem.bytes, ← List.map_take, List.take_range, Nat.min_eq_left h2]
    show (Isa.X86.decode (m.bytes a 15)).map _ = _
    rw [e, Isa.X86.decode_append (i := i) (by rw [h1]; exact h3), h1]
    rfl

end FrodoAsm.Bridge.X86
