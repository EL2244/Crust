import NistP.Small.Cpu.Needed
/-! # Checks over all instructions, in pieces -/
namespace NistP.Small.Cpu
set_option maxRecDepth 100000
open Isa Isa.Core Isa.Sym NistP.Edge NistP.Edge.Isa

/-- f holds of the instructions of piece k. -/
def onPiece (t : Trie Instr) (f : Instr × ℕ → Bool) (k : ℕ) : Bool := (List.range' (12288 * k) 12288).all fun i => (t.get i).all fun x => f (x, i)

theorem of_trie {f t} {l : List Instr} (e : t = Trie.ofList l) (h : ∀ k < 12, onPiece t f k = true) (len : (t.get 147456).isNone = true) : l.zipIdx.all f = true := by
  subst e
  simp only [Trie.get_ofList, Option.isNone_iff_eq_none, List.getElem?_eq_none_iff] at len
  refine List.all_eq_true.2 fun ⟨x, i⟩ hx => ?_
  have e : l[i]? = some x := List.mem_zipIdx_iff_getElem?.1 hx
  have lt : i < l.length := (List.getElem?_eq_some_iff.1 e).1
  have := List.all_eq_true.1 (h (i / 12288) (by omega)) i (List.mem_range'_1.2 ⟨Nat.mul_div_le i 12288, Nat.lt_mul_div_succ i (by decide)⟩)
  rw [Trie.get_ofList, e] at this; exact this
theorem of_pieces {f} : (∀ k < 12, onPiece X86.machine.trie f k = true) → (X86.machine.trie.get 147456).isNone = true → (Core.Program.code X86.machine).zipIdx.all f = true := of_trie X86.machine.trie_eq
theorem short : (X86.machine.trie.get 147456).isNone = true := by kernel_eval
theorem twelve {p : ℕ → Prop} (h : p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11) : ∀ k < 12, p k := fun k hk => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := h; interval_cases k <;> assumption

def needing (l : List Feature) (s : ℕ) (x : Instr × ℕ) : Bool := !s.testBit x.2 || (next x.1 x.2).all s.testBit && (Isa.needs x.1).any (·.all l.contains)
theorem needsBy_of {p : Core.Program} {o : Option ℕ} {l s} (a : o.any (fun e => s.testBit e && s < 2 ^ p.code.length) = true) (h : p.code.zipIdx.all (needing l s) = true) : o.any (needsBy p · l s) = true := by
  cases o with
  | none => exact a
  | some e => exact Bool.and_eq_true_iff.2 ⟨a, h⟩
theorem needed_pieces {f l s} (a : ((Core.Program.labels X86.machine).lookup ("fastprun_" ++ f)).any (fun e => s.testBit e && s < 2 ^ (Core.Program.code X86.machine).length) = true)
    (h : ∀ k < 12, onPiece X86.machine.trie (needing l s) k = true) : Needs f l := 
  have b := of_pieces h short
  needed (s := s) (by exact needsBy_of (p := X86.machine) a b)

end NistP.Small.Cpu
