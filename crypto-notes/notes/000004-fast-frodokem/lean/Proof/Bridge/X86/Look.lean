import Isa.X86.Decode
import Proof.Bridge.Rows

/-!
# The decoder of the shared model, in a form that the kernel evaluates quickly

The rows of VEX and EVEX are chosen by their opcode first, and each start of an instruction is
written out as a list, so that the kernel meets the same terms again.
-/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Dec

/-- `f l`, with the cells of `l` evaluated first. -/
def spine {α β : Type} : List α → (List α → β) → β
  | [], f => f []
  | a :: l, f => spine l fun l => f (a :: l)

theorem spine_eq {α β : Type} (l : List α) (f : List α → β) : spine l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih _

def evexBy (n : Nat) : List ERow := evexRows.filter (·.op.toNat == n)

def vexBy (n : Nat) : List VRow := vexRows.filter (·.op.toNat == n)

def quick (bs : Bytes) : Option (Instr × Nat) :=
  match ehd bs, vhd bs with
  | some h, _ => strict h.op.toNat fun n =>
    ((evexBy n).find? (·.is bs h)).map fun r => (r.ins bs h, r.len bs h)
  | _, some h => strict h.op.toNat fun n =>
    ((vexBy n).find? (·.is bs h)).map fun r => (r.ins bs h, r.len bs h)
  | _, _ => if bs.head? ∈ [some 0x62, some 0xc4, some 0xc5] then none else look bs

theorem quick_eq (bs : Bytes) : quick bs = look bs := by
  have pick {α} (l : List α) (p q : α → Bool) (h : ∀ x, q x = true → p x = true) :
      (l.filter p).find? q = l.find? q := by
    rw [List.find?_filter]
    congr 1
    funext x
    cases e : q x <;> simp [h x, e]
  unfold quick look
  split
  next h e =>
    rw [strict_eq, evexBy, pick, e]
    simp +contextual [ERow.is]
  next h e n =>
    rw [strict_eq, vexBy, pick, e]
    · cases e' : ehd bs
      · rfl
      · exact absurd e' (n _)
    · simp +contextual [VRow.is]
  next n1 n2 =>
    split
    next c =>
      obtain _ | ⟨b, t⟩ := bs
      · simp at c
      have e1 : ehd (b :: t) = none := Option.eq_none_iff_forall_ne_some.2 n1
      have e2 : vhd (b :: t) = none := Option.eq_none_iff_forall_ne_some.2 n2
      have e3 : hd (b :: t) = some ⟨false, false, false, false, false, 0#1, 0#1, 0#1, b, 1⟩ := by
        simp only [List.head?_cons, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at c
        rcases c with rfl | rfl | rfl <;> simp [hd, hdRex, plainOp]
      simp only [e1, e2, e3]
      generalize b :: t = bs
      simp only [List.head?_cons, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl <;> rfl
    next => rfl

/-- The bytes `b` are those of the instruction `i`. -/
def reads (b : Bytes) (n : Nat) (i : Instr) : Bool :=
  ((List.range' 1 (n - 1)).all fun k => spine (b.take k) fun c => !(quick c).any (·.2 == k)) &&
    quick b == some (i, n)

theorem decode_of_reads {b : Bytes} {i : Instr} (h : reads b b.length i = true) (h0 : 0 < b.length)
    (h15 : b.length ≤ 15) : Isa.X86.decode b = some (i, b.length) := by
  simp only [reads, spine_eq, quick_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine List.findSome?_eq_some_iff.2
    ⟨List.range' 1 (b.length - 1), b.length, List.range' (b.length + 1) (15 - b.length), ?_, ?_, fun k hk => ?_⟩
  · exact (by decide : ∀ n ≤ 15, 0 < n →
      List.range' 1 15 = List.range' 1 (n - 1) ++ n :: List.range' (n + 1) (15 - n)) _ h15 h0
  · simp [h.2]
  · have := h.1 k hk
    cases e : look (b.take k) <;> simp_all

end FrodoAsm.Bridge.X86
