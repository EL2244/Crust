import Isa.LinkHoles
/-! # Whether the holes of an image at a given address are resolved can be computed -/
namespace PQ.Bytes
open Isa Isa.Core Isa.Link

def paged (I : Image) (base : W) (a d : Nat) (t : W) : Bool := match decode true (I.bytes.drop a), decode true (I.bytes.drop (a + 4)) with
  | some ({ ops := [.mem m], .. }, _), some ({ mn := .a (.addsub _ _ _ _ _ (.imm v)), .. }, _) =>
    decode true (I.bytes.drop a) == some (adrp d m.disp, 4) && decode true (I.bytes.drop (a + 4)) == some (addImm d v, 4) &&
      base + t == ((base + BitVec.ofNat 64 (a + 4) + m.disp) &&& ~~~0xfff) + v
  | _, _ => false

def relaxed (I : Image) (base : W) (a d : Nat) (t : W) : Bool := match decode true (I.bytes.drop (a + 4)) with
  | some ({ ops := [.mem m], .. }, _) =>
    decode true (I.bytes.drop a) == some ({ mn := .a .nop }, 4) && calm true (I.bytes.drop a) && decode true (I.bytes.drop (a + 4)) == some (near d m.disp, 4) &&
      base + t == base + BitVec.ofNat 64 (a + 4 + 4) + m.disp
  | _ => false

def holds (I : Image) (base : W) : Owed → Bool
  | .eq x y => x == y
  | .pair a d t => paged I base a d t || relaxed I base a d t

theorem holds_iff {I base z} : holds I base z = true ↔ z.Holds I base := by
  cases z with
  | eq x y => simp [holds, Owed.Holds]
  | pair a d t =>
    rw [holds, Bool.or_eq_true]
    refine or_congr ⟨fun h => ?_, fun ⟨δ, v, a, b, c⟩ => by simp only [paged, a, b, c, adrp, addImm, beq_self_eq_true, Bool.and_self]⟩
      ⟨fun h => ?_, fun ⟨δ, a, q, b, c⟩ => by simp only [relaxed, a, q, b, c, near, beq_self_eq_true, Bool.and_self]⟩
    · simp only [paged] at h
      split at h
      case h_2 => cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, _, h.1.1, h.1.2, h.2⟩
    · simp only [relaxed] at h
      split at h
      case h_2 => cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

def resolved (p : Program) (I : Image) (o : Observer) (base : W) : Bool := p.code.zipIdx.all fun (x, k) =>
  (row I o x (I.labels.getD k 0) (I.labels.getD (k + 1) 0) (I.bytes.drop (I.labels.getD k 0))).all (·.all (holds I base))

theorem resolved_iff {p I o base} : resolved p I o base = true ↔ Resolved p I o base := by
  simp only [resolved, Resolved, List.all_eq_true, Option.all_eq_true, holds_iff, Prod.forall, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun h k x l a => h x k a l, fun h x k a l => h k x l a⟩

end PQ.Bytes
