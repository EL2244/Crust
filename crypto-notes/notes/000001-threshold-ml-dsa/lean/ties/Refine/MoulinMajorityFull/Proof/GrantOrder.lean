import Mathlib
import Rust.Std.SpecFuns
/-! # The order of digests and of pairs of digests, as keys of a map

Rust orders arrays of bytes as a dictionary does, and pairs by their first parts and then by their second parts. -/
open Rust
namespace Refine.MoulinMajorityFull.Order
open Aeneas Aeneas.Std Result

theorem nats_inj {N : Usize} : Function.Injective fun a : Array U8 N => nats a.val := fun _ _ h =>
  Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h)
/-- The order of a dictionary on arrays of bytes. -/
@[reducible] def bytes (N : Usize) : LinearOrder (Array U8 N) := LinearOrder.lift' (fun a => nats a.val) nats_inj
/-- The first parts decide, and then the second parts. -/
@[reducible] def pairs {α β : Type} (i : LinearOrder α) (j : LinearOrder β) : LinearOrder (α × β) :=
  LinearOrder.lift' (toLex : α × β → α ×ₗ β) toLex.injective

abbrev lex (a b : List ℕ) : Ordering := (inferInstance : LinearOrder (List ℕ)).compare a b
theorem listCmp_eq : ∀ a b : List U8, core.cmp.listCmp (fun x y => do let c ← core.cmp.OrdU8.cmp x y; ok (some c)) a b =
    ok (some (lex (nats a) (nats b)))
  | [], [] => by rw [core.cmp.listCmp, lex, compare_eq_iff_eq.2 rfl]
  | [], _ :: _ => by rw [core.cmp.listCmp, lex, compare_lt_iff_lt.2 (by simp [nats])]
  | _ :: _, [] => by rw [core.cmp.listCmp, lex, compare_gt_iff_gt.2 (by simp [nats])]
  | x :: a, y :: b => by
    have e : core.cmp.OrdU8.cmp x y = ok (compare x.val y.val) := rfl
    rw [core.cmp.listCmp, e, bind_tc_ok, bind_tc_ok, listCmp_eq a b]
    show _ = ok (some (lex (x.val :: nats a) (y.val :: nats b)))
    unfold lex
    rcases lt_trichotomy x.val y.val with c | c | c
    · rw [compare_lt_iff_lt.2 c, if_neg (by simp), compare_lt_iff_lt.2 (List.cons_lt_cons_iff.2 (.inl c))]
    · rw [c, compare_eq_iff_eq.2 rfl, if_pos rfl]
      rcases lt_trichotomy (nats a) (nats b) with d | d | d
      · rw [compare_lt_iff_lt.2 d, compare_lt_iff_lt.2 (List.cons_lt_cons_iff.2 (.inr ⟨rfl, d⟩))]
      · rw [d, compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 rfl]
      · rw [compare_gt_iff_gt.2 d, compare_gt_iff_gt.2 (List.cons_lt_cons_iff.2 (.inr ⟨rfl, d⟩))]
    · rw [compare_gt_iff_gt.2 c, if_neg (by simp), compare_gt_iff_gt.2 (List.cons_lt_cons_iff.2 (.inl c))]
theorem bytes_cmp {N : Usize} (a b : Array U8 N) :
    Array.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b = ok ((bytes N).compare a b) := by
  rw [Array.Insts.CoreCmpOrd.cmp, listCmp_eq, bind_tc_ok]; rfl
theorem pairs_compare {α β : Type} (i : LinearOrder α) (j : LinearOrder β) (x y : α × β) :
    (pairs i j).compare x y = if i.compare x.1 y.1 = .eq then j.compare x.2 y.2 else i.compare x.1 y.1 := by
  show compare (toLex x) (toLex y) = _
  rcases lt_trichotomy x.1 y.1 with c | c | c
  · rw [compare_lt_iff_lt.2 c, if_neg (by simp), compare_lt_iff_lt.2 (Prod.Lex.toLex_lt_toLex.2 (.inl c))]
  · rw [if_pos (compare_eq_iff_eq.2 c)]
    rcases lt_trichotomy x.2 y.2 with d | d | d
    · rw [compare_lt_iff_lt.2 d, compare_lt_iff_lt.2 (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨c, d⟩))]
    · rw [compare_eq_iff_eq.2 d, compare_eq_iff_eq.2 (congrArg toLex (Prod.ext c d))]
    · rw [compare_gt_iff_gt.2 d, compare_gt_iff_gt.2 (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨c.symm, d⟩))]
  · rw [compare_gt_iff_gt.2 c, if_neg (by simp), compare_gt_iff_gt.2 (Prod.Lex.toLex_lt_toLex.2 (.inl c))]
end Refine.MoulinMajorityFull.Order
