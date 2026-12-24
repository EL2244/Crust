import Refine.Aggregate.Proof.Check.Indices
open aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem allM_eq_u64 : ∀ l1 l2 : List U64, l1.length = l2.length →
    List.allM (fun (xy : U64 × U64) => core.cmp.PartialEqU64.eq xy.1 xy.2) (l1.zip l2) ⦃ b => b = true → l1 = l2 ⦄
  | [], [], _ => by simp only [List.zip_nil_left, List.allM]; exact (WP.spec_ok _).2 (by simp)
  | x :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.allM]
    have ih := allM_eq_u64 xs ys (by simpa using h)
    by_cases e : x = y
    · subst e
      simp only [liftFun2, core.cmp.impls.PartialEqU64.eq, decide_true, bind_tc_ok]
      exact WP.spec_mono ih fun r h' hr => by rw [h' hr]
    · simp only [liftFun2, core.cmp.impls.PartialEqU64.eq, e, decide_false, bind_tc_ok]
      exact (WP.spec_ok _).2 (by simp)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem vec_eq_u64 (a b : alloc.vec.Vec U64) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 a b ⦃ r => r = true → a = b ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact WP.spec_mono (allM_eq_u64 a.val b.val ‹_›) fun r h e => (alloc.vec.Vec.eq_iff _ _).2 (h e)
  · simp

@[step] theorem entry_eq_spec (x y : forms.two_layer.Entry) :
    Entry.Insts.CoreCmpPartialEqEntry.eq x y ⦃ r => r = true → entOf x = entOf y ⦄ := by
  unfold Entry.Insts.CoreCmpPartialEqEntry.eq
  split
  · split
    · step with vec_eq_u64 as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok]; intro _
        simp_all [entOf]
      · simp
    · simp
  · simp

@[step] theorem earlier_spec (v : Slice forms.two_layer.Entry) (i : Usize) (hi : i.val < v.length) :
    earlier v i ⦃ r => ∀ j ∈ r, ∃ h : j.val < i.val,
      entOf (v.val[j.val]'(by scalar_tac)) = entOf (v.val[i.val]'(by scalar_tac)) ⦄ := by
  unfold earlier earlier_loop
  refine Messages.range_scan _ _ (fun _ => True) _ ?_ ?_ _ trivial
  · rintro j it it' hj - e
    simp only [earlier_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨q, hq⟩
    split
    · refine (WP.spec_ok _).2 (Or.inr (Exists.intro _ (And.intro rfl ?_)))
      intro k hk
      obtain rfl := Option.some.inj hk
      refine ⟨hj, ?_⟩
      have := hq ‹_›
      have hjv : j.val < v.val.length := by scalar_tac
      have hiv : i.val < v.val.length := by scalar_tac
      subst ha hb
      simpa [Slice.getElem!_Nat_eq, getElem!_pos, hjv, hiv] using this
    · exact (WP.spec_ok _).2 (Or.inl rfl)
  · rintro it it' k - - e
    simp only [earlier_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨none, rfl, ?_⟩
    simp

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem borrow_eq (x : Picked) : Picked.Insts.CoreBorrowBorrowMessageList.borrow x = ok (held x) := by
  cases x <;> simp [Picked.Insts.CoreBorrowBorrowMessageList.borrow, held, pair_list.PairList.messages,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]

theorem u32_ne_spec (x y : U32) : core.cmp.PartialEqU32.ne x y ⦃ b => b ↔ ¬ (x = y) ⦄ := by
  simp [liftFun2]

theorem pairList_get {all : Slice pair_list.PairList} {r : ℕ} (hr : r < all.length) :
    (all.val.map pairsOf).getD r [] = pairsOf (all.val[r]'(by scalar_tac)) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]

end Refine.Aggregate.Check
