import Refine.MoulinMajorityFull.Proof.QuorumParties
import Rust.MoulinMajorityFull.Funs.PackedDeal
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def pairOf (a : Array Usize 2#usize) : ℕ × ℕ := ((a.val.getD 0 0#usize).val, (a.val.getD 1 0#usize).val)
def pairsN (a e me : ℕ) (from_me : Bool) : List (ℕ × ℕ) :=
  ((List.range' a (e - a)).filter (· ≠ me)).map fun j => if from_me then (me, j) else (j, me)

omit X in
theorem pairs_loop_spec (me : Usize) (from_me : Bool) (a e : Usize) (hae : a.val ≤ e.val)
    (out : alloc.vec.Vec (Array Usize 2#usize)) (h0 : out.val = [])
    (hroom : e.val - a.val ≤ Usize.max) :
    packed.deal.pairs_loop ⟨a, e⟩ me from_me out ⦃ r => r.val.map pairOf = pairsN a.val e.val me.val from_me ⦄ := by
  unfold packed.deal.pairs_loop
  refine loop.spec_decr_nat (fun x => e.val - x.1.start.val)
    (fun x => a.val ≤ x.1.start.val ∧ x.1.start.val ≤ e.val ∧ x.1.end = e ∧ x.2.1 = from_me ∧
      x.2.2.val.map pairOf = pairsN a.val x.1.start.val me.val from_me) _ _ _ ?_ ⟨le_refl _, hae, rfl, rfl, by simp [h0, pairsN]⟩
  rintro ⟨it', fm, o⟩ ⟨a1, a2, a3, a4, a5⟩
  unfold packed.deal.pairs_loop.body
  dsimp only at *
  subst a4
  have hlen : o.val.length ≤ it'.start.val - a.val := by
    have := congrArg List.length a5; simp only [List.length_map, pairsN] at this; rw [this]
    exact (List.length_filter_le _ _).trans (by simp)
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨x, it'', hx, hs, he⟩
    subst hx
    simp only []
    have hr : List.range' a.val (it'.start.val + 1 - a.val) = List.range' a.val (it'.start.val - a.val) ++ [it'.start.val] := by
      rw [show it'.start.val + 1 - a.val = it'.start.val - a.val + 1 by omega, List.range'_concat]; congr 2; omega
    by_cases hjm : it'.start = me
    · have hb : (it'.start != me) = false := by simp [hjm]
      simp only [hb, Bool.false_eq_true, if_false, spec_ok]
      and_intros <;> try (first | trivial | (rw [hs]; omega) | (rw [hs]; rw [a3] at hlt; omega) | (rw [he, a3]))
      rw [hs, a5, pairsN, pairsN, hr, List.filter_append, List.map_append]
      simp [hjm]
    · have hne' : it'.start.val ≠ me.val := fun e => hjm (UScalar.eq_of_val_eq e)
      have hb : (it'.start != me) = true := by simpa using hjm
      simp only [hb, if_true]
      cases fm
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨o', ho'⟩
        and_intros <;> try (first | trivial | (rw [hs]; omega) | (rw [hs]; rw [a3] at hlt; omega) | (rw [he, a3]))
        rw [hs, ho', List.map_append, a5, pairsN, pairsN, hr, List.filter_append, List.map_append]
        simp [pairOf, hne', Array.make]
      · simp only [if_true]
        step as ⟨o', ho'⟩
        and_intros <;> try (first | trivial | (rw [hs]; omega) | (rw [hs]; rw [a3] at hlt; omega) | (rw [he, a3]))
        rw [hs, ho', List.map_append, a5, pairsN, pairsN, hr, List.filter_append, List.map_append]
        simp [pairOf, hne', Array.make]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨x, it'', hx, hr'⟩
    subst hx
    simp only [spec_ok]
    rw [a5, show it'.start.val = e.val by rw [a3] at hlt; omega]

omit X in
theorem pk_pairs_spec {c : Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) (hs : Small t) (side : Side) (me : Usize)
    (from_me : Bool) :
    packed.deal.pairs c side me from_me ⦃ r =>
      r.val.map pairOf = pairsN (placesOf t side).1 (placesOf t side).2 me.val from_me ⦄ := by
  unfold packed.deal.pairs
  step with quorum_places_spec h hs side as ⟨pl, hp1, hp2⟩
  have hle := placesOf_le t side
  have hle2 := placesOf_le_length t side
  step as ⟨i, hi⟩
  have ew : (alloc.vec.Vec.with_capacity (Array Usize 2#usize) i).val = [] := by simp [alloc.vec.Vec.with_capacity]
  refine spec_mono (pairs_loop_spec me from_me pl.start pl.end (by rw [hp1, hp2]; exact hle) _ ew (by scalar_tac)) ?_
  intro r hr; rw [hr, hp1, hp2]
end Refine.MoulinMajorityFull.Packed
