import Refine.MoulinMajorityFull.Proof.PointsSpecDivide
import Refine.MoulinMajorityFull.Proof.PointsSpecOpen
import Refine.MoulinMajorityFull.Proof.PointsSpecSymbols
import Rust.MoulinMajorityFull.Funs.Open
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X in
theorem pts_loop_empty {σ β : Type} (body : Turns.Span × σ → Result (ControlFlow (Turns.Span × σ) β)) (post : β → Prop)
    (a b : Usize) (s : σ) (hba : b.val ≤ a.val)
    (hd : ∀ it', nextOf ⟨a, b⟩ = ok (none, it') → body (⟨a, b⟩, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun _ => 0) (fun x => x = (⟨a, b⟩, s)) _ _ _ ?_ rfl
  rintro x rfl
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec (⟨a, b⟩ : Turns.Span))
  split at e1
  · rename_i h; exact absurd h (by dsimp only; omega)
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it' e) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

omit X in
@[step] theorem open_rows_at_spec (L : Laws I m) (landed : link.received.Received) (cr : quorum.Quorum) (i vector : Usize)
    (places : core.ops.range.Range Usize) (R : ℕ → List (ZMod m))
    (hE : ∀ p : Usize, places.start.val ≤ p.val → p.val < places.end.val → ∀ out : alloc.vec.Vec F, Goods L out.val →
      out.val.length + (R (p.val - places.start.val)).length ≤ Usize.max →
      open.append_entry I out landed cr i vector p ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
        l.map L.val = R (p.val - places.start.val) ⦄)
    (hroom : ((List.range (places.end.val - places.start.val)).map fun k => (R k).length).sum ≤ Usize.max) :
    open.rows_at I landed cr i vector places ⦃ r => Goods L r.val ∧
      r.val.map L.val = (List.range (places.end.val - places.start.val)).flatMap R ⦄ := by
  obtain ⟨a, b⟩ := places
  dsimp only at hE hroom ⊢
  unfold open.rows_at open.rows_at_loop
  simp only [secret_new, bind_tc_ok]
  by_cases hab : a.val ≤ b.val
  · refine span_loop _ (fun p (out : alloc.vec.Vec F) => a.val ≤ p ∧ Goods L out.val ∧
      out.val.map L.val = (List.range (p - a.val)).flatMap R) _ a b _ hab
      ⟨le_rfl, by simp [Goods, alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩ ?_ ?_
    · intro j it it' out hj en I0
      simp only [open.rows_at_loop.body, en, bind_tc_ok]
      have e1 : out.val.length = ((List.range (j.val - a.val)).map fun k => (R k).length).sum := by
        rw [← List.length_map (f := L.val), I0.2.2, List.length_flatMap]
      have hsub : ((List.range (j.val - a.val + 1)).map fun k => (R k).length).sum ≤ Usize.max :=
        le_trans (((List.range_sublist.2 (by omega)).map _).sum_le_sum fun _ _ => Nat.zero_le _) hroom
      rw [List.range_succ, List.map_append, List.sum_append] at hsub
      have hlen : out.val.length + (R (j.val - a.val)).length ≤ Usize.max := by
        rw [e1]; simpa using hsub
      step with hE j I0.1 hj out I0.2.1 hlen as ⟨out1, l, el, gl, ml⟩
      refine ⟨_, rfl, by omega, ?_, ?_⟩
      · intro x hx
        rw [el, List.mem_append] at hx
        rcases hx with hx | hx
        · exact I0.2.1 x hx
        · exact gl x hx
      · rw [el, List.map_append, I0.2.2, ml, show j.val + 1 - a.val = (j.val - a.val) + 1 by omega, List.range_succ,
          List.flatMap_append]
        simp
    · intro it it' out en I0
      simp only [open.rows_at_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I0.2.1, I0.2.2⟩
  · refine pts_loop_empty _ _ a b _ (by omega) fun it' en => ?_
    simp only [open.rows_at_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simp [Goods, alloc.vec.Vec.new], ?_⟩
    rw [show b.val - a.val = 0 by omega]
    simp [alloc.vec.Vec.new]

end Refine.MoulinMajorityFull
