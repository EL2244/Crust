import Refine.SeedEngine.Proof.After.SafeGrow
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # No reply makes a party in a run read what is not there -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine

theorem word {α : Type} (v : alloc.vec.Vec α) {n : ℕ} (h : n < v.val.length) : ∃ i : Usize, i.val = n :=
  ⟨.ofNatCore n (by have := v.property; scalar_tac), rfl⟩
theorem with_store {r x s m} (R : Drives r x) (S : Stands x.plan s m) : Drives { r with store := s } { x with mem := m } :=
  ⟨R.fixed, R.view, S, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.pending, R.seals⟩
theorem some_key {aes x} (h : Online.Reached aes x) : ∃ k, Either k := by
  induction h with
  | start k _ _ _ _ f => exact ⟨k, f⟩
  | grow | take | send | settle | stop | gift => assumption
theorem reached_settled (Y : StaysSettled) (T : RunsRounds) (S : StartsRuns) (W : Words64) (X : Ext) {aes} (A : Aes X aes) (L : Aligns X) {x}
    (h : Online.Reached aes x) : Settled x ∧ ∃ r, Drives r x := by
  induction h with
  | start k id names P x f R _ e =>
    obtain ⟨o, -, t⟩ := spec_imp_exists ((S W X aes A L k P f R).1 id names)
    rw [e] at t
    refine ⟨(Y aes k P).1 _ _ _ e, ?_⟩
    cases o with
    | Ok a => exact ⟨a, t⟩
    | Err _ => exact t.elim
  | grow x k P h f R _ ih =>
    obtain ⟨U, r, D⟩ := ih
    obtain ⟨a, -, t⟩ := spec_imp_exists ((S W X aes A L k P f R).2 r x (reached_good h).1.1 D)
    exact ⟨(Y aes k P).2 x U, a.2, t.2⟩
  | take x k reply a h f e ih =>
    obtain ⟨U, r, D⟩ := ih
    obtain ⟨b, -, t⟩ := spec_imp_exists ((T W X aes A L k r x f (reached_good h).1.1 D U).1 reply a e)
    exact ⟨t.2.2, b.2, t.2.1⟩
  | send x k a h f e ih =>
    obtain ⟨U, r, D⟩ := ih
    obtain ⟨b, -, t⟩ := spec_imp_exists ((T W X aes A L k r x f (reached_good h).1.1 D U).2.1 a e)
    exact ⟨t.2.2, b.2, t.2.1⟩
  | settle x h ih =>
    obtain ⟨k, f⟩ := some_key h
    obtain ⟨U, r, D⟩ := ih
    obtain ⟨b, -, t⟩ := spec_imp_exists (T W X aes A L k r x f (reached_good h).1.1 D U).2.2.1
    exact ⟨t.2.2, b.2, t.2.1⟩
  | stop x h ih =>
    obtain ⟨k, f⟩ := some_key h
    obtain ⟨U, r, D⟩ := ih
    obtain ⟨b, -, t⟩ := spec_imp_exists (T W X aes A L k r x f (reached_good h).1.1 D U).2.2.2.1
    exact ⟨t.2, b, t.1⟩
  | gift x y h g ih =>
    obtain ⟨U, r, D⟩ := ih
    cases g with
    | give w ring c d v m i _ hh =>
      obtain ⟨w, rfl⟩ := word _ m.1.1
      exact ⟨U, _, with_store D (D.store.set_point (m.1.2.1 ▸ m.1.2.2 ▸ i) (alloc.vec.Vec.set_val_eq _ w d) hh)⟩
    | «show» p c d v m i _ =>
      obtain ⟨p, rfl⟩ := word _ m.1.1
      exact ⟨U, _, with_store D (D.store.set_public (IsVec.isPublic (m.1.2.1 ▸ m.1.2.2.1 ▸ i) m.1.2.2.2) (alloc.vec.Vec.set_val_eq _ p d))⟩
    | picks p l m =>
      obtain ⟨p, rfl⟩ := word _ m.1
      exact ⟨U, _, with_store D (D.store.set_public (isPublic_picks m.2.1 m.2.2.1.symm) (alloc.vec.Vec.set_val_eq _ p _))⟩

theorem safeRuns_of (Y : StaysSettled) (T : RunsRounds) (S : StartsRuns) : SafeRuns := fun W X _ A L _ h =>
  let a := reached_settled Y T S W X A L h
  ⟨(reached_good h).1.1, a.1, a.2, fun _ _ => ⟨(send_fine (reached_good h)).1, fun _ => (take_fine (reached_good h) _).1⟩⟩

end Refine.SeedEngine.Batch.Proof.SafeRun
