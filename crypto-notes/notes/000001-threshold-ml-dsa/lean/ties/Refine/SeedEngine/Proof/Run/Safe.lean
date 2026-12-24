import Refine.SeedEngine.Proof.Run.SafeReach
import Refine.SeedEngine.Proof.Run.Join
import Refine.SeedEngine.Proof.Run.Send
import Refine.SeedEngine.Proof.Run.Gifts
/-! # No reply makes a target read what is not there -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Safe

theorem Safe.word {α : Type} (v : alloc.vec.Vec α) {n : ℕ} (h : n < v.val.length) : ∃ i : Usize, i.val = n :=
  ⟨.ofNatCore n (by have := v.property; scalar_tac), rfl⟩
theorem Safe.vec_of {α : Type} (l : List α) (h : l.length ≤ Usize.max) : ∃ a : alloc.vec.Vec α, a.val = l := ⟨.from l h, by simp⟩
theorem Safe.runs_of {α : Type} {m : Result (α × run.Run)} {p : α → Prop} {x : Party} (h : m ⦃ o r => p o ∧ Runs r x ⦄) : ∃ r, Runs r x :=
  let ⟨a, _, t⟩ := spec_imp_exists h; ⟨a.2, t.2⟩
theorem Safe.runs_of' {m : Result run.Run} {x : Party} (h : m ⦃ r => Runs r x ⦄) : ∃ r, Runs r x :=
  let ⟨a, _, t⟩ := spec_imp_exists h; ⟨a, t⟩

/-- Each state that is reached is the state of some run of the code. -/
theorem reached_runs (T : TakesReplies) (S : SendsMessages) (W : Words64) (X : Ext) {aes} (A : Aes X aes) (L : Aligns X) {x}
    (h : Reached aes x) : ∃ r, Runs r x := by
  induction h with
  | start k s q held P x out f R _ b e =>
    obtain ⟨o, -, t⟩ := spec_imp_exists (joins_holds W k s q held P f R b)
    rw [e] at t
    cases o with
    | Ok a => exact ⟨a.1, t.1⟩
    | Err _ => exact t.elim
  | take x k reply a h f e ih => exact ih.elim fun r R => runs_of (T W X aes A L r x k reply a.1 a.2 (reached_rules W h).1 R f e)
  | send x k a h f e ih => exact ih.elim fun r R => runs_of (S W X aes A L r x k a.1 a.2 (reached_rules W h).1 R f e)
  | settle x h ih => exact ih.elim fun r R => runs_of (finishes_holds W r x (reached_rules W h).1 R).1
  | finish x reply h ih => exact ih.elim fun r R => runs_of ((finishes_holds W r x (reached_rules W h).1 R).2.2 reply)
  | stop x h ih => exact ih.elim fun r R => runs_of' (finishes_holds W r x (reached_rules W h).1 R).2.1
  | gift x y h g ih =>
    obtain ⟨r, R⟩ := ih
    cases g with
    | give w ring c d v m i _ hb =>
      obtain ⟨w, rfl⟩ := word _ m.1.1
      exact runs_of' (Gifts.put_point R.staged w m.1.1 (m.1.2.1 ▸ m.1.2.2 ▸ i) hb)
    | «show» p c d v m i _ =>
      obtain ⟨p, rfl⟩ := word _ m.1.1
      exact runs_of' (Gifts.put_public R.staged p m.1.1 (IsVec.isPublic (m.1.2.1 ▸ m.1.2.2.1 ▸ i) m.1.2.2.2))
    | picks p l m =>
      obtain ⟨p, rfl⟩ := word _ m.1
      obtain ⟨a, rfl⟩ := vec_of l (by rw [← m.2.2.1]; scalar_tac)
      exact runs_of' (Gifts.put_public R.staged p m.1 (isPublic_picks m.2.1 m.2.2.1.symm))
    | enter w ring c d v m i _ =>
      obtain ⟨w, rfl⟩ := word _ m.1.1
      exact runs_of' (Gifts.put_value R.staged w m.1.1 (m.1.2.1 ▸ m.1.2.2 ▸ i))
    | hand p ring c d v m i _ =>
      obtain ⟨p, rfl⟩ := word _ m.1
      exact runs_of' (Gifts.put_handed R.staged p m.1 (m.2.1 ▸ m.2.2.1 ▸ i))
    | factors i l m =>
      obtain ⟨i, rfl⟩ := word _ m.2.2.1
      exact runs_of' (Gifts.give_factors_spec W (reached_rules W h).1 R i l m)

theorem safe_of (T : TakesReplies) (S : SendsMessages) : Safe := fun W X _ A L _ h =>
  ⟨(reached_rules W h).1, reached_runs T S W X A L h, fun _ _ =>
    ⟨(send_fine W (reached_good W h)).1, fun _ => (take_fine W (reached_good W h) _).1⟩⟩

end Refine.SeedEngine.Batch.Proof
