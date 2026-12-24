import Refine.SeedEngineFirm.Proof.Safe.Reach
import Refine.SeedEngineFirm.Proof.Safe.Phases
import Refine.SeedEngineFirm.Statement.Opening
import Refine.SeedEngineFirm.Proof.Pour
/-! # No reply makes a party of a firm batch or run read what is not there -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine
open Refine.SeedEngine Refine.SeedEngine.Batch

namespace Safe
theorem some_word {α : Type} (v : alloc.vec.Vec α) {n : ℕ} (h : n < v.val.length) : ∃ i : Usize, i.val = n :=
  ⟨.ofNatCore n (by have := v.property; scalar_tac), rfl⟩
theorem with_store {r x s m} (R : Acts r x) (S : Stands x.plan s m) : Acts { r with store := s } { x with mem := m } :=
  ⟨R.fixed, R.view, S, R.link, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.seals,
    ⟨let ⟨a, e, t⟩ := R.firm.1; ⟨a, e, t.fixed, t.logs, t.tally, t.works⟩, R.firm.2⟩, R.crew, R.logs, R.joining⟩
theorem acts_of {α : Type} {m : Result (α × run.Run)} {p : α → Prop} {x} (h : m ⦃ o r => p o ∧ Acts r x ⦄) : ∃ r, Acts r x :=
  let ⟨a, _, t⟩ := spec_imp_exists h; ⟨a.2, t.2⟩
theorem acts_of' {m : Result run.Run} {x} (h : m ⦃ r => Acts r x ⦄) : ∃ r, Acts r x := let ⟨a, _, t⟩ := spec_imp_exists h; ⟨a, t⟩

/-- Each state that is reached is the state of some run of the code. -/
theorem reached_acts (S : StartsFirm) (G : GrowsFirm) (T : TakesFirm) (D : SendsFirm) (E : EndsFirm) (O : Opening) (W : Words64)
    (X : Ext) {aes} (A : Aes X aes) (L : Aligns X) {x} (h : Member.Reached aes x) : ∃ r, Acts r x := by
  have ok {x} (h : Member.Reached aes x) : FirmOk x.plan := (reached_good h).1.1
  induction h with
  | start k c s q held P coins x out f F m b e =>
    obtain ⟨o, -, t⟩ := spec_imp_exists ((S W X aes A L k P coins f F).1 c s q held m b)
    rw [e] at t
    cases o with
    | Ok a => exact ⟨a.1, t.1⟩
    | Err _ => exact t.elim
  | «open» k id coins names P x f F e =>
    obtain ⟨o, -, t⟩ := spec_imp_exists ((S W X aes A L k P coins f F).2 id names)
    rw [e] at t
    cases o with
    | Ok a => exact ⟨a, t⟩
    | Err _ => exact t.elim
  | grow x k P h f F ih => exact ih.elim fun r R => acts_of (G W X aes A L k P r x f F (ok h) R)
  | take x k reply a h f e ih => exact ih.elim fun r R => acts_of (T W X aes A L k r x reply a f (ok h) R e)
  | send x k a h f e ih => exact ih.elim fun r R => acts_of (D W X aes A L k r x a f (ok h) R e)
  | finish x reply a h e ih => exact ih.elim fun r R => acts_of ((E W r x (ok h) R).2.2.2 reply a e)
  | settle x h ih => exact ih.elim fun r R => acts_of (E W r x (ok h) R).1
  | stop x h ih => exact ih.elim fun r R => acts_of' (E W r x (ok h) R).2.1
  | close x h ih => exact ih.elim fun r R => acts_of' (E W r x (ok h) R).2.2.1
  | openBatch x h ih => exact ih.elim fun r R => let ⟨a, _, t⟩ := spec_imp_exists (O W r x (ok h) R); ⟨a.2, t.2.1⟩
  | gift x y h g ih =>
    obtain ⟨r, R⟩ := ih
    cases g with
    | give w ring c d v m i _ hh =>
      obtain ⟨w, rfl⟩ := some_word _ m.1.1
      exact ⟨_, with_store R (R.store.set_point (m.1.2.1 ▸ m.1.2.2 ▸ i) (alloc.vec.Vec.set_val_eq _ w d) hh)⟩
    | «show» p c d v m i _ =>
      obtain ⟨p, rfl⟩ := some_word _ m.1.1
      exact ⟨_, with_store R (R.store.set_public (IsVec.isPublic (m.1.2.1 ▸ m.1.2.2.1 ▸ i) m.1.2.2.2) (alloc.vec.Vec.set_val_eq _ p d))⟩
    | picks p l m =>
      obtain ⟨p, rfl⟩ := some_word _ m.1
      obtain ⟨a, rfl⟩ : ∃ a : alloc.vec.Vec U32, a.val = l := ⟨.from l (by rw [← m.2.2.1]; scalar_tac), by simp⟩
      exact ⟨_, with_store R (R.store.set_public (isPublic_picks m.2.1 m.2.2.1.symm) (alloc.vec.Vec.set_val_eq _ p _))⟩
    | enter w ring c d v m i _ =>
      obtain ⟨w, rfl⟩ := some_word _ m.1.1
      exact ⟨_, with_store R (R.store.set_value (m.1.2.1 ▸ m.1.2.2 ▸ i) (alloc.vec.Vec.set_val_eq _ w d))⟩
    | hand p ring c d v m i _ =>
      obtain ⟨p, rfl⟩ := some_word _ m.1
      exact ⟨_, with_store R (R.store.set_handed (m.2.1 ▸ m.2.2.1 ▸ i) (alloc.vec.Vec.set_val_eq _ p d))⟩
    | factors i l m => exact (no_factors (ok h) m).elim
  | pour x t j Q s u h S K ih =>
    obtain ⟨r, R⟩ := ih
    have R' := with_store R (pour_stands R.store S K).2
    unfold Member.pour
    split
    swap
    · exact acts_of' (E W r x (ok h) R).2.1
    split
    exacts [⟨_, R'⟩, acts_of' (E W _ { x with mem := pourInto t u x.mem } (ok (x := x) h) R').2.1]
theorem line_public {P : program.Plan} (h : FirmOk P) {L : program.Line} (hL : L ∈ P.lines.val) {u} (hu : u ∈ L.public) : u.val < P.publics.val.length := by
  have l := (h.lines L hL).1.2.2.2
  split at l
  · exact (l.2.2.2.2 u hu).1
  · simp [l.2.2.2.2.1] at hu
end Safe

theorem phases : Phases := Safe.phases

theorem safeFirm (S : StartsFirm) (G : GrowsFirm) (T : TakesFirm) (D : SendsFirm) (E : EndsFirm) (O : Opening) : SafeFirm := by
  intro W X _ A L x h
  have g := Safe.reached_good h
  obtain ⟨r, R⟩ := Safe.reached_acts S G T D E O W X A L h
  refine ⟨g.1.1, ⟨r, R⟩, fun _ => (Safe.finish_fine g _).imp fun _ t => t.1,
    fun _ _ => ⟨fun s => (Safe.send_fine g).1 fun l hl u hu ro => ?_, fun _ => (Safe.take_fine g _).1⟩⟩
  by_cases c : (shown x.plan u.val).given
  · exact ⟨fun _ => (s l hl u hu c ro).1, (s l hl u hu c ro).2⟩
  refine ⟨fun t => absurd t c, fun v e => ?_⟩
  have lt := Safe.line_public g.1.1 hl hu
  have := R.store.publics.2 u.val (R.store.publics.1 ▸ lt)
  rw [e] at this
  rcases this with q | q
  · generalize r.store.publics.val[u.val]'_ = d at q
    cases d <;> simp [IsVec] at q
  · exact c q.1.1

end Refine.SeedEngineFirm.Proof
