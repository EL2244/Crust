import Refine.SeedEngine.Proof.OnSlots.Take
import Refine.SeedEngine.Proof.OnSlots.Send
import Refine.SeedEngine.Proof.OnSlots.Good
import Refine.SeedEngine.Proof.Run
import Refine.SeedEngine.Proof.Run.Safe
import Refine.SeedEngine.Proof.Draw.Serves
/-! # The machine on plans with parts and claims by slot -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {r : run.Run} {x : Party} {P : Plan} {f : Folds}
open Refine.SeedEngine.Batch.Proof.Safe (word vec_of runs_of runs_of')

theorem stops_holds : Stops := fun W r x h R => by
  refine ⟨?_, stop_spec R.remains, finish_spec W h.plain R⟩
  unfold run.Run.settle Party.settle
  step with runForm_spec W h.plain R as ⟨o, r1, E⟩
  exact ends_spec E
theorem serves_holds : Serves := fun _ _ _ h R => ⟨gifts_on h.plain R fun _ _ m => by
  obtain ⟨_, hl, -⟩ := m.2.1
  simp [h.batch.2.1] at hl, tells_on h.plain R⟩
theorem widens_holds : Widens := fun P h nl ns => by
  obtain ⟨-, w2, w3, -⟩ := h.plain.whole
  have seen p (hp : p < P.steps.val.length) := h.plain.seen hp
  have lift {R : Type} [CommRing R] {C : Check.Checks R} {f} (c : Check.FoldsOk C P f) : Check.FoldsOn P f C := by
    unfold Check.FoldsOn
    split <;> rename_i b
    · exact c
    have d := c.counts.2
    have one := h.check.1 (by by_contra n; rw [if_neg fun t => n t.1] at d; exact b d)
    have fu := c.further.1
    refine ⟨⟨f.further, c⟩, List.length_eq_zero_iff.1 (by omega), fun i hi => ⟨fun s hs => ?_, fun a ha => ?_⟩⟩
    · have L := (c.lines i hi).2.2
      unfold Check.RowOk at L
      rw [show (line P i).slot = some s from hs] at L
      have := L.1
      omega
    · have := (h.plain.nodes _ ((c.lines i hi).2.1 a ha).2.2.1).2.2.2.1
      omega
  refine ⟨⟨h.plain.toRegular, h.draw, h.readers, ⟨h.batch, nl, by simpa [nl] using h.link⟩,
    ⟨fun p hp d => absurd (seen p hp) d, fun p hp => by rw [seen p hp]; exact Nat.two_pow_pos _⟩, fun f hf => ?_, ns⟩,
    fun F => ⟨F, fun s hs d => absurd (w2 s hs) d, fun f hf c => absurd (w3 f hf).1 c⟩⟩
  rw [if_neg (show ¬ BySlot f from not_not.2 (w3 f hf).1)]
  have c := h.check.2 f (List.mem_append_left _ hf)
  refine ⟨⟨(w3 f hf).1, (w3 f hf).2, ?_⟩, h.blinds f hf, fun n e => ?_⟩
  · split <;> rename_i r <;> simp only [*] at c
    exacts [lift c, ⟨c.ring, c.small.2.1, c.levels, c.last⟩, c, lift c, c, lift c]
  · rw [e] at c
    exact ⟨c.small.2.2.1, .inr c.further⟩
theorem pairs_holds : Pairs := ⟨fun _ h => h, fun F k h c => ⟨keysServe_holds.2 F k h c, h.pairs, by simp [Marked, h.plain]⟩⟩
theorem start_spec (W : Words64) {k s q} (held : Slice U8) (F : Paired k) (h : Runnable P) (hq : q.body.val.length < 2 ^ 32) :
    run.Run.start k s q held P ⦃ o => Matches (fun a b => Runs a.1 b.1 ∧ Same a.2 b.2) o (start k s q (bytes held.val) P) ⦄ := by
  unfold start
  split <;> rename_i c
  · exact joins_of W held F (basic h) (by simp [serves_eq, c.1, c.2, and_comm]) hq
  have no : program.covering.Plan.serves P k = ok false := by
    rw [serves_eq, decide_eq_false fun d => c d.2.2]
  unfold run.Run.start run.Run.begin
  simp only [rule.OWN_SALT]
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  rw [hb, if_neg nofun]
  step with admits_on q k s ⟨F.valid, F.me⟩ as ⟨o, ho⟩
  rw [ho, orOrder]
  split
  · obtain ⟨p, ep, -⟩ := spec_imp_exists (((tags_holds W).1 k).2 s.print)
    by_cases a1 : P.parties.preparers = q.preparers <;> by_cases a2 : P.parties.outsiders = q.outsiders <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, h.batch.1, no, firm.Plan.is_firm, h.plain.kind.1, ep, a1, a2, Matches]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Matches]
theorem steps_of (O : Others) : Steps := fun W _ _ A L _ F => ⟨fun _ _ held _ h b => start_spec W held F h b,
  fun _ _ _ _ h R => ⟨fun reply e => take_spec O W A L reply h R F e, fun _ e => send_spec O W A L h R F e⟩⟩
/-- Each state that is reached is the state of some run of the code. -/
theorem reached_runs (O : Others) (W : Words64) (X : Ext) {aes} (A : Aes X aes) (L : Aligns X) {x}
    (h : Reached aes x) : ∃ r, Runs r x := by
  induction h with
  | start k s q held P x out f R _ b e =>
    obtain ⟨o, -, t⟩ := spec_imp_exists (start_spec W (s := s) held f R b)
    rw [e] at t
    cases o with
    | Ok a => exact ⟨a.1, t.1⟩
    | Err _ => exact t.elim
  | take x k reply a h f e ih => exact ih.elim fun r R => runs_of (take_spec O W A L reply (Stays.reached_good W h).1.1 R f e)
  | send x k a h f e ih => exact ih.elim fun r R => runs_of (send_spec O W A L (Stays.reached_good W h).1.1 R f e)
  | settle x h ih => exact ih.elim fun r R => runs_of (stops_holds W r x (Stays.reached_good W h).1.1 R).1
  | finish x reply h ih => exact ih.elim fun r R => runs_of ((stops_holds W r x (Stays.reached_good W h).1.1 R).2.2 reply)
  | stop x h ih => exact ih.elim fun r R => runs_of' (stops_holds W r x (Stays.reached_good W h).1.1 R).2.1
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
      obtain ⟨_, hl, -⟩ := m.2.1
      simp [(Stays.reached_good W h).1.1.batch.2.1] at hl

theorem safe_of (O : Others) : Safe := fun W X _ A L _ h => ⟨(Stays.reached_good W h).1.1, reached_runs O W X A L h, fun _ _ =>
  ⟨(Stays.send_fine W (Stays.reached_good W h)).1, fun _ => (Stays.take_fine W (Stays.reached_good W h) _).1⟩⟩
theorem steps_holds : Steps := steps_of Batch.Proof.others
theorem safe_holds : Safe := safe_of Batch.Proof.others

end Refine.SeedEngine.Batch.OnSlots.Proof
