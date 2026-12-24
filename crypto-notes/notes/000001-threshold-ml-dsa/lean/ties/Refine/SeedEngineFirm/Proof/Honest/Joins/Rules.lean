import Refine.SeedEngineFirm.Statement.HonestJoins
import Refine.SeedEngineFirm.Proof.Audit.Finished
import Refine.SeedEngineFirm.Proof.Safe.Needs
import Refine.SeedEngineFirm.Proof.Sheet.Run.Rowed
/-! # What firm plans give of the rules Once and Rowed -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Joins
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Tallied)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of)
variable {P : Plan} {c : Tallied} {t : Test}

theorem test_places (T : TestIn P c t) : (nats t.levels.val ++ t.lasts.val.map (·.place.val)).Nodup ∧
    ∀ p ∈ nats t.levels.val ++ t.lasts.val.map (·.place.val), (step P p).ring = t.ring := by
  have level {l} (hl : l < (nats t.levels.val).length) := bang hl ▸ T.levels l (by simpa [(Safe.test_facts T).2.1] using hl)
  have kept {p} (hp : p ∈ nats t.levels.val) : (step P p).kind = .Kept ∧ (step P p).ring = t.ring := by
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
    exact ⟨(level hl).1.1.2.1, (level hl).1.1.2.2.1⟩
  have slots : (t.lasts.val.map (·.slot.val)).Pairwise (· < ·) := by rcases T.rules with r | r | r | ⟨-, r⟩ <;> exact r.lasts.1
  refine ⟨List.nodup_append.2 ⟨List.pairwise_iff_getElem.2 fun i j a b lt e => ?_, ?_, fun p hp q hq e => ?_⟩, fun p hp => ?_⟩
  · have := (level a).2
    rw [e, (level b).2] at this
    omega
  · rw [List.Nodup, List.pairwise_map] at *
    refine slots.imp_of_mem fun {a b} ha hb lt e => ?_
    rw [← (T.lasts a ha).1.2.2.2, e, (T.lasts b hb).1.2.2.2] at lt
    exact lt.false
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact nomatch (e ▸ (kept hp).1).symm.trans (T.lasts a ha).1.1.2.1
  · rcases List.mem_append.1 hp with hp | hp
    · exact (kept hp).2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      exact (T.lasts a ha).1.1.2.2.1
theorem check_places (T : TallyOk P c) : (checkPlaces c).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun t ht => (test_places (T.tests t ht)).1, ?_⟩
  exact (List.pairwise_map.1 (T.rings.2.nodup (by simp))).imp_of_mem fun {a b} ha hb ne p pa pb =>
    ne (((test_places (T.tests a ha)).2 p pa).symm.trans ((test_places (T.tests b hb)).2 p pb))
/-- A line modulo 2^n has a slot and a wire of its ring. -/
theorem wide_line (F : FirmOk P) {L} (hL : L ∈ P.lines.val) {n} (e : L.ring = .Z n) :
    (∀ u ∈ L.public, (shown P u.val).ring = .Z n) ∧ ∃ w < P.nodes.val.length, (node P w).ring = .Z n := by
  obtain ⟨⟨-, dot, -, k⟩, -, none, -⟩ := F.lines L hL
  split at k
  swap
  · exact nomatch e.symm.trans (none ‹_›)
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ ((F.formed L hL).1 (Option.eq_none_iff_forall_not_mem.2 fun d hd => by simpa [e] using (dot d hd).1.1))
  exact ⟨fun u hu => (k.2.2.2.2 u hu).2.1.trans e, w, (k.2.1.2.2 w hw).1, (k.2.1.2.2 w hw).2.1.trans e⟩

theorem rules_follow : RulesFollow := by
  refine ⟨fun P F => ⟨?_, fun c hc => check_places (F.tallies.2 c hc), fun one => ?_, fun run => ⟨Sheet.Run.rowed_of F run, ?_⟩⟩, fun d l n h => ?_⟩
  · rw [List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem]
    rintro p q hp hq lt u a _ b rfl
    exact lt.ne' ((F.fresh p hp u (step_eq hp ▸ a)).2 q hq (step_eq hq ▸ b))
  · have len : (tallies P).length ≤ 1 := by
      cases run : P.run
      · obtain ⟨c, e, -⟩ := (batch_of F run).tally
        simp [e]
      · exact (online_of F run).audit (one.resolve_left (by simp [run]))
    have all := fun c hc => check_places (F.tallies.2 c hc)
    generalize tallies P = l at len all
    rcases l with _ | ⟨c, _ | _⟩
    exacts [.nil, by simpa using all, by simp at len]
  · rintro L hL n e ⟨s, hs, q⟩
    obtain ⟨p, hp, rfl⟩ := exists_step hs
    have O := online_of F run
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((O.lines L hL).1.resolve_left (by simp [((F.lines L hL).2.2.2.2 n e).1]))
    exact ((O.places p hp).2 n ((Safe.public_in (F.steps p hp) u (q.trans hu)).1.2.1.symm.trans ((wide_line F hL e).1 u hu))).2.1
  intro c room P hP L hL b e
  have k := (Audit.keeping h).1
  have cost : (Builder.Call.tally 0#usize 0#usize).cost d.program = 2 ^ 19 := by simp [Builder.Call.cost, Builder.Call.adds]
  have F := (Builder.grown_holds.1 c ⟨_, .call (.tally 0#usize 0#usize) k.built trivial (by rw [cost]) (by omega), trivial, room⟩ P hP).1
  obtain ⟨w, hw, q⟩ := (wide_line F hL e).2
  exact (Audit.grown hP (k.next (x := .tally 0#usize 0#usize) ⟨n, k.built, trivial, by omega⟩ nofun).1.2.2.2 F).2 w hw b q

end Refine.SeedEngineFirm.Honest.Joins
