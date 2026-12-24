import Refine.Yedoma.Proof.Party.Starts
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

omit X in
theorem follows (B : Further) : PartyFollows := fun _ _ => by
  refine ⟨new_spec B.toBelow, fun c h H F => ⟨fun x o h' run => ?_, waits_tells B H, ?_, ?_, ?_, held_bytes_spec B.toBelow H F⟩⟩
  · have F' : h'.Fixed := move_fixed F run
    suffices x.call c ⦃ a s => Matches (bytes ·.val = ·) a o ∧ IsHolder s h' ⦄ from
      spec_mono this fun _ e => ⟨e.1, e.2, F'⟩
    cases x with
    | salt fresh dropped =>
      have e : h.draw fresh (bytes dropped.val) = (o, h') := Option.some.inj run
      have := draw_spec B.toBelow H fresh dropped
      rwa [e] at this
    | join b => exact join_follows B H F b o h' run
    | step b => exact step_follows B H b o h' run
    | verdict b => exact verdict_follows B H b o h' run
    | sign a m => exact sign_follows B H F a m o h' run
    | abandon =>
      cases run
      unfold Ask.call
      step with abandon_spec B.toBelow H as ⟨z, Hz⟩
      exact ⟨rfl, Hz⟩
    | withdraw =>
      cases run
      unfold Ask.call
      step with withdraw_spec B.toBelow H as ⟨z, Hz⟩
      exact ⟨rfl, Hz⟩
    | discard =>
      cases run
      unfold Ask.call
      step with discard_spec B.toBelow H as ⟨z, Hz⟩
      exact ⟨rfl, Hz⟩
    | admits l =>
      cases run
      simp only [Ask.call, party.Party.admit_guards, bind_assoc]
      step with alloc.slice.Slice.to_vec_spec core.clone.CloneU32 l (fun _ _ => rfl) as ⟨v, hv⟩
      exact ⟨rfl, ⟨H.fixed.1, H.fixed.2.1, H.fixed.2.2.1, H.fixed.2.2.2.1, hv ▸ rfl⟩, H.batch, H.run⟩
  · simpa [party.Party.group] using H.group
  · simp [party.Party.held, ← H.run.1, Pool.of, nats]
  · simpa [party.Party.impl.joined] using H.batch.2.2

omit X in
theorem follows_of (B : Words64 → Further) : PartyFollows := fun w => follows (B w) w

omit X in
theorem returns (S : Safe) : PartyReturns := fun E W => by
  refine ⟨fun s k f fit h hh => ?_, fun h G => ⟨waits_some S W G, fun x fair => ?_⟩⟩
  · unfold Holder.new at hh
    split at hh
    · cases hh
      exact ⟨⟨f, fit, ‹_›⟩, ⟨(S.keeps _).1, rfl, by simp [Pool.empty, Pool.size]⟩, by simp, nofun, fun _ e => nomatch e⟩
    · cases hh
  · cases x with
    | salt fresh dropped => exact ⟨_, rfl, draw_good S G _ _⟩
    | join b => exact join_good S W G _ fair
    | step b => exact step_good S W G b
    | verdict b => exact verdict_good S W G b
    | sign a m => exact sign_good S W G _ m
    | abandon => exact ⟨_, rfl, abandon_good S G⟩
    | withdraw => exact ⟨_, rfl, withdraw_good S (loose G)⟩
    | discard => exact ⟨_, rfl, discard_good S G⟩
    | admits l => exact ⟨_, rfl, G.fixed, G.pool, G.joined, G.work, fun f hf => have g := G.flight f hf; ⟨g.run, g.script, g.sets, g.items⟩⟩

omit X in
theorem runs (A : PartyFollows) (R : PartyReturns) : PartyRuns := fun w _ E W c h reached => by
  have both : IsHolder c h ∧ h.Good E := by
    induction reached with
    | new hx fit e e' =>
      have := (A w).1 _ _ _ hx fit
      rw [e, e'] at this
      exact ⟨by simpa [Matches] using this, (R E W).1 _ _ hx.2.2 fit _ (by rw [e']; rfl)⟩
    | call _ fair e e' ih =>
      have := ((A w).2 _ _ ih.1 ih.2.fixed).1 _ _ _ e'
      rw [e] at this
      obtain ⟨a, ha, G⟩ := ((R E W).2 _ ih.2).2 _ fair
      cases (Option.mem_def.1 ha).symm.trans e'
      exact ⟨((spec_ok _).1 this).2.1, G⟩
  obtain ⟨H, G⟩ := both
  obtain ⟨calls, waits, -, -, -, size⟩ := (A w).2 c h H G.fixed
  refine ⟨H, fun x fair => ?_, ?_, size G.pool.1 (by have := G.pool.2.2; have := G.joined.1; omega)⟩
  · obtain ⟨a, ha, -⟩ := ((R E W).2 h G).2 x fair
    exact ⟨a, ha, spec_mono (calls x a.1 a.2 ha) fun _ e => ⟨e.1, e.2.1⟩⟩
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ((R E W).2 h G).1
    exact ⟨b, hb, waits b hb⟩

end Refine.Yedoma.PartyProof
