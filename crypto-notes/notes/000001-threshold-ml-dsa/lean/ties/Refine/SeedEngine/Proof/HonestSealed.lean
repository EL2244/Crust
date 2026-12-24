import Refine.SeedEngine.Proof.Honest.SealedKeys
import Refine.SeedEngine.Proof.Honest.SealedRuns
import Refine.SeedEngine.Proof.Later.Verdict
import Refine.SeedEngine.Proof.Reaches
/-! # The claims on honest batches under seals -/
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine

theorem sealedCode_holds : SealedCode := fun W X aes ha hl P k T c x z x' m ok E => by
  obtain ⟨reply, h1, h2⟩ := Twins.sealedBatch_holds aes P k T c x z x' m E
  have S := E.sending
  obtain ⟨_, _, A⟩ := S.keys
  refine ⟨reply, fun d hd M hM => ?_, fun j hj s hs => ?_⟩
  · refine spec_mono (((relays_holds W P ok.plain).2 d c hd).1 M) fun r h => ?_
    have := h.1
    rwa [hM, h1] at this
  · have e := (E.prepared j hj).1
    have p : (x j).plan = P := by rw [← (prepare_keeps e).1, (S.state j hj).1]
    refine spec_mono (sendsMessages_holds W X aes ha hl s (x j) (k j) _ _ (p ▸ ok) hs (A.sealed j (ok.plain.target_lt hj)).1 (by
      rw [sendPrepared_holds aes _ _ _ ((on_prepared e).2 (S.on hj).1) e, S.sent j hj])) fun r h => ⟨h.1, fun b hb => ?_⟩
    have p' : (x' j).plan = P := by
      obtain ⟨s0, s1, -, s3, -⟩ := S.state j hj
      obtain ⟨-, y, a, b⟩ := Party.sent s3 (S.sent j hj)
      rw [if_pos (by rw [s0]; omega)] at a
      obtain ⟨-, _, _, -, -, -, -, q, -⟩ := Verdict.verdict_ok a
      rw [b, ← s0, ← q]
    refine spec_mono ((finishes_holds W r.2 (x' j) (p' ▸ ok) h.2).2.2 b) fun r h' => ?_
    have := h'.1
    rwa [hb, h2 j hj] at this

theorem readsBare_holds : ReadsBare := fun _ => ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem sealedRunVerdict_holds : SealedRunVerdict := fun _ _ _ _ _ _ _ _ ⟨p, ⟨_, _, A⟩, j, z⟩ =>
  Later.run_verdict ⟨⟨p.1, p.2.1, p.2.2.1⟩, A.matched p.1, j, z⟩

theorem honestSealed_holds : HonestSealed := ⟨agreesSealed_holds, sealedJoin_holds, sealedRound_holds, sealedVerdict_holds,
  readsBare_holds, sealedRunVerdict_holds, Twins.sealedRuns_holds, Twins.sealedBatch_holds, sealedCode_holds⟩

end Refine.SeedEngine.Batch.Proof
