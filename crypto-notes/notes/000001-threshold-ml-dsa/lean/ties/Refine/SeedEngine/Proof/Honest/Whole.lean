import Refine.SeedEngine.Proof.Honest.WholePrepare
import Refine.SeedEngine.Proof.Honest.WholeTake
import Refine.SeedEngine.Proof.Honest.WholeEnd
import Refine.SeedEngine.Proof.Honest.Verdict
/-! # An honest batch passes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys}

theorem next_eq {z x' m c done r} (h : Framed P) (i : Inv P T z c done) (S : Sending aes P k r c.g z x' m) : r = done + 1 := by
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h.preparers_card)
  rw [← (S.state j (target_of hj)).2.1, (i.state j (target_of hj)).2.2.1]

theorem inv_going (ok : RunOk P) (pl : Placed P) (so : T.Sound P) (me : ∀ j ∈ allTargets P, (k j).me.val = j) {x c}
    (h : Going aes P k T x c) : ∃ done, Inv P T x c done := by
  induction h with
  | join s q held x m y u h _ => exact ⟨0, inv_join h me⟩
  | gift x c j y _ e ih => exact ih.imp fun _ i => inv_gift i e
  | settle x c j _ e ih => exact ih.imp fun _ i => inv_settle i e
  | round x c z x' y m reply c' r _ e S hr ec took ih =>
    obtain ⟨done, i⟩ := ih
    obtain ⟨i', hands⟩ := inv_prepare ok S.plain pl so i e
    obtain rfl := next_eq ok.plain i' S
    exact ⟨_, inv_take ok pl so i' hands (fun j hj => (e j hj).2) S hr ec took⟩

/-- The run ends in Verdict. The last messages may come from other keys that match, on states that differ in print, kept bytes and sum. -/
theorem verdict_after (ok : RunOk P) (hP : OnFields P) (pl : Placed P) (so : T.Sound P) (me : ∀ j ∈ allTargets P, (k j).me.val = j) {x c}
    (h : Going aes P k T x c) {z z' x' : ℕ → Party} {k' m} (e : ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem)
    (hz : ∀ j ∈ allTargets P, ∃ p a b, z' j = { z j with print := p, kept := a, sum := b })
    (cov : ∀ j ∈ allTargets P, T.Covers j ((z' j).withBlinds aes (k' j)).mem ∧
      ∀ y ∈ (z' j).link, ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0)
    (S : Outgoing aes P k' (rounds P + 1) c.g z' x' m) : c.next = some (rounds P + 1) ∧ Silent aes P k' z' := by
  obtain ⟨done, i⟩ := inv_going ok pl so me h
  obtain ⟨i, -⟩ := inv_prepare ok hP pl so i e
  choose! p a b hz using hz
  have i' : Inv P T z' c done := by
    have on (j) (hj : j ∈ members (preparers P)) := hz j (target_of hj)
    refine ⟨fun j hj => hz j hj ▸ i.state j hj, i.next, i.rid.imp fun _ h j hj => hz j hj ▸ h j hj, i.coins.imp fun _ h j hj => on j hj ▸ h j hj,
      i.weights.imp fun _ h j hj => on j hj ▸ h j hj, i.claims.imp (fun h j hj => on j hj ▸ h j hj) fun h => ⟨h.1, ?_⟩⟩
    exact h.2.imp fun _ h => ⟨fun j hj => on j hj ▸ h.1 j hj, h.2⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hP.preparers_card)
  obtain rfl : rounds P = done := by
    have := (S.state j (target_of hj)).2.1
    rw [(i'.state j (target_of hj)).2.2.1] at this
    omega
  exact ⟨i'.next, silent ok pl so i' cov S⟩

theorem _root_.Refine.SeedEngine.Batch.Proof.batchPasses_holds : BatchPasses := by
  intro aes P k T x c z x' m ok hP pl so h e S
  obtain ⟨nx, si⟩ := verdict_after ok hP pl so (fun j hj => (S.outgoing.keys j hj).1) h (fun j hj => ⟨(e j hj).1, (e j hj).2.1⟩)
    (fun _ _ => ⟨_, _, _, rfl⟩) (fun j hj => (e j hj).2.2) S.outgoing
  obtain ⟨reply, e1, e2⟩ := verdictPasses_holds aes P k c.g z x' m c.publics S si
  refine ⟨reply, ?_, fun j hj => (e2 j hj).1⟩
  rw [← nx] at e1
  exact congrArg Prod.fst e1

end Refine.SeedEngine.Batch.Proof.Whole
