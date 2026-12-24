import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyBase
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartySend
open Refine.MoulinMajorityFull.Batch.Party
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem Rounder.keep {H H' : Here G} (h : Audit.Rounder X.toTables H) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party)
    (hr : H'.runs = H.runs) (hse : H'.seeds = H.seeds) (hn : H'.streams = H.streams) (hd : H'.dither = H.dither)
    (hrid : H'.l.sid = H.l.sid) (hnu : H'.l.ditherSalt = H.l.ditherSalt) : Audit.Rounder X.toTables H' := by
  have ho : H'.own.streams = H.own.streams := by simp [Here.own, hn]
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Audit.Seeded at *; rw [hse, ht]; exact a
  · rw [ht, hs, hr]; exact b
  · unfold Audit.padAt Audit.padStream at *; rw [ho, ht, hs, hr]; exact c
  · unfold Audit.padStream at *; rw [ht, hs, hr]; exact d
  · rw [ht, hd, hrid, hnu, hse, hs]; exact e

theorem rounder_send {H H' : Here G} {y : Landing G} (h : Audit.Rounder X.toTables H) (hk : HeadKeeps H H' y)
    (hnu : H'.l.ditherSalt = H.l.ditherSalt) : Audit.Rounder X.toTables (quietState H' y) :=
  Rounder.keep h hk.kept.t hk.kept.party hk.kept.runs hk.kept.seeds hk.named hk.dither hk.kept.sid hnu

theorem party_entriesOf' {H0 : Here G} (cls : params.Params) (hcls : ClassReads cls (G.params H0.l.task.committee)) (hk0 : H0.l.task.slots = 0) :
    ∀ x s drawn sz pts0 c pts, At H0 4 x s →
    Audit.DrawnIs drawn H0.l.task (rOf s).audited (rOf s).rows → SizesIs sz H0.l.task.plan →
    SizesMade sz pts0 c pts → (true = true → Key.DealtAt H0.l.task H0.l.party ((partyRole X.K).own s) pts0) →
    ∃ o2 d7, link.Link.Insts.Moulin_majority_fullBatchPreparing.openOpenerInst.prepRunningInst.link x = ok o2 ∧
      batch.entries_of o2 drawn cls pts = ok d7 ∧ d7.val.length = 2 := by
  rintro x s drawn sz pts0 c pts ⟨⟨⟨hL, -, -, -⟩, -, -, -, hfit, -⟩, hf, hn, -, -, hrd, -⟩ hd - hmade hdt
  obtain ⟨hp0, hq0, -⟩ := hdt rfl
  have hk : pts.kept = pts0.kept ∧ pts.kept_q = pts0.kept_q := by
    by_cases c0 : (pts0.plain : alloc.vec.Vec field.Fp).val = []
    · rw [(hmade.1 c0).2]; exact ⟨rfl, rfl⟩
    · obtain ⟨-, -, -, e1, e2⟩ := hmade.2 c0; exact ⟨e1, e2⟩
  have ht : s.l.task = H0.l.task := hf.t
  have hi : s.l.party = H0.l.party := hf.party
  rw [← ht, ← hi] at hp0 hq0
  rw [← hk.1] at hp0; rw [← hk.2] at hq0
  rw [← ht] at hd hcls hfit hk0
  rw [← Plan.cx_plain hk0] at hp0 hq0
  have e : 2816 * s.l.task.candidates = 5632 * s.l.task.attempts := by rw [cands_two hk0]; ring
  have hkept : 2816 * s.l.task.candidates ≤ (Plan.count s.l.task s.l.task.plan true).1 := by
    rw [e]; cases hts : s.l.task <;> simp [Plan.count, Task.plan, Task.attempts]; omega
  have hkq : 2816 * s.l.task.candidates ≤ (Plan.count s.l.task s.l.task.plan true).2 := by
    rw [e]; cases hts : s.l.task <;> simp [Plan.count, Task.plan, Task.attempts]
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (Audit.entries_meets hL hfit.ok hfit.task (fun hr => (hrd (by omega) hr).seeded)
    hd hcls s.l.task.plan pts hp0 hq0 hkept hkq)
  refine ⟨some x, v, rfl, by simpa [batch.entries_of] using ev, ?_⟩
  have := congrArg List.length hv
  simpa [Rust.owned] using this
end Refine.MoulinMajorityFull.Batch
