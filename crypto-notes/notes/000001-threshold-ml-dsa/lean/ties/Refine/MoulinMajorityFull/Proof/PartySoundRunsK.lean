import Refine.MoulinMajorityFull.Proof.PartyRuns
import Refine.MoulinMajorityFull.Proof.PartySoundBatchK
open Common MoulinMajority
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem runOn_batch_meetsK {j : Party G} {parts : List Bytes} {d : Duty G} {S : Finset (Party G)} {key : KeyInfo} {n : ℕ}
    {r : Saved} (l : Line) (task : moulin_majority_full.task.Task) (place : Usize) (record : key_share.KeyShare)
    (hcrew : quorum.Quorum.of task record.committee none ⦃ c => QuorumIs c (Task.batch S key n) ⦄)
    (hplace : partyOfPlace (Task.batch S key n) place.val = some j)
    (htask : task.kind = .Batch ∧ task.attempts.val = n ∧ (asked task).parts = parts)
    (hrec : KeyShareIs X.toTables record r) (hdk : ∀ i, d.keys i = r.pair (G.point i))
    (hpre : BatchPre l task record place d S key n j parts) :
    Meets X.toTables id endKind (host.ChainDone.runOn (.Batch task place record) l)
      ((batchRunK X.K d key).run (batchH j S key n parts d)) l
      (fun t L v => ∃ ready y, t = .Ok (.Batch ready) ∧ y.line = L ∧ Batch.PreparedK (Task.batch S key n) record (.Ok (.Ready ready)) y v) := by
  refine meets_weaken (runOn_meets_of (.Batch task place record) l (batchH j S key n parts d) .early _
    (fun x => batch.prepare_on x task record) prepDone (Batch.PreparedK (Task.batch S key n) record)
    (fun x => FreshLink x ∧ x.place = place) ?_ ?_ ?_ ?_) (fun _ _ h => h) ?_
  · dsimp only [runs.link_of]
    refine spec_bind hcrew fun c hc => ?_
    obtain ⟨k, hk, -, hk1, -⟩ := spec_imp_exists (link.placed_spec hpre.hfits hc record.keys hpre.hkl)
    simp only [alloc.sync.Arc.new, alloc.sync.Arc.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
      bind_tc_ok, hk]
    exact spec_bind (batch_new_linkIs (parts := parts) (d := d) (r := r) l c place k record hc hplace hrec.keys hdk
      (fun p hp => hk1 p hp) hpre.hnews) fun x hx => (spec_ok _).2 ⟨x, rfl, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  · intro x
    dsimp only [runs.run]
    congr 1; funext y; obtain ⟨r, y⟩ := y
    cases r with
    | Ok v => cases v <;> simp [prepDone, core.result.Result.Insts.CoreOpsTry.branch]
    | Err e => simp
  · intro x hx hxl hq
    obtain ⟨R₀, no, hR, hrd⟩ := hpre.hrnd x.quorum.val hx.group
    have hm := Batch.prepare_on_partyK (d := d) (key := key) (L := x) (task := task) (rec1 := record) hx rfl rfl
      (by rw [hxl]; exact hpre.hhost) (by rw [hxl]; exact hpre.hshort) hpre.htr0 hpre.hnt rfl htask.2.1 hR
      (by rw [hq.2]; exact hrd) hpre.hcls hpre.h32 (by rw [htask.1]; rfl) hpre.hG hpre.htOk hpre.hnp rfl hpre.hK hpre.hfits hpre.hkeys rfl rfl hpre.hsmall
      hpre.hseats hpre.htotal rfl
      (fun p i _ _ => by rw [hq.1.2]; simp [blockAt, batchH, Here.begin]) hpre.hsize hpre.hshows rfl hpre.hn16 hpre.laws
      hpre.hC hpre.hi hpre.hkeysOld hpre.hbig8 hpre.hw hpre.hsz hpre.hpk0 hpre.hshare0 hpre.hsq0 hpre.hK4 hpre.hold1
      hpre.hbig hpre.hshowLen (by rw [show (batchH j S key n parts d).l.parts = parts from rfl]; exact hpre.hrid)
    rw [hxl] at hm
    exact hm
  · intro t y b h
    unfold Batch.PreparedK at h
    split at h
    · obtain ⟨ready, _, rfl, -⟩ := h; exact ⟨_, rfl⟩
    · exact h.elim
  · rintro t L b ⟨v, y, rfl, hy, hp⟩
    unfold Batch.PreparedK at hp
    split at hp
    · obtain ⟨ready, z, hv, hrest⟩ := hp
      obtain rfl : v = .Ready ready := by simpa using hv
      refine ⟨ready, y, rfl, hy, ?_⟩
      unfold Batch.PreparedK
      rename_i hb
      rw [hb]
      exact ⟨ready, z, rfl, hrest⟩
    · exact hp.elim

end Refine.MoulinMajorityFull
