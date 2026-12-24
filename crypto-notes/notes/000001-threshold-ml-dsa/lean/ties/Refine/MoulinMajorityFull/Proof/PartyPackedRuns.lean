import Refine.MoulinMajorityFull.Proof.PackedRunRole
import Refine.MoulinMajorityFull.Proof.PartyRuns
open Common Refine.MoulinMajorityFull.PackedRun _root_.Rust MoulinMajority
open moulin_majority_full.key_share moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

def packedH (j : Party G) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (parts : List Bytes) (d : Duty G) : Here G :=
  { Here.begin j (.batch S key K) parts with keys := d.keys }

omit X in
theorem packed_new_linkIs {j : Party G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {parts : List Bytes} {d : Duty G}
    {r : Saved} (l : link.line.Line) (c : quorum.Quorum) (place : Usize)
    (k : secret.Secret (alloc.vec.Vec U8)) (record : KeyShare)
    (hc : QuorumIs c (Task.batch S key K)) (hp : partyOfPlace (Task.batch S key K) place.val = some j)
    (hkeys : bytes record.keys.val.val = r.keys) (hdk : ∀ i, d.keys i = r.pair (G.point i))
    (hk : ∀ p (hp : p < (Task.batch (G := G) S key K).partyList.length),
      blockAt 64 p (bytes k.val) = blockAt 64 (G.point (Task.batch (G := G) S key K).partyList[p] - 1) (bytes record.keys.val.val))
    (hnews : (Task.batch (G := G) S key K).receiverList = []) :
    link.Link.new l ⟨c⟩ place ⟨k⟩ ⦃ x => LinkIs x (packedH j S key K parts d) .early ∧ x.line = l ∧ FreshLink x ∧
      x.place = place ∧ x.deals = none ⦄ := by
  rw [new_eq]
  refine (spec_ok _).2 ⟨?_, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact
    { group := hc, place := hp,
      keys := fun _ p i hpi _ _ => by
        have hpi' : (Task.batch (G := G) S key K).partyList[p]? = some i := by
          have this : ((Task.batch (G := G) S key K).partyList ++ (Task.batch (G := G) S key K).receiverList)[p]? = some i := hpi
          rw [hnews, List.append_nil] at this; exact this
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hpi'
        show blockAt 64 p (bytes k.val) = d.keys i
        rw [hk p hlt, hget, hdk, hkeys]; rfl,
      sid := fun h => (h rfl).elim, digest := fun h => (h rfl).elim, round := Or.inl rfl,
      runs := fun _ h => (h rfl).elim, erased := fun h => (by cases h), early := fun _ => rfl,
      seeds := fun h => (by cases h), mode := (by simp [link.CLOSED, modeOf, packedH, Here.begin]),
      showing := fun h => (by cases h) }

structure PackedPre (l : Line) (task : moulin_majority_full.task.Task) (record : KeyShare) (place : Usize) (d : Duty G)
    (S : Finset (Party G)) (key : KeyInfo) (K : Size) (j : Party G) (parts : List Bytes) : Prop where
  (hhost : l.host.isSome)
  (hshort : ShortLine l)
  (hnt : Batch.NoTargets (packedH j S key K parts d))
  (htt : task.attempts.val = (Task.batch (G := G) S key K).attempts)
  (hkind : task.kind = .Packed)
  (hcls : Committee.params record.committee ⦃ m => m.val = Draw.classNo (G.params (Task.batch (G := G) S key K).committee) ⦄)
  (h32 : G.params (Task.batch (G := G) S key K).committee = .c32)
  (ok' : MoulinMajority.Packed.Ok (Task.batch (G := G) S key K))
  (hnp : NewPoints (Task.batch (G := G) S key K))
  (laws : ring.HeldLaws X)
  (hi : j ∈ (Task.batch (G := G) S key K).parties)
  (hkeysOld : ∀ i ∈ (Task.batch (G := G) S key K).partyList.erase j, (d.keys i).length = 64)
  (hw : System.Platform.numBits = 64)
  (hpk0 : PublicKeyIs record.key key.rho (X.ora (.a key.rho)) key.t)
  (hshare0 : Audit.Tab Audit.IsP record.share.val 2944 (fun k => (d.share k).1))
  (hsq0 : Audit.Tab Audit.IsQ record.share_q.val 1280 (fun k => (d.share k).2))
  (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
    ns.length = (allParties (Task.batch (G := G) S key K)).length →
    task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (parts ++ ns)) ⦄)
  (hfits : LinkFits (Task.batch (G := G) S key K))
  (hkl : ∀ i ∈ (Task.batch (G := G) S key K).partyList, 64 * G.point i ≤ record.keys.val.val.length)
  (hnews : (Task.batch (G := G) S key K).receiverList = [])

theorem runOn_packed_meets {j : Party G} {parts : List Bytes} {d : Duty G} {S : Finset (Party G)} {key : KeyInfo} {K : Size}
    {r : Saved} (l : Line) (task : moulin_majority_full.task.Task) (place : Usize) (record : KeyShare)
    (hcrew : quorum.Quorum.of task record.committee none ⦃ c => QuorumIs c (Task.batch S key K) ⦄)
    (hplace : partyOfPlace (Task.batch S key K) place.val = some j)
    (hrec : KeyShareIs X.toTables record r) (hdk : ∀ i, d.keys i = r.pair (G.point i))
    (hpre : PackedPre l task record place d S key K j parts) :
    Meets X.toTables id endKind (host.ChainDone.runOn (.Batch task place record) l)
      ((batchRunK X.K d key).run (packedH j S key K parts d)) l
      (fun t L v => ∃ pr y, t = .Ok (prepDone pr) ∧ y.line = L ∧ PreparedP (Task.batch S key K) record (.Ok pr) y v) := by
  refine runOn_meets_of (.Batch task place record) l (packedH j S key K parts d) .early _
    (fun x => moulin_majority_full.batch.prepare_on x task record) prepDone (PreparedP (Task.batch S key K) record)
    (fun x => FreshLink x ∧ x.place = place ∧ x.deals = none) ?_ ?_ ?_ ?_
  · dsimp only [runs.link_of]
    refine spec_bind hcrew fun c hc => ?_
    obtain ⟨k, hk, -, hk1, -⟩ := spec_imp_exists (link.placed_spec hpre.hfits hc record.keys hpre.hkl)
    simp only [alloc.sync.Arc.new, alloc.sync.Arc.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
      bind_tc_ok, hk]
    exact spec_bind (packed_new_linkIs (parts := parts) (d := d) (r := r) l c place k record hc hplace hrec.keys hdk
      (fun p hp => hk1 p hp) hpre.hnews) fun x hx => (spec_ok _).2 ⟨x, rfl, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
  · intro x
    dsimp only [runs.run]
    congr 1; funext y; obtain ⟨r, y⟩ := y
    cases r with
    | Ok v => cases v <;> simp [prepDone, core.result.Result.Insts.CoreOpsTry.branch]
    | Err e => simp
  · intro x hx hxl hq
    have hm := prepare_on_packed (d := d) (key := key) (L := x) (task := task) (rec1 := record) hx rfl rfl hq.2.2
      (by rw [hxl]; exact hpre.hhost) (by rw [hxl]; exact hpre.hshort) hpre.hnt rfl hpre.htt hpre.hkind hpre.hcls hpre.h32
      hpre.ok' hpre.hnp rfl rfl rfl rfl
      (fun p i _ _ => by rw [hq.1.2]; simp [blockAt, packedH, Here.begin]) rfl hpre.laws hpre.hi hpre.hkeysOld
      (by simp [packedH, Here.begin]) hpre.hw hpre.hpk0 hpre.hshare0 hpre.hsq0
      (by rw [show (packedH j S key K parts d).l.parts = parts from rfl]; exact hpre.hrid)
    rw [hxl] at hm
    exact hm
  · intro t y b h
    unfold PreparedP at h
    split at h
    · obtain ⟨ready, _, rfl, -⟩ := h; exact ⟨_, rfl⟩
    · obtain ⟨y', rfl, -⟩ := h; exact ⟨_, rfl⟩
end Refine.MoulinMajorityFull
