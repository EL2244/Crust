import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.BatchSetupPre
import Refine.MoulinMajorityFull.Proof.KeyRun
import Refine.MoulinMajorityFull.Proof.OnlineLocal
import Refine.MoulinMajorityFull.Proof.ReshareRuns
import Rust.MoulinMajorityFull.Models.ChainNew
open Common Refine.MoulinMajorityFull.Online _root_.Rust MoulinMajority
open moulin_majority_full moulin_majority_full.key_share moulin_majority_full.participant moulin_majority_full.participant.runs moulin_majority_full.quorum moulin_majority_full.resharing moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem endKind_err_same {α β : Type} (e : End) (h : Halt) :
    endKind (.Err e : core.result.Result α End) h ↔ endKind (.Err e : core.result.Result β End) h := by
  cases e <;> (try rename_i t; cases t) <;> exact Iff.rfl

theorem runOn_meets_of {T β : Type} (duty : runs.Duty) (l : Line) (H : Here G) (s : Stage) (p : Prg β)
    (callee : link.Link → Result (core.result.Result T End × link.Link)) (wrap : T → runs.Done)
    (Rc : core.result.Result T End → link.Link → β → Prop) (Q : link.Link → Prop)
    (hlink : runs.link_of l duty ⦃ r => ∃ x, r = .Ok x ∧ LinkIs x H s ∧ x.line = l ∧ Q x ⦄)
    (hrun : ∀ x, runs.run x duty = (do
      let (r, y) ← callee x
      match r with
      | .Ok v => ok (.Ok (wrap v), y)
      | .Err e => ok (.Err e, y)))
    (hc : ∀ x, LinkIs x H s → x.line = l → Q x → Meets X.toTables (fun y : link.Link => y.line) endKind (callee x) p l Rc)
    (hRc : ∀ t y b, Rc t y b → ∃ v, t = .Ok v) :
    Meets X.toTables id endKind (host.ChainDone.runOn duty l) p l
      (fun t L b => ∃ v y, t = .Ok (wrap v) ∧ y.line = L ∧ Rc (.Ok v) y b) := by
  obtain ⟨r, hr, x, rfl, hx, hxl, hq⟩ := spec_imp_exists hlink
  have hm := hc x hx hxl hq
  unfold host.ChainDone.runOn
  rw [hr, bind_tc_ok]
  show Meets _ _ _ (do let (r, y) ← runs.run x duty; ok (r, y.line)) _ _ _
  rw [hrun x]
  unfold Meets at hm ⊢
  intro hg
  have hm := hm hg
  rcases he : exec X.toTables p.run l with ⟨(h | b) | _ | _, l'⟩ <;> rw [he] at hm
  · obtain ⟨t, L', hc', hl', hk⟩ := hm
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, l', ?_, rfl, (endKind_err_same e h).1 hk⟩
    rw [hc']; simp [hl']
  · obtain ⟨t, L', hc', hl', hR⟩ := hm
    obtain ⟨v, rfl⟩ := hRc _ _ _ hR
    refine ⟨.Ok (wrap v), l', ?_, rfl, v, L', rfl, hl', hR⟩
    rw [hc']; simp [hl']
  · intro ho
    obtain ⟨t, L', hc', hl', h, hk⟩ := hm ho
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, l', ?_, rfl, h, (endKind_err_same e h).1 hk⟩
    rw [hc']; simp [hl']
  · trivial

def FreshLink (x : link.Link) : Prop := x.passed.bv = 0 ∧ x.run_keys.val = []

omit X in
theorem new_linkIs {t : MoulinMajority.Task G} {j : Party G} {parts : List Bytes} (l : link.line.Line) (c : quorum.Quorum) (place : Usize)
    (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (hc : QuorumIs c t)
    (hp : partyOfPlace t place.val = some j) :
    link.Link.new l ⟨c⟩ place keys ⦃ x => LinkIs x (Here.begin j t parts) .early ∧ x.line = l ∧ FreshLink x ⦄ := by
  rw [new_eq]
  refine (spec_ok _).2 ⟨?_, rfl, rfl, rfl⟩
  exact
    { group := hc, place := hp, keys := fun _ _ _ _ _ h => (h rfl).elim,
      sid := fun h => (h rfl).elim, digest := fun h => (h rfl).elim, round := Or.inl rfl,
      runs := fun _ h => (h rfl).elim, erased := fun h => (by cases h), early := fun _ => rfl,
      seeds := fun h => (by cases h), mode := (by simp [link.CLOSED, modeOf, Here.begin]),
      showing := fun h => (by cases h) }

omit X in
@[simp] theorem runs_branch_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T End) = ok (.Continue x) := rfl
omit X in
@[simp] theorem runs_branch_err {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T End) = ok (.Break (.Err e)) := rfl

omit X in
theorem link_of_new {t : MoulinMajority.Task G} {j : Party G} {parts : List Bytes} (l : Line) (task : moulin_majority_full.task.Task) (place : Usize)
    (roster : Committee) (new : Option Committee)
    (keys : Result (alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))))
    (hkeys : ∃ k, keys = ok k) (hcrew : Quorum.of task roster new ⦃ c => QuorumIs c t ⦄)
    (hplace : partyOfPlace t place.val = some j) :
    (do let c ← Quorum.of task roster new; let a ← alloc.sync.Arc.new c; let k ← keys
        let y ← link.Link.new l a place k; ok (core.result.Result.Ok y : core.result.Result link.Link End))
      ⦃ r => ∃ x, r = .Ok x ∧ LinkIs x (Here.begin j t parts) .early ∧ x.line = l ∧ FreshLink x ⦄ := by
  obtain ⟨k, rfl⟩ := hkeys
  refine spec_bind hcrew fun c hc => ?_
  simp only [alloc.sync.Arc.new, bind_tc_ok]
  exact spec_bind (new_linkIs (parts := parts) l c place k hc hplace) fun x hx => (spec_ok _).2 ⟨x, rfl, hx.1, hx.2.1, hx.2.2⟩

theorem runOn_key_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) (laws : ring.HeldLaws X)
    (home : Bytes → Option ℕ) {ρ : ℕ} {j : Party G}
    {parts : List Bytes} {d : Duty G} (l : Line) (task : moulin_majority_full.task.Task) (place : Usize) (roster : Committee)
    (hl : link.line.Line.bare l = false)
    (hcrew : Quorum.of task roster none ⦃ c => QuorumIs c (Task.keygen (G := G) ρ) ⦄)
    (hplace : partyOfPlace (Task.keygen (G := G) ρ) place.val = some j)
    (ha : AskedIs X.toTables home (asked task) (Task.keygen (G := G) ρ)) (hparts : parts = (asked task).parts)
    (hr : bytes roster.val = d.committee) (hfits : CommitteeFits d.committee) (hlaid : Laid G ρ d.committee)
    (hhome : home (X.hashed "cohort" [d.committee]) = some ρ)
    (hkey : ∀ i, d.hostKey i = hostAt d.committee (G.point i - 1)) (hpoint : d.point = G.point j) (horigin : d.origin = [])
    (hkeys : d.keys = fun _ => [])
    (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568) (hout : l.out = none) (hhostl : l.host.isSome) (hshort : ShortLine l)
    (hseats : task.parties.val.length < 2 ^ 20) (hj : j ∈ (Task.keygen ρ : MoulinMajority.Task G).parties)
    (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok) (hnp : NewPoints (Task.keygen ρ : MoulinMajority.Task G)) (hsm : Small (Task.keygen ρ : MoulinMajority.Task G))
    (hlf : LinkFits (Task.keygen ρ : MoulinMajority.Task G))
    (hpt : ∀ i ∈ allParties (Task.keygen ρ : MoulinMajority.Task G), 1 ≤ G.point i ∧ G.point i ≤ committeeSize d.committee)
    (hnamed : bytes task.committee.val = X.hashed "cohort" [d.committee]) (hgap : Gapless G) :
    Meets X.toTables id endKind (host.ChainDone.runOn (.Key task place roster) l)
      ((keyRun X.K d).run (Here.begin j (.keygen ρ) parts)) l
      (fun t _ v => ∃ b, t = .Ok (.Key b) ∧ v.1 = .done (bytes b.val)) := by
  refine meets_weaken (runOn_meets_of (.Key task place roster) l (Here.begin j (.keygen ρ) parts) .early _
    (fun x => moulin_majority_full.key.generate_on x task roster) runs.Done.Key
    (fun r _ v => ∃ b, r = .Ok b ∧ v.1 = .done (bytes b.val)) FreshLink ?_ ?_ ?_ ?_) (fun _ _ h => h) ?_
  · dsimp only [runs.link_of]
    exact link_of_new l task place roster none _
      ⟨_, by simp [alloc.sync.Arc.Insts.CoreDefaultDefault.default, secret_default_vec]; rfl⟩ hcrew hplace
  · intro x
    dsimp only [runs.run]
    congr 1; funext y; obtain ⟨r, y⟩ := y
    cases r <;> simp
  · intro x hx hxl hfr
    have hm := generate_on_meets hok hw laws home x task roster hx (by rw [hxl]; exact hl) ha hparts hr hfits hlaid hhome hkey
      hpoint horigin hkeys hkem hct henc (by rw [hxl]; exact hout) (by rw [hxl]; exact hhostl) (by rw [hxl]; exact hshort)
      hfr.1 hfr.2 hseats hj htok hnp hsm hlf hpt hnamed hgap
    rw [hxl] at hm
    exact hm
  · rintro t y b ⟨b', h, -⟩; exact ⟨b', h⟩
  · rintro t L b ⟨v, y, rfl, -, b', hb, hv⟩
    exact ⟨v, rfl, by cases hb; exact hv⟩

structure ResharePre (l : Line) (task : moulin_majority_full.task.Task) (record : KeyShare) (new : Committee) (r : Saved)
    (d : Duty G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (j : Party G) (parts : List Bytes) : Prop where
  (ok : G.Ok)
  (h64 : System.Platform.numBits = 64)
  (hnew : (Task.reshare (G := G) S key ρ).receivers ≠ ∅)
  (htok : (Task.reshare (G := G) S key ρ).Ok)
  (hnp : NewPoints (Task.reshare (G := G) S key ρ))
  (hs : Small (Task.reshare (G := G) S key ρ))
  (hf : LinkFits (Task.reshare (G := G) S key ρ))
  (hkem : ∀ y, X.valid y = decide (X.K.key y))
  (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
  (hout : l.out = none)
  (hhostl : l.host.isSome)
  (hshort : ShortLine l)
  (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
  (hbig : 1568 * (allParties (Task.reshare (G := G) S key ρ)).length ≤ 2 ^ 25)
  (hshow : ((Here.begin (G := G) j (.reshare S key ρ) parts).seeds.flatten ++
      ((Task.reshare (G := G) S key ρ).partners j).flatMap (Here.begin (G := G) j (.reshare S key ρ) parts).runs).length ≤ Usize.max)
  (hparts : parts = (asked task).parts)
  (hseats : task.parties.val.length < 2 ^ 20)
  (hro : ∀ j ∈ (Task.reshare (G := G) S key ρ).parties, G.point j ≤ committeeSize (bytes record.committee.val))
  (hrn : ∀ j ∈ (Task.reshare (G := G) S key ρ).receivers, G.point j ≤ committeeSize (bytes new.val))
  (hnh : ∀ nv, task.new = some nv → bytes nv.val = X.hashed "cohort" [bytes new.val])
  (hrt : committeeThreshold (bytes new.val) = G.threshold ρ)
  (hdn : ∀ i, i ∉ (Task.reshare (G := G) S key ρ).parties → d.keys i = [])
  (hfit : r.Fits)
  (hpt : ∀ i ∈ (Task.reshare (G := G) S key ρ).parties, G.point i ≤ committeeSize r.committee)
  (hp1 : ∀ i, 1 ≤ G.point i)

theorem runOn_reshare_meets (home : Bytes → Option ℕ) {j : Party G} {parts : List Bytes} {d : Duty G} {S : Finset (Party G)}
    {key : KeyInfo} {ρ : ℕ} {r : Saved} (l : Line) (task : moulin_majority_full.task.Task) (place : Usize) (record : KeyShare)
    (new : Committee)
    (hcrew : Quorum.of task record.committee (some new) ⦃ c => QuorumIs c (Task.reshare S key ρ) ⦄)
    (hplace : partyOfPlace (Task.reshare S key ρ) place.val = some j)
    (ht : AskedIs X.toTables home (asked task) (Task.reshare S key ρ)) (hj : j ∈ S)
    (hd : ReshareDuty (Here.begin j (.reshare S key ρ) parts) record new r d)
    (hpre : ResharePre l task record new r d S key ρ j parts) :
    Meets X.toTables id endKind (host.ChainDone.runOn (.Reshare task place record new) l)
      ((reshareRun X.K d key ρ).run (Here.begin j (.reshare S key ρ) parts)) l
      (fun t _ v => ∃ b, t = .Ok (.Reshared b) ∧ v.1 = .last (bytes b.val)) := by
  refine meets_weaken (runOn_meets_of (.Reshare task place record new) l (Here.begin j (.reshare S key ρ) parts) .early _
    (fun x => reshare_old x task record new) Done.Reshared
    (fun r y v => ∃ b, r = .Ok b ∧ v.1 = .last (bytes b.val) ∧ LinkIs y v.2 .committed) FreshLink ?_ ?_ ?_ ?_) (fun _ _ h => h) ?_
  · dsimp only [runs.link_of]
    exact link_of_new l task place record.committee (some new) _
      ⟨_, by simp [alloc.sync.Arc.Insts.CoreDefaultDefault.default, secret_default_vec]; rfl⟩ hcrew hplace
  · intro x
    dsimp only [runs.run]
    congr 1; funext y; obtain ⟨r, y⟩ := y
    cases r <;> simp
  · intro x hx hxl hfr
    have hm := hand_on_spec hpre.ok hpre.h64 home hx rfl ht rfl hj hd hpre.hnew rfl rfl hpre.htok hpre.hnp hpre.hs hpre.hf
      hpre.hkem hpre.hct (by rw [hxl]; exact hpre.hout) (by rw [hxl]; exact hpre.hhostl) (by rw [hxl]; exact hpre.hshort)
      hfr.1 hpre.henc hpre.hbig hpre.hshow hpre.hparts hpre.hseats hpre.hro hpre.hrn hpre.hnh hpre.hrt hfr.2
      (fun _ => rfl) rfl hpre.hdn hpre.hfit hpre.hpt hpre.hp1
    rw [hxl] at hm
    exact hm
  · rintro t y b ⟨b', h, -⟩; exact ⟨b', h⟩
  · rintro t L b ⟨v, y, rfl, -, b', hb, hv, -⟩
    exact ⟨v, rfl, by cases hb; exact hv⟩

structure JoinPre (l : Line) (task : moulin_majority_full.task.Task) (joining : approval.Joining) (S : Finset (Party G))
    (key : KeyInfo) (ρ : ℕ) (j : Party G) (parts : List Bytes) : Prop where
  (ok : G.Ok)
  (h64 : System.Platform.numBits = 64)
  (hnew : (Task.reshare (G := G) S key ρ).receivers ≠ ∅)
  (htok : (Task.reshare (G := G) S key ρ).Ok)
  (hnp : NewPoints (Task.reshare (G := G) S key ρ))
  (hs : Small (Task.reshare (G := G) S key ρ))
  (hf : LinkFits (Task.reshare (G := G) S key ρ))
  (hkem : ∀ y, X.valid y = decide (X.K.key y))
  (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
  (hout : l.out = none)
  (hhostl : l.host.isSome)
  (hshort : ShortLine l)
  (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
  (hbig : 1568 * (allParties (Task.reshare (G := G) S key ρ)).length ≤ 2 ^ 25)
  (hshow : ((Here.begin (G := G) j (.reshare S key ρ) parts).seeds.flatten ++
      ((Task.reshare (G := G) S key ρ).partners j).flatMap (Here.begin (G := G) j (.reshare S key ρ) parts).runs).length ≤ Usize.max)
  (hparts : parts = (asked task).parts)
  (hseats : task.parties.val.length < 2 ^ 20)
  (hro : ∀ i ∈ (Task.reshare (G := G) S key ρ).parties, G.point i ≤ committeeSize (bytes joining.old.val))
  (hrn : ∀ i ∈ (Task.reshare (G := G) S key ρ).receivers, G.point i ≤ committeeSize (bytes joining.new.val))
  (hkey : KeyIs X.toTables joining.key.val key.rho key.t)
  (hgap : Gapless G)
  (hNn : committeeSize (bytes joining.new.val) = (Task.reshare (G := G) S key ρ).receiverList.length)
  (hon : ∀ i ∈ G.members (G.committee j), i ∈ (Task.reshare (G := G) S key ρ).receiverList)
  (hcount : (G.members (G.committee j)).card = (Task.reshare (G := G) S key ρ).receiverList.length)

theorem runOn_join_meets (home : Bytes → Option ℕ) {j : Party G} {parts : List Bytes} {d : Duty G} {S : Finset (Party G)}
    {key : KeyInfo} {ρ : ℕ} (l : Line) (task : moulin_majority_full.task.Task) (place : Usize)
    (joining : approval.Joining)
    (hcrew : Quorum.of task joining.old (some joining.new) ⦃ c => QuorumIs c (Task.reshare S key ρ) ⦄)
    (hplace : partyOfPlace (Task.reshare S key ρ) place.val = some j)
    (ht : AskedIs X.toTables home (asked task) (Task.reshare S key ρ)) (hj : j ∉ S)
    (hd : JoinDuty (Here.begin j (.reshare S key ρ) parts) task joining d) (hpre : JoinPre l task joining S key ρ j parts) :
    Meets X.toTables id endKind (host.ChainDone.runOn (.Join task place joining) l)
      ((reshareRun X.K d key ρ).run (Here.begin j (.reshare S key ρ) parts)) l
      (fun t _ v => ∃ b, t = .Ok (.Key b) ∧ v.1 = .done (bytes b.val)) := by
  refine meets_weaken (runOn_meets_of (.Join task place joining) l (Here.begin j (.reshare S key ρ) parts) .early _
    (fun x => join_on x task joining) runs.Done.Key
    (fun r y v => ∃ b, r = .Ok b ∧ v.1 = .done (bytes b.val) ∧ LinkIs y v.2 .committed) FreshLink ?_ ?_ ?_ ?_) (fun _ _ h => h) ?_
  · dsimp only [runs.link_of]
    exact link_of_new l task place joining.old (some joining.new) _
      ⟨_, by simp [alloc.sync.Arc.Insts.CoreDefaultDefault.default, secret_default_vec]; rfl⟩ hcrew hplace
  · intro x
    dsimp only [runs.run]
    congr 1; funext y; obtain ⟨r, y⟩ := y
    cases r <;> simp
  · intro x hx hxl hfr
    have hm := join_on_spec hpre.ok hpre.h64 home hx rfl ht rfl hj hd hpre.hnew rfl rfl hpre.htok hpre.hnp hpre.hs hpre.hf
      hpre.hkem hpre.hct (by rw [hxl]; exact hpre.hout) (by rw [hxl]; exact hpre.hhostl) (by rw [hxl]; exact hpre.hshort)
      hfr.1 hpre.henc hpre.hbig hpre.hshow hpre.hparts hpre.hseats hpre.hro hpre.hrn hfr.2 (fun _ => rfl) rfl hpre.hkey
      hpre.hgap hpre.hNn hpre.hon hpre.hcount
    rw [hxl] at hm
    exact hm
  · rintro t y b ⟨b', h, -⟩; exact ⟨b', h⟩
  · rintro t L b ⟨v, y, rfl, -, b', hb, hv, -⟩
    exact ⟨v, rfl, by cases hb; exact hv⟩

def batchH (j : Party G) (S : Finset (Party G)) (key : KeyInfo) (n : ℕ) (parts : List Bytes) (d : Duty G) : Here G :=
  { Here.begin j (.batch S key n) parts with keys := d.keys }

omit X in
theorem batch_new_linkIs {j : Party G} {S : Finset (Party G)} {key : KeyInfo} {n : ℕ} {parts : List Bytes} {d : Duty G}
    {r : Saved} (l : link.line.Line) (c : quorum.Quorum) (place : Usize)
    (k : secret.Secret (alloc.vec.Vec U8)) (record : KeyShare)
    (hc : QuorumIs c (Task.batch S key n)) (hp : partyOfPlace (Task.batch S key n) place.val = some j)
    (hkeys : bytes record.keys.val.val = r.keys) (hdk : ∀ i, d.keys i = r.pair (G.point i))
    (hk : ∀ p (hp : p < (Task.batch (G := G) S key n).partyList.length),
      blockAt 64 p (bytes k.val) = blockAt 64 (G.point (Task.batch (G := G) S key n).partyList[p] - 1) (bytes record.keys.val.val))
    (hnews : (Task.batch (G := G) S key n).receiverList = []) :
    link.Link.new l ⟨c⟩ place ⟨k⟩ ⦃ x => LinkIs x (batchH j S key n parts d) .early ∧ x.line = l ∧ FreshLink x ∧
      x.place = place ⦄ := by
  rw [new_eq]
  refine (spec_ok _).2 ⟨?_, rfl, ⟨rfl, rfl⟩, rfl⟩
  exact
    { group := hc, place := hp,
      keys := fun _ p i hpi _ _ => by
        have hpi' : (Task.batch (G := G) S key n).partyList[p]? = some i := by
          have this : ((Task.batch (G := G) S key n).partyList ++ (Task.batch (G := G) S key n).receiverList)[p]? = some i := hpi
          rw [hnews, List.append_nil] at this; exact this
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hpi'
        show blockAt 64 p (bytes k.val) = d.keys i
        rw [hk p hlt, hget, hdk, hkeys]; rfl,
      sid := fun h => (h rfl).elim, digest := fun h => (h rfl).elim, round := Or.inl rfl,
      runs := fun _ h => (h rfl).elim, erased := fun h => (by cases h), early := fun _ => rfl,
      seeds := fun h => (by cases h), mode := (by simp [link.CLOSED, modeOf, batchH, Here.begin]),
      showing := fun h => (by cases h) }

structure BatchPre (l : Line) (task : moulin_majority_full.task.Task) (record : KeyShare) (place : Usize) (d : Duty G)
    (S : Finset (Party G)) (key : KeyInfo) (n : ℕ) (j : Party G) (parts : List Bytes) : Prop where
  (hhost : l.host.isSome)
  (hshort : ShortLine l)
  (htr0 : n ≠ 0)
  (hnt : Batch.NoTargets (batchH j S key n parts d))
  (hrnd : ∀ c : quorum.Quorum, QuorumIs c (Task.batch S key n) → ∃ R₀ no, Audit.Rounders c R₀ no ∧
    ((place.val < R₀) ↔ j ∈ (Task.batch (G := G) S key n).rounders))
  (hcls : Committee.params record.committee ⦃ m => m.val = Draw.classNo (G.params (Task.batch (G := G) S key n).committee) ⦄)
  (h32 : G.params (Task.batch (G := G) S key n).committee = .c32)
  (hG : G.Ok)
  (htOk : (Task.batch (G := G) S key n).Ok)
  (hnp : NewPoints (Task.batch (G := G) S key n))
  (hK : 384 * n ≤ Usize.max)
  (hfits : LinkFits (Task.batch (G := G) S key n))
  (hkeys : ∀ i ∈ (Task.batch (G := G) S key n).partners j, (d.keys i).length = 64)
  (hsmall : Small (Task.batch (G := G) S key n))
  (hseats : 35 * (allParties (Task.batch (G := G) S key n)).length ≤ Usize.max)
  (htotal : 8 * (64 + 384 * n) ≤ Usize.max)
  (hsize : 8 * (64 * ((Task.batch (G := G) S key n).partyList ++ (Task.batch (G := G) S key n).receiverList).length) + 64 ≤ Usize.max)
  (hshows : ∀ Ss : List Bytes, Ss.length ≤ 2 * n → (∀ y ∈ Ss, y.length = 64) →
    (Ss.flatten ++ ((Task.batch (G := G) S key n).partners j).flatMap (batchH j S key n parts d).runs).length ≤ Usize.max)
  (hn16 : 2 * n < 2 ^ 16)
  (laws : ring.HeldLaws X)
  (hC : Check.Checks (Task.batch (G := G) S key n) 11)
  (hi : j ∈ (Task.batch (G := G) S key n).parties)
  (hkeysOld : ∀ i ∈ (Task.batch (G := G) S key n).partyList.erase j, (d.keys i).length = 64)
  (hbig8 : 8 * (32 * (Task.batch (G := G) S key n).partyList.length) + 64 ≤ Usize.max)
  (hw : System.Platform.numBits = 64)
  (hsz : (Task.batch (G := G) S key n).partyList.length ≤ 128)
  (hpk0 : PublicKeyIs record.key key.rho (X.ora (.a key.rho)) key.t)
  (hshare0 : Audit.Tab Audit.IsP record.share.val 2944 (fun k => (d.share k).1))
  (hsq0 : Audit.Tab Audit.IsQ record.share_q.val 1280 (fun k => (d.share k).2))
  (hK4 : n % 4 = 0 ∧ n ≤ 32)
  (hold1 : 1 ≤ (Task.batch (G := G) S key n).partyList.length)
  (hbig : 192 * (Task.batch (G := G) S key n).partyList.length ≤ Usize.max)
  (hshowLen : 64 * (2 * n) + 64 * ((Task.batch (G := G) S key n).partners j).length ≤ Usize.max)
  (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
    ns.length = (allParties (Task.batch (G := G) S key n)).length →
    task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (parts ++ ns)) ⦄)
  (hkl : ∀ i ∈ (Task.batch (G := G) S key n).partyList, 64 * G.point i ≤ record.keys.val.val.length)
  (hnews : (Task.batch (G := G) S key n).receiverList = [])

def prepDone : moulin_majority_full.batch.Prepared → runs.Done
  | .Ready r => .Batch r
  | .Helped y => .Helped y

theorem runOn_online_meets {H : Here G} {p : ReadyBatch} {keep : OutputShares} {z : ℕ → ℕ → Fq} {ts : List ℕ} {m : Bytes} {d : Duty G}
    (l : Line) (base : link.Base) (w : Signing)
    (hbase : link.Base.link base l ⦃ x => LinkIs x H .committed ∧ x.line = l ⦄)
    (ok : G.Ok) (hshort : ShortLine l)
    (hbare : H.bare = false) (hat : H.l.runBelow = .inr 0) (hstart : H.l.start = H.l.n)
    (htries : H.l.attempts = ts.length) (hlive : H.l.live = 0) (hts : ts ≠ [])
    (hn2 : 2 ≤ H.l.n) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsmall : Small H.l.task) (hold : H.l.party ∈ H.l.task.parties)
    (hlen : ts.length ≤ 255) (h32 : ∀ τ ∈ ts, τ < 32) (hnd : ts.Pairwise (· < ·)) (hmk : ¬ (H.l.task matches .keygen _))
    (hkeys0 : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
    (hshows0 : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (h64 : System.Platform.numBits = 64) (hnew : H.l.task.receiverList = []) (hk0 : H.l.task.slots = 0) (hsz : H.l.task.partyList.length ≤ 128)
    (hw : OnlineIs w p (G.params H.l.task.committee) (some keep) z ts (Fips.muOf X.H ⟨p.key.rho, p.A, high p.key.t⟩ m)) :
    Meets X.toTables id endKind (host.ChainDone.runOn (.Signing base w) l)
      ((late X.K keep (serve d keep) (signingHere H.l.task H.l.party p ts m)).run H) l
      (fun t L v => ∃ o y, t = .Ok (.Signing o) ∧ y.line = L ∧ Signed (.Ok o) y v) := by
  refine runOn_meets_of (.Signing base w) l H .committed _
    (fun x => sign_on x w) Done.Signing Signed (fun _ => True) ?_ ?_ ?_ ?_
  · dsimp only [runs.link_of]
    exact spec_bind hbase fun x hx => (spec_ok _).2 ⟨x, rfl, hx.1, hx.2, trivial⟩
  · intro x
    dsimp only [runs.run]
    congr 1; funext y; obtain ⟨r, y⟩ := y
    cases r <;> simp
  · intro x hx hxl hfr
    have hm := sign_on_meets (d := d) ok hx (by rw [hxl]; exact hshort) hbare hat hstart htries hlive hts hn2 htOk
      hnp hsmall hold hlen h32 hnd hmk hkeys0 hshows0 h64 hnew hk0 hsz hw
    rw [hxl] at hm
    exact hm
  · intro t y b h
    unfold Signed at h
    split at h
    · exact ⟨none, h.2⟩
    · obtain ⟨z, rfl, -⟩ := h; exact ⟨some z, rfl⟩
end Refine.MoulinMajorityFull
