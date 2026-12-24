import Refine.MoulinMajorityFull.Proof.LinkCommitPass
import Refine.MoulinMajorityFull.Proof.LinkSendKept
import Refine.MoulinMajorityFull.Proof.PackedShapeCommitted
open Refine.MoulinMajorityFull.LinkSend MoulinMajority MoulinMajority.Packed
open moulin_majority_full.link moulin_majority_full.packed.commit moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def committedLink (x : link.Link) : link.Link :=
  { x with run_keys := alloc.vec.Vec.new U8, seeds := alloc.vec.Vec.new U8, mode := link.CLOSED }

def commitAfter (x : link.Link) (r : core.result.Result received.Received End) (self1 : link.Link) :
    Result ((core.result.Result Unit End) × link.Link) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue ld => do
    let tagged ← self1.committed_tags ld x.digest
    if tagged = true then Result.ok () else fail Error.panic
    let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq self1.quorum.val.kind task.Kind.Packed
    if b then do
      let c ← packed.commit.kept self1.quorum.val
      let a ← alloc.sync.Arc.new c
      Result.ok (core.result.Result.Ok (), { self1 with quorum := a })
    else Result.ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break res => do
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
      (core.convert.FromSame End) res
    Result.ok (r1, self1)

omit X in
theorem endKind_err_cast {α β : Type} (e : End) (h : Halt) :
    endKind (.Err e : core.result.Result α End) h ↔ endKind (.Err e : core.result.Result β End) h := by
  cases e <;> (try rename_i a; cases a) <;> exact Iff.rfl

theorem committedLink_is {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : H.bare = false) :
    LinkIs (committedLink x) H .committed :=
  ⟨hx.group, hx.place, hx.keys, hx.sid, hx.digest, hx.round.imp_right fun h => ⟨rfl, h.2⟩, fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩,
    fun h => (by cases h), fun h => (by cases h), (by simp [committedLink, modeOf, hb, link.CLOSED]), fun h => (by cases h)⟩

omit X in
theorem close_eq {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : H.bare = false) :
    x.close = .ok (.Ok (), committedLink x) := by
  have hm : x.mode ≠ link.REPLAYS := by
    intro e; have := hx.mode; rw [e] at this; simp [modeOf, hb, link.REPLAYS] at this; split_ifs at this <;> simp_all
  have hnew : (alloc.vec.Vec.new U8).val = [] := rfl
  unfold link.Link.close
  rw [if_neg hm]
  simp only [secret_default_vec, bind_tc_ok, core.hint.black_box, if_true, secret.Secret.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.is_empty, guard.hold, hnew, List.isEmpty_nil]
  rfl

theorem Link.commit_any_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hl : s ≠ .committed)
    (hb : H.bare = false) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hold : H.l.party ∈ H.l.task.signers) (hshort : ShortLine x.line)
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool}
    (hF : ∀ fs dt, committed x.quorum.val = .ok fs → dt.val = [alloc.vec.Vec.new U8] →
      Round X.toTables fs dt H b echo lists spread .commit)
    (hok : RoundOk H .committed b echo lists spread .commit)
    (hfit : ∀ fs, committed x.quorum.val = .ok fs → FormFits fs H .commit)
    (htf : ∀ fs, committed x.quorum.val = .ok fs → TradeFits fs H .committed .commit) :
    Meets X.toTables (·.line) endKind (x.commit) (StateT.run (Here.sendHead b echo lists spread .commit) H) x.line
      (fun t x' v => t = .Ok () ∧ ∃ x₁, LinkIs x₁ v.2 .committed ∧ x₁.round.val + v.2.l.start = v.2.l.n + 1 ∧
        x' = { x₁ with quorum := x'.quorum } ∧ (H.l.task.slots = 0 → x' = x₁) ∧ (H.l.task.slots ≠ 0 → QuorumIs x'.quorum.val H.l.task.afterCommit) ∧
        ShortLine x'.line ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ ∃ y, v.1 = Last.done y ∧ HeadFrame H v.2 spread y) := by
  obtain ⟨fs, hfs, c, hc1, hc2⟩ := spec_imp_exists (MoulinMajorityFull.Packed.commit_committed_spec hx.group)
  replace hc2 : ∀ n kept, FieldIs H.l.task n kept c (.echo (nameOf .Committed) H.l.task.partyList (holders H.l.task true)) := fun n kept => by
    have := hc2 n kept
    split at this
    · rename_i z; rwa [holders, if_pos rfl, signers_of_zero z]
    · rwa [targetParties_signers] at this
  unfold Link.commit
  simp only [close_eq hx hb, bind_tc_ok, Aeneas.Std.uncurry_apply_pair, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    show (committedLink x).quorum = x.quorum from rfl, hfs, guard.hold, Std.lift, Array.to_slice, alloc.slice.Slice.into_vec]
  have e : StateT.run (Here.sendHead b echo lists spread Step.commit) H =
      StateT.run (Here.sendHead b echo lists spread Step.commit) H >>= pure := (bind_pure _).symm
  rw [e]
  have hF' := hF fs (alloc.vec.Vec.from [alloc.vec.Vec.new U8] (by simp; scalar_tac)) hfs rfl
  refine meets_bind (k := commitAfter x) (send_kept_spec' ok (committedLink_is hx hb) hn ht hnp hs hF'.toC hok.weak (hfit fs hfs)
    (htf fs hfs) hshort) ?_ ?_
  · rintro t L₁ ⟨v, H'⟩ ⟨hL, hsl, ld, y, rfl, hv, hout, hfr, htp, hkept, -, hfl⟩
    have htags : L₁.committed_tags ld x.digest = .ok true :=
      commit_tags_pass ok hx hb hn ht hnp hs ((Finset.mem_sort _).2 hold) hc1 hc2 hF' hok (htf fs hfs) hL
        (hout.plain (by rw [hkept.fields]; exact hF'.fields.choose_spec)) hfr htp hkept.fields
    have hfl' : L₁.round.val + H'.l.start = H'.l.n + 1 := by
      have := hx.round_eq hl
      rw [hfl, hfr.start, hfr.next, hfr.n]
      show x.round.val + 1 + _ = _
      omega
    have hcr : QuorumIs L₁.quorum.val H.l.task := hfr.t ▸ hL.group
    by_cases z : H.l.task.slots = 0
    · have nk : L₁.quorum.val.kind ≠ .Packed := fun e => kindOf_packed.1 (hcr.kind ▸ e) z
      refine meets_pure (t := .Ok ()) (L' := L₁) ?_ rfl
        ⟨rfl, L₁, hL, hfl', rfl, fun _ => rfl, fun h => absurd z h, hsl, hkept.passed, hkept.keys, y, hv, hfr⟩
      cases e : L₁.quorum.val.kind <;> simp_all [commitAfter, core.result.Result.Insts.CoreOpsTry.branch,
        task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant]
    · obtain ⟨c', e', hc'⟩ := spec_imp_exists (MoulinMajorityFull.Packed.commit_kept_spec hcr z)
      refine meets_pure (t := .Ok ()) (L' := { L₁ with quorum := ⟨c'⟩ }) ?_ rfl
        ⟨rfl, L₁, hL, hfl', rfl, fun h => absurd h z, fun _ => hc', hsl, hkept.passed, hkept.keys, y, hv, hfr⟩
      simp [commitAfter, core.result.Result.Insts.CoreOpsTry.branch, htags, hcr.kind, kindOf_packed.2 z, e', alloc.sync.Arc.new,
        task.Kind.Insts.CoreCmpPartialEqKind.eq]
  · intro t L₁ h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    exact ⟨.Err e, by simp [commitAfter, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], (endKind_err_cast e h).1 hk⟩

theorem Link.commit_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hl : s ≠ .committed)
    (hk : H.l.task.slots = 0)
    (hb : H.bare = false) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hold : H.l.party ∈ H.l.task.parties) (hshort : ShortLine x.line)
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool}
    (hF : ∀ fs dt, empty .Committed = .ok fs → dt.val = [alloc.vec.Vec.new U8] →
      Round X.toTables fs dt H b echo lists spread .commit)
    (hok : RoundOk H .committed b echo lists spread .commit)
    (hfit : ∀ fs, empty .Committed = .ok fs → FormFits fs H .commit)
    (htf : ∀ fs, empty .Committed = .ok fs → TradeFits fs H .committed .commit) :
    Meets X.toTables (·.line) endKind (x.commit) (StateT.run (Here.sendHead b echo lists spread .commit) H) x.line
      (fun t x' v => t = .Ok () ∧ LinkIs x' v.2 .committed ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧
        ∃ y, v.1 = Last.done y ∧ HeadFrame H v.2 spread y) := by
  have nk : x.quorum.val.kind ≠ .Packed := fun e => kindOf_packed.1 (hx.group.kind ▸ e) hk
  have e : committed x.quorum.val = empty .Committed := by
    unfold committed
    cases e : x.quorum.val.kind <;> simp_all [task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant]
  refine meets_weaken (commit_any_spec ok hx hl hb hn ht hnp hs (signers_of_zero hk ▸ hold) hshort (e ▸ hF) hok (e ▸ hfit)
    (e ▸ htf)) (fun _ _ h => h) ?_
  rintro t x' v ⟨a, x₁, h1, -, -, h2, -, r⟩
  exact ⟨a, h2 hk ▸ h1, r⟩

theorem Link.commit_last_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : H.bare = false)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) {b : Message G} {echo : Finset (Party G)} {lists spread : Bool}
    (hF : ∀ fs dt, committed x.quorum.val = .ok fs → dt.val = [alloc.vec.Vec.new U8] →
      Round X.toTables fs dt H b echo lists spread .commit)
    (hfit : ∀ fs, committed x.quorum.val = .ok fs → FormFits fs H .commit) :
    x.commit_last ⦃ r => r.2 = committedLink x ∧ ∃ m, r.1 = .Ok m ∧ Yields X.toTables ((H.staged .commit).message b) (Rust.bytes m.val) ⦄ := by
  obtain ⟨fs, hfs, -⟩ := spec_imp_exists (MoulinMajorityFull.Packed.commit_committed_spec hx.group)
  unfold Link.commit_last
  simp only [close_eq hx hb, bind_tc_ok, Aeneas.Std.uncurry_apply_pair, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    show (committedLink x).quorum = x.quorum from rfl, hfs, Std.lift, Array.to_slice, alloc.slice.Slice.into_vec]
  exact spec_bind (Link.last_spec ok (committedLink_is hx hb) ht hnp hs (hF fs _ hfs rfl) (hfit fs hfs)) fun m hm =>
    (spec_ok _).2 ⟨rfl, m, rfl, hm⟩

omit X in
theorem LinkIs.passed {x : link.Link} {H H' : Here G} (hx : LinkIs x H .committed) (hk : H.l.task.slots ≠ 0)
    (hfl : x.round.val + H.l.start = H.l.n + 1) (hn : H.l.n = H'.l.n + 1) (hold : H.l.party ∈ H.l.task.signers) (ht : H.l.task.Ok)
    {c : alloc.sync.Arc quorum.Quorum} (hc : QuorumIs c.val H.l.task.afterCommit) (e : H'.l.task = H.l.task.afterCommit) (seat : H'.l.party = H.l.party)
    (start : H'.l.start = H.l.start) (rid : H'.l.sid = H.l.sid) (dg : H'.l.digest = H.l.digest) (keys : H'.keys = H.keys)
    (bare : H'.bare = H.bare) : LinkIs { x with quorum := c } H' .committed := by
  have news : H.l.task.afterCommit.receiverList = [] := by
    obtain ⟨S, key, K, k, w, e⟩ := Task.packed hk
    rw [e]; simp [Task.afterCommit, Task.receiverList, Task.receivers]
  have sp : ∀ p j, partyOfPlace H'.l.task p = some j ↔ p < H.l.task.signers.card ∧ partyOfPlace H.l.task p = some j := fun p j => by
    rw [e, partyOfPlace, partyOfPlace, news, MoulinMajorityFull.Packed.after_olds hk, news_nil_of_packed hk, List.append_nil, List.append_nil, List.getElem?_take]
    split <;> simp [*]
  obtain ⟨hp, hps⟩ := place_of hx
  refine ⟨e ▸ hc, (sp _ _).2 ⟨(signers_parties ht hp).2 (hps ▸ (Finset.mem_sort _).2 hold), seat ▸ hx.place⟩, fun b p j a n k => ?_,
    fun _ => rid ▸ hx.sid (by omega), fun _ => dg ▸ hx.digest (by omega), .inr ⟨rfl, by show x.round.val + _ = _; omega⟩,
    fun h => absurd rfl h, hx.erased, nofun, nofun, by rw [show _ = _ from hx.mode, modeOf, modeOf, bare], nofun⟩
  rw [keys] at k ⊢
  exact hx.keys (bare ▸ b) p j ((sp p j).1 a).2 (seat ▸ n) k
end Refine.MoulinMajorityFull
