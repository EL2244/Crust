import Refine.MoulinMajorityFull.Proof.BatchCheckedFields
import Refine.MoulinMajorityFull.Proof.BatchCheckedTail
import Refine.MoulinMajorityFull.Proof.CheckExchange
open Common Rust
open moulin_majority_full.link.Link.Insts moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def checkedPre {γ : Type} (link1 : link.Link) (task1 : task.Task) (nonce : alloc.vec.Vec U8) (seeds : secret.Secret (alloc.vec.Vec U8))
    (Kc : link.Link → Result (core.result.Result γ End × link.Link)) : Result (core.result.Result γ End × link.Link) := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes)
      seeds
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref nonce
  let c ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let i ← quorum.Quorum.number c link1.place
  let hashes ← batch.seed_hashes s s1 i
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 2#usize
  let data1 ← alloc.vec.Vec.push data nonce
  let data2 ← alloc.vec.Vec.push data1 hashes
  let i1 ← Std.lift (UScalar.cast .Usize task1.attempts)
  let v1 ← batch.first task1.kind i1
  let (r, link2) ← link.Link.open link1 task1 v1 data2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let link3 ← link.Link.key_run link2
    let link4 ← link.Link.may_disclose link3 seeds
    Kc link4
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        γ (core.convert.FromSame End) residual
    ok (r1, link2)

def checkedRest (task1 : task.Task) («class» : Params) (link4 : link.Link) :
    Result (core.result.Result batch.Outputs End × link.Link) := do
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Packed
  if b
  then
    let i2 ← Std.lift (UScalar.cast .Usize task1.attempts)
    packed.prepare.prepare_packed Moulin_majority_fullBatchPreparing
      fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages link4 i2 «class» none
      none
  else
    let i2 ← Std.lift (UScalar.cast .Usize task1.attempts)
    let (r1, link5) ←
      batch.early Moulin_majority_fullBatchPreparing link4 i2 «class» none
        none
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (program1, points1, outputs) := val
      let (r2, link6) ← engine.check.run link5 program1 points1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok outputs, link6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            batch.Outputs (core.convert.FromSame End) residual
        ok (r3, link6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          batch.Outputs (core.convert.FromSame End) residual
      ok (r2, link5)
theorem checked_eq (L : link.Link) (task1 : task.Task) (c : Params) (nonce seeds) :
    batch.checked L task1 c nonce seeds = checkedPre L task1 nonce seeds (checkedRest task1 c) := rfl

structure Opened (H H1 : Here G) : Prop where
  (t : H1.l.task = H.l.task) (party : H1.l.party = H.l.party) (bare : H1.bare = false) (keys : H1.keys = H.keys) (seeds : H1.seeds = H.seeds)
  (start : EarlyStart H1)
  (named : ∀ j ∈ (H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party, H1.streams j = some (arcOf H1 j H1.l.party j, arcOf H1 j j H1.l.party))

theorem checkedPre_meets {H : Here G} {L : link.Link} {task : moulin_majority_full.task.Task}
    {nonce : alloc.vec.Vec U8} {seeds : secret.Secret (alloc.vec.Vec U8)}
    (hL : LinkIs L H .early) (hn : H.l.n = 0) (hbare : H.bare = false)
    (hseeds : bytes seeds.val = H.seeds.flatten) (h64 : ∀ y ∈ H.seeds, y.length = 64) (hsl : H.seeds.length < 2 ^ 16)
    (hG : G.Ok) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) {S : Finset (Party G)} {key : KeyInfo} {z : Size}
    (ht : H.l.task = .batch S key z) (hkind : task.kind = kindOf H.l.task) (htask : task.attempts.val = H.l.task.attempts) (hK : H.l.task.attempts ≤ 32)
    (hfits : LinkFits H.l.task) (hkeys : ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64)
    (htr : H.l.attempts = 0) (hstart : H.l.start = 0) (hsmall : Small H.l.task) (hn0 : H.l.task.attempts ≠ 0)
    (hnonce : bytes nonce.val = H.l.nonce) (hnl : nonce.val.length = 64)
    (hslen : H.l.party ∈ H.l.task.rounders → H.seeds.length = H.l.task.candidates)
    (hseats : 35 * (allParties H.l.task).length ≤ Usize.max) (htotal : 8 * (64 + 192 * H.l.task.candidates) ≤ Usize.max)
    (hshort : ShortLine L.line) (hat : H.l.runBelow.isLeft)
    (hrk : ∀ (p : ℕ) (j : Party G), partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes L.run_keys.val) = H.runs j)
    (hsize : 8 * (64 * (H.l.task.partyList ++ H.l.task.receiverList).length) + 64 ≤ Usize.max)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hpast0 : H.past = []) (hw : System.Platform.numBits = 64)
    (hkeysOld : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hshowLen : H.seeds.flatten.length + 64 * (H.l.task.partners H.l.party).length ≤ Usize.max)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    {β γ : Type} {f : PreCommit G β} {R : core.result.Result γ End → link.Link → Last β × Here G → Prop}
    {Kc : link.Link → Result (core.result.Result γ End × link.Link)}
    (hk : ∀ x H1, LinkRel .shows x H1 → Opened H H1 → Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (Kc x)
      ((earlyP (partyRole X.K) f).run H1) x.line R) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (checkedPre L task nonce seeds Kc)
      ((early X.K (.send {} fun _ _ => f)).run H) L.line R := by
  unfold checkedPre
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hp : L.place.val < (allParties H.l.task).length := by
    have := hL.place
    simp only [partyOfPlace, List.getElem?_eq_some_iff] at this
    obtain ⟨h, -⟩ := this; simpa [allParties] using h
  have hseat : (allParties H.l.task)[L.place.val] = H.l.party := by
    have := hL.place
    simp only [partyOfPlace, List.getElem?_eq_some_iff] at this
    obtain ⟨_, e⟩ := this; simpa [allParties] using e
  refine Check.meets_step (quorum_number_spec hG htOk hnp hL.group L.place hp) fun u hu => ?_
  rw [hseat] at hu
  refine Check.meets_step (seed_hashes_spec _ _ u H.seeds (by simpa [alloc.vec.Vec.deref] using hseeds) h64 hsl) fun hashes hh => ?_
  simp only [alloc.vec.Vec.with_capacity]
  refine Check.meets_step (alloc.vec.Vec.push_spec _ nonce (by simp [alloc.vec.Vec.new]; scalar_tac)) fun d1 e1 => ?_
  refine Check.meets_step (alloc.vec.Vec.push_spec d1 hashes (by rw [e1]; simp [alloc.vec.Vec.new]; scalar_tac)) fun d2 e2 => ?_
  simp only [Std.lift, bind_tc_ok]
  have htt : (UScalar.cast UScalarTy.Usize task.attempts).val = H.l.task.attempts := by
    rw [← htask]; scalar_tac
  refine Check.meets_step (hkind ▸ first_spec H.l.task _ htt hK) fun fs hfs => ?_
  have hfl0 : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    rw [ht]; exact batch_rounds_zero S key z
  have hnew : H.l.task.receivers = ∅ := by rw [ht]; rfl
  have hdt : d2.val = [nonce, hashes] := by rw [e2, e1]; rfl
  have hnd : bytes nonce.deref.val = H.l.nonce := by simpa [alloc.vec.Vec.deref] using hnonce
  have hhash : H.l.party ∈ H.l.task.rounders → bytes hashes.val = seedHashes H.seeds H.l.nonce (H.l.task.number H.l.party) := by
    intro _; rw [hh, hnd, hu]
  have hhl : H.l.party ∈ H.l.task.rounders → hashes.val.length = 192 * H.l.task.candidates := by
    intro hr
    have := congrArg List.length hh
    simp only [bytes, List.length_map] at this
    rw [this, seedHashes_length, hslen hr]
  unfold early
  refine first_meets hG hL hn hbare htr (fun f hf a => by rw [hfl0] at hf; simp at hf; rcases hf with rfl | rfl <;> simp [Field.sources, Field.targets])
    htOk hnp hsmall task (s := {}) (first_round hn htr hfl0 hfs hdt hnonce hnl hhash hhl)
    (first_roundOk hn htr hfl0) (first_formFits hn htr hfl0 hfs hnew hseats htotal)
    (first_tradeFits hn htr hfl0 hfs hnew (by simpa [allParties] using List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) hp)) hsize hshows) hshort (fun _ => hrk) hstart
    (by simp only [Here.staged, Link.fields, htr, hn, if_true]; rw [hfl0]; rfl) hrid ?_ ?_
  · intro ld x' y H' hx' hsl hfr hout hkept hps harcs
    change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ld) >>= _) _ _ _
    refine Check.meets_step (m := core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ld)) (Q := fun v => v = .Continue ld) (by simp [core.result.Result.Insts.CoreOpsTry.branch]) fun cf hcf => ?_
    subst hcf
    have hn' : H'.l.n ≠ 0 := by rw [hfr.next]; omega
    refine Check.meets_step (link.Link.key_run_spec (hfr.t ▸ hfits) hx' (by decide) hn'
      (fun _ => by rw [hfr.keys, hfr.t, hfr.party]; exact hkeys)) fun x3 hk3 => ?_
    have hx3' := linkIs_tailOf y hps (hk3.2.2.2 (by rw [hfr.bare, hbare]; decide))
    have hkind : x3.quorum.val.kind = .Batch ∨ x3.quorum.val.kind = .Packed := by
      rw [hx3'.group.kind]; simp only [tailOf, hfr.t, ht, kindOf]; split <;> simp
    refine Check.meets_step (link.Link.may_show_spec hx3' (by simp only [tailOf]; rw [hfr.t]; exact hn0) (by simp only [tailOf]; rw [hkept.at']; exact hat)
      (by simp [tailOf, hfr.next, hfr.n, hn]) (by simp only [tailOf]; rw [hfr.start, hstart]) hkind seeds
      (by simp [tailOf, hfr.seeds, hseeds])) fun x4 hk4 => ?_
    have eT : (tailOf H' y []).l.task = H.l.task := by simp only [tailOf]; exact hfr.t
    have eS : (tailOf H' y []).l.party = H.l.party := by simp only [tailOf]; exact hfr.party
    have hrel4 : LinkRel .shows x4 (tailOf H' y []) :=
      ⟨hk4.2, by simp only [tailOf]; rw [hfr.next]; omega, by simp only [tailOf]; rw [hfr.bare, hbare],
        by rw [hk4.1, hk3.1]; exact hsl⟩
    have htailkeys0 : (tailOf H' y []).keys = H.keys := by
      simp only [tailOf]; rw [keyedKeys_nil H' y.x hps, hfr.keys]
    have hrT : ∀ j ∈ (tailOf H' y []).l.task.partners (tailOf H' y []).l.party, ((tailOf H' y []).runs j).length = 64 := by
      intro j hj
      simp only [tailOf]; rw [keyedKeys_nil H' y.x hps, keyedRuns_eq]; unfold keyRuns
      rw [if_pos (by simpa [tailOf] using hj)]; simp [Stream.read]
    have hshowT : ((tailOf H' y []).seeds.flatten ++ ((tailOf H' y []).l.task.partners (tailOf H' y []).l.party).flatMap
        (tailOf H' y []).runs).length ≤ Usize.max := by
      have hlenT : (((tailOf H' y []).l.task.partners (tailOf H' y []).l.party).flatMap (tailOf H' y []).runs).length =
          64 * ((tailOf H' y []).l.task.partners (tailOf H' y []).l.party).length := by
        rw [List.length_flatMap, List.map_congr_left (g := fun _ => 64) (fun j hj => hrT j hj)]
        simp [mul_comm]
      have hpT : ((tailOf H' y []).l.task.partners (tailOf H' y []).l.party) = H.l.task.partners H.l.party := by rw [eT, eS]
      rw [List.length_append, hlenT, hpT]; simp only [tailOf]; rw [hfr.seeds]; exact hshowLen
    have hE0 : EarlyStart (tailOf H' y []) :=
      ⟨by simp only [tailOf]; rw [hfr.next, hfr.n, hn],
       by simp only [tailOf, List.length_cons]; rw [hfr.past, hpast0]; rfl,
       by simp only [tailOf]; rw [hfr.start, hstart],
       by simp only [tailOf]; rw [hfr.attempts, htr],
       by rw [eT]; exact hfits, harcs, fun _ f hf => showArcs_tailOf hG H' y f hf, hrT, hshowT,
       fun hr => rounderStart_tailOf hG H' y harcs hr (by rw [eT]; exact hK)
         ⟨by simp only [tailOf]; rw [hfr.seeds, hslen (by rwa [eT, eS] at hr), hfr.t],
          fun s hs => h64 s (by simpa [tailOf, hfr.seeds] using hs)⟩ (by rw [eT]; exact htOk) hrT,
       fun _ j hj => by rw [htailkeys0]; exact hkeysOld j (by rwa [eT, eS] at hj),
       fun b => dealKeys_of_named (by rw [eT]; exact htOk) (named_tailOf H' y) b, hw⟩
    have := hk x4 _ hrel4 ⟨eT, eS, by simp only [tailOf]; rw [hfr.bare, hbare], htailkeys0, by simp only [tailOf]; exact hfr.seeds,
      hE0, named_tailOf H' y⟩
    rw [hk4.1, hk3.1] at this
    exact this
  · intro e L'
    simp [Check.branch_err, Check.residual_err]
end Refine.MoulinMajorityFull.Batch
