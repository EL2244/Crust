import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkK1Front
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.ReshareSeam
import Refine.MoulinMajorityFull.Proof.StartSetup
import Refine.MoulinMajorityFull.Proof.SteerBase
import Refine.MoulinMajorityFull.Proof.Task
import Rust.MoulinMajorityFull.Funs.Batch
open Common _root_.Rust MoulinMajority
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.key_share moulin_majority_full.link moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def setupPre {γ : Type} (link1 : link.Link) (task1 : task.Task) (record1 : KeyShare)
    (Kc : Params → alloc.vec.Vec U8 → secret.Secret (alloc.vec.Vec U8) → link.Link →
      Result (core.result.Result γ End × link.Link)) : Result (core.result.Result γ End × link.Link) := do
  let (a, _) ←
    core.mem.take (alloc.sync.Arc.Insts.CoreDefaultDefault
      (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes)))
      record1.keys
  core.mem.drop a
  let i ← Committee.params record1.committee
  let o ← named i
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, l) ← link.line.Line.fresh link1.line hash.FOR_BATCH
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (nonce, val2) ← prep.nonce val1
      let c ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
      let i1 ← Aeneas.Std.lift (UScalar.cast .Usize task1.attempts)
      let i2 ← audit.seeds_of c link1.place i1
      let i3 ← link.RUN_KEY * i2
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
      let seeds ←
        secret.Secret.new (Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes)
          seeds
      let (s, deref_mut_back1) ← Aeneas.Std.lift (alloc.vec.Vec.deref_mut v1)
      let (val3, s1) ← hash.Stream.fill val2 s
      core.mem.drop val3
      let v2 := deref_mut_back1 s1
      let seeds1 := deref_mut_back v2
      Kc val nonce seeds1 { link1 with line := l }
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          γ (core.convert.FromSame End) residual
      ok (r2, { link1 with line := l })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        γ (core.convert.FromSame End) residual
    ok (r1, link1)

def afterChecked (record1 : KeyShare) (val : Params) (r2 : core.result.Result batch.Outputs End) (link2 : link.Link) :
    Result (core.result.Result batch.Prepared End × link.Link) := do
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val4 =>
    let c1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link2.quorum
    let b ← quorum.Quorum.is_helper c1 link2.place
    if b
    then
      core.mem.drop ()
      let (r3, link3) ← Link.commit_last link2
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val5 =>
        ok (core.result.Result.Ok (batch.Prepared.Helped val5), link3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            batch.Prepared (core.convert.FromSame End) residual
        ok (r4, link3)
    else
      let (r3, link3) ← Link.commit link2
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r4, link4) ←
          batch.load Link.Insts.Moulin_majority_fullOpenOpener link3 record1.key val
            record1.share record1.share_q val4
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val5 =>
          let b1 ← link.Link.base link4
          ok (core.result.Result.Ok (batch.Prepared.Ready
            { base := b1, key_share := record1.name, attempts := val5 }), link4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              batch.Prepared (core.convert.FromSame End) residual
          ok (r5, link4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            batch.Prepared (core.convert.FromSame End) residual
        ok (r4, link3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        batch.Prepared (core.convert.FromSame End) residual
    ok (r3, link2)

theorem prepare_on_eq (link1 : link.Link) (task1 : task.Task) (record1 : KeyShare) :
    batch.prepare_on link1 task1 record1 = setupPre link1 task1 record1 (fun val nonce seeds1 x' => do
      let (r2, link2) ← batch.checked x' task1 val nonce seeds1
      afterChecked record1 val r2 link2) := by
  rfl

def NoTargets (H : Here G) : Prop := ∀ f ∈ H.l.fields, H.l.party ∈ f.senders H.l.task → f.targets H.l.task H.l.party = []

omit X in
theorem read_flatten (s : MoulinMajority.Stream) (a m : ℕ) :
    ((List.range m).map fun c => s.read (a + 64 + 64 * c) 64).flatten = s.read (a + 64) (64 * m) := by
  induction m with
  | zero => simp [Stream.read]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    simp only [Stream.read, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    congr 1

omit X in
theorem setupH_batch (K : Kem) (d : Duty G) (H : Here G) (u u2 : MoulinMajority.Stream) (htr : H.l.task.attempts ≠ 0) (hnt : NoTargets H) :
    setupH K d H u u2 = setupState d H (u, 0, []) := by
  have htg : (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro f hf
    exact hnt f (List.mem_filter.1 hf).1 (by simpa using (List.mem_filter.1 hf).2)
  simp [setupH, setupState, htg, htr]

omit X in
theorem nonce_reads (s : hash.Stream) (g : MoulinMajority.Stream) (h : ReadsAt s g 0) :
    prep.nonce s ⦃ r => bytes r.1.val = g.read 0 64 ∧ r.1.val.length = 64 ∧ ReadsAt r.2 g 64 ⦄ := by
  unfold prep.nonce
  refine spec_bind (h.bytes 64#usize (by simp)) fun r hr => ?_
  obtain ⟨a, s'⟩ := r
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Code.to_vec_spec _) fun v hv => ?_
  simp only [spec_ok]
  refine ⟨?_, ?_, by simpa using hr.2⟩
  · rw [hv, Code.to_slice_val]; exact hr.1
  · rw [hv, Code.to_slice_val]; simp

theorem setupPre_ok {γ : Type} (x : link.Link) (task1 : task.Task) (record1 : KeyShare) {c : Params} {n : Usize}
    (en : Committee.params record1.committee = ok n) (eo : named n = ok (some c)) {L1 : link.line.Line} {y : Bytes}
    (hhost : x.line.host.isSome) (hfr : Line.fresh x.line 2 = (some (.fresh (some y)), L1))
    {R₀ : ℕ} {no : ℕ → ℕ} (hR : Audit.Rounders x.quorum.val R₀ no) {t : MoulinMajority.Task G} (hkind : x.quorum.val.kind = kindOf t)
    (htt : task1.attempts.val = t.attempts) (ht : task1.attempts.val ≤ 32)
    (Kc : Params → alloc.vec.Vec U8 → secret.Secret (alloc.vec.Vec U8) → link.Link →
      Result (core.result.Result γ End × link.Link)) :
    ∃ nonce seeds, (∀ z, Kc c nonce seeds { x with line := L1 } = ok z → setupPre x task1 record1 Kc = ok z) ∧
      bytes nonce.val = (X.toTables.source y).read 0 64 ∧ nonce.val.length = 64 ∧
      bytes seeds.val = (X.toTables.source y).read 64 (64 * (if x.place.val < R₀ then t.candidates else 0)) := by
  obtain ⟨⟨nonce, s1⟩, en1, hn1, hl1, hs1⟩ := spec_imp_exists (nonce_reads _ _ (source_reads (X := X) y))
  have hcast : (UScalar.cast .Usize task1.attempts).val = task1.attempts.val := by
    have hb : task1.attempts.val < 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits] at *; exact Nat.mod_eq_of_lt (by simpa using hb)
  obtain ⟨cnt, ec, hc⟩ := spec_imp_exists (Audit.seeds_of_spec hR hkind x.place (UScalar.cast .Usize task1.attempts)
    (hcast.trans htt) (htt ▸ ht))
  have hc64 : t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split <;> omega
  have hcnt : cnt.val ≤ 64 := by rw [hc]; split <;> omega
  obtain ⟨m, em, hm⟩ := spec_imp_exists (show link.RUN_KEY * cnt ⦃ m => m.val = 64 * cnt.val ⦄ by
    unfold link.RUN_KEY; step*)
  obtain ⟨v, ev, hv, hvl⟩ := spec_imp_exists (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 m rfl)
  obtain ⟨⟨s2, w⟩, ef, hw, -⟩ := spec_imp_exists (hs1.fill (alloc.vec.Vec.deref_mut v).1 (by
    rw [show ((alloc.vec.Vec.deref_mut v).1).val = v.val from rfl, hv]; simp [hm]; omega))
  refine ⟨nonce, (alloc.vec.Vec.deref_mut v).2 w, ?_, hn1, hl1, ?_⟩
  · intro z hz
    have hs1f : link.line.Line.fresh x.line hash.FOR_BATCH ⦃ r => r.1 = .Ok (hash.opened 136#usize (X.calls.g (label "source") y)) ∧
        r.2 = L1 ⦄ := by
      rw [line_fresh_ok (X := X) (pu := hash.FOR_BATCH) x.line L1 y hhost (by rw [for_batch]; exact hfr)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    have hs : setupPre x task1 record1 Kc ⦃ r => r = z ⦄ := by
      unfold setupPre
      simp only [core.mem.take, core.mem.drop, bind_tc_ok, en, eo, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, alloc.sync.Arc.Insts.CoreDefaultDefault.default,
        secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
      step with hs1f as ⟨r, l1, hr, hl1e⟩
      subst hr hl1e
      simp only [bind_tc_ok]
      step with (show prep.nonce (hash.opened 136#usize (X.calls.g (label "source") y)) ⦃ r => r = (nonce, s1) ⦄ by
        rw [en1]; exact (spec_ok _).2 rfl) as ⟨p1, p2, hp⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
        show Std.lift (UScalar.cast .Usize task1.attempts) = ok (UScalar.cast .Usize task1.attempts) from rfl,
        ec, em, ev, secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      simp only at ef
      rcases hdm : alloc.vec.Vec.deref_mut v with ⟨sl, back⟩
      simp only [hdm] at ef hz
      step with (show Std.lift (alloc.vec.Vec.deref_mut v) ⦃ r => r = (sl, back) ⦄ by
        rw [Std.lift, hdm]; exact (spec_ok _).2 rfl) as ⟨a1, a2, ha⟩
      simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      step with (show p2.fill a1 ⦃ r => r = (s2, w) ⦄ by
        rw [ef]; exact (spec_ok _).2 rfl) as ⟨q1, q2, hq⟩
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      rw [hz]
      exact (spec_ok _).2 rfl
    obtain ⟨r, er, rfl⟩ := spec_imp_exists hs
    exact er
  · have hlen : ((alloc.vec.Vec.deref_mut v).1).val.length =
        64 * (if x.place.val < R₀ then t.candidates else 0) := by
      rw [show ((alloc.vec.Vec.deref_mut v).1).val = v.val from rfl, hv]; simp [hm, hc]
    simp only at hw
    rw [hlen] at hw
    show bytes ((alloc.vec.Vec.deref_mut v).2 w).val = _
    rw [show ((alloc.vec.Vec.deref_mut v).2 w).val = w.val from rfl]
    exact hw

theorem setupPre_err {γ : Type} (x : link.Link) (task1 : task.Task) (record1 : KeyShare) {c : Params} {n : Usize}
    (en : Committee.params record1.committee = ok n) (eo : named n = ok (some c)) {L1 : link.line.Line}
    {a0 : Option Answer} (hhost : x.line.host.isSome) (hfr : Line.fresh x.line 2 = (a0, L1))
    (ha : ∀ y, a0 ≠ some (.fresh (some y)))
    (Kc : Params → alloc.vec.Vec U8 → secret.Secret (alloc.vec.Vec U8) → link.Link →
      Result (core.result.Result γ End × link.Link)) :
    setupPre x task1 record1 Kc = ok (.Err .Source, { x with line := L1 }) := by
  have hs1f : link.line.Line.fresh x.line hash.FOR_BATCH ⦃ r => r.1 = .Err .Source ∧ r.2 = L1 ⦄ := by
    rw [line_fresh_err (X := X) (pu := hash.FOR_BATCH) x.line L1 a0 hhost (by rw [for_batch]; exact hfr) ha]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have hs : setupPre x task1 record1 Kc ⦃ r => r = (.Err .Source, { x with line := L1 }) ⦄ := by
    unfold setupPre
    simp only [core.mem.take, core.mem.drop, bind_tc_ok, en, eo, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, alloc.sync.Arc.Insts.CoreDefaultDefault.default,
      secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step with hs1f as ⟨r, l1, hr, hl1e⟩
    subst hr hl1e
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨r, er, rfl⟩ := spec_imp_exists hs
  exact er

end Refine.MoulinMajorityFull.Batch
