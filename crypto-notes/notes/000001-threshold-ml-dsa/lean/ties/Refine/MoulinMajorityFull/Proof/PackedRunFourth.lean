import Refine.MoulinMajorityFull.Proof.AuditLink
import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedRunNext
import Refine.MoulinMajorityFull.Proof.PackedRunOpenBase
import Refine.MoulinMajorityFull.Proof.PackedRunSend
import Refine.MoulinMajorityFull.Proof.PackedRunStages
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.packed.prepare moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

def fourth {P : Type} (I : batch.Preparing P) (party1 : P) (flow : packed.prepare.Flow) (cls : params.Params) (hub1 : Option batch.CoordinatorPart)
    (drawn : audit.Drawn) (sums1 : alloc.vec.Vec (Std.Array program.Masked 3#usize)) (m : program.Masked) (p : packed.program.Packed)
    (v3 : alloc.vec.Vec field.Fq) : Result (core.result.Result (audit.Drawn × alloc.vec.Vec (Std.Array program.Masked 3#usize) ×
      program.Wires) End × P × packed.prepare.Flow) := do
  let fields3 ← audit.Drawn.fields drawn
  let values ← dealt.Points.Insts.CoreDefaultDefault.default
  let v4 ← secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) flow.cx
  let s3 := alloc.vec.Vec.deref v4
  let v5 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s3
  let s4 ← secret.Secret.new (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
  let v6 ← secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes) flow.mq
  let s5 := alloc.vec.Vec.deref v6
  let v7 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s5
  let s6 ← secret.Secret.new (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes) v7
  let o1 ← I.openOpenerInst.prepRunningInst.link party1
  let keeper ← signer_link flow.ground.shape o1
  let data4 ← batch.entries_of keeper drawn cls
      { values with kept := s4, kept_q := s6 }
  let (r1, party2, p5) ← exchange_packed
      I.openOpenerInst.prepRunningInst party1
      p flow.ground true fields3 data4 false
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (landed1, first1) := val1
    massert (first1 = 1#usize)
    match hub1 with
    | none =>
      ok (core.result.Result.Ok (drawn, sums1, m.values), party2,
        { flow with packed := p5, dy := v3 })
    | some hub2 =>
      let s7 := alloc.vec.Vec.deref v3
      let (r2, party3) ← I.audit party2 drawn flow.on hub2.first s7 landed1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (drawn, sums1, m.values), party3,
          { flow with packed := p5, dy := v3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (audit.Drawn × (alloc.vec.Vec (Std.Array program.Masked 3#usize)) ×
            program.Wires) (core.convert.FromSame End) residual
        ok (r3, party3, { flow with packed := p5, dy := v3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (audit.Drawn × (alloc.vec.Vec (Std.Array program.Masked 3#usize)) ×
        program.Wires) (core.convert.FromSame End) residual
    ok (r2, party2, { flow with packed := p5, dy := v3 })

omit X in
theorem thin_of {t : MoulinMajority.Task G} {n kept c} {f : MoulinMajority.Field G} (h : FieldIs t n kept c f)
    (hf : (∃ s, f = .octets s) ∨ (∃ s x, f = .toCoordinator s x ∧ x.length ≤ 4) ∨ ∃ w a b, f = .echo w a b) :
    c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4 := by
  rcases hf with ⟨s, rfl⟩ | ⟨s, x, rfl, l⟩ | ⟨w, a, b, rfl⟩
  · obtain ⟨-, -, -, ⟨_, e, -⟩, _, e', -⟩ := h; rw [e, e']; simp
  · obtain ⟨-, -, -, e, e'⟩ := h; rw [e', e.length_eq]; exact ⟨l, l⟩
  · obtain ⟨-, -, -, -, e, e', -⟩ := h; rw [e.length_eq, e'.length_eq]; simp
omit X in
theorem thin_all {t : MoulinMajority.Task G} {n kept} {cs : List wire.Field} {fs : List (MoulinMajority.Field G)} (h : List.Forall₂ (FieldIs t n kept) cs fs)
    (hf : ∀ f ∈ fs, (∃ s, f = .octets s) ∨ (∃ s x, f = .toCoordinator s x ∧ x.length ≤ 4) ∨ ∃ w a b, f = .echo w a b) :
    ∀ c ∈ cs, c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4 := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons a _ ih =>
    intro c m
    rcases List.mem_cons.1 m with rfl | m
    exacts [thin_of a (hf _ (by simp)), ih (fun f m => hf f (by simp [m])) c m]
omit X in
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (h' : m ⦃ Q ⦄) : m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨x, e, p⟩ := spec_imp_exists h
  rw [e] at h' ⊢; exact (spec_ok _).2 ⟨p, (spec_ok _).1 h'⟩
omit X in
theorem fields_to {d : audit.Drawn} {t : MoulinMajority.Task G} {A rows} (hd : Audit.DrawnIs d t A rows) : d.fields ⦃ fs => ∀ c ∈ fs.val, c.to ≠ .Signers ⦄ := by
  have l : d.audited.val.length = t.audits := by simpa [hd.card] using congrArg List.length hd.audited
  have := hd.most
  unfold audit.Drawn.fields link.RUN_KEY audit.ROWS
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨s, hs⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun y hy => ?_
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨c', hc⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ c' (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun f1 e1 => ?_
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  step as ⟨s', hs'⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s' fun _ _ => rfl) fun y' hy' => ?_
  step as ⟨e, g1, g2, g3, g4, g5, g6, g7⟩
  have room : f1.val.length < Usize.max := by simp [e1, alloc.vec.Vec.with_capacity]; scalar_tac
  split
  · step as ⟨e', he⟩
    refine spec_mono (alloc.vec.Vec.push_spec _ e' room) fun f2 e2 => ?_
    simp [e2, e1, he, hc, h7, routeTo, alloc.vec.Vec.with_capacity]
  · refine spec_mono (alloc.vec.Vec.push_spec _ e room) fun f2 e2 => ?_
    simp [e2, e1, hc, h7, g7, routeTo, alloc.vec.Vec.with_capacity]
omit X in
theorem empty_field (w : wire.Name) {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) (n kept) : empty w ⦃ l => ∃ c, l.val = [c] ∧
    FieldIs t n kept c (.echo (nameOf w) t.partyList (holders t true)) ∧ Thin c ⦄ := by
  have to' : empty w ⦃ l => ∀ c ∈ l.val, c.to = .Old ⦄ := by
    unfold empty
    step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
    refine spec_mono (alloc.vec.Vec.push_spec _ c (by simp; scalar_tac)) fun l e => ?_
    simp [e, h7, routeTo]
  refine spec_mono (spec_both (rounds_empty_spec (G := G) w) to') fun l ⟨⟨c, e, h⟩, h'⟩ => ?_
  have f := h t n kept
  rw [targetParties_old hk] at f
  have := thin_of f (.inr (.inr ⟨_, _, _, rfl⟩))
  exact ⟨c, e, f, this.1, this.2, by rw [h' c (by simp [e])]; nofun⟩

theorem entries_at (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {mw ms : Prog}
    (h : Stage C 4 x s γ fl mw ms) {d : audit.Drawn} (hd : Drawn C γ d) {o} (eo : C.run.link x = ok o) (hm : o.isSome = C.party)
    (pts : dealt.Points) (h1 : (show alloc.vec.Vec field.Fp from pts.kept).val = (show alloc.vec.Vec field.Fp from fl.cx).val)
    (h2 : (show alloc.vec.Vec field.Fq from pts.kept_q).val = (show alloc.vec.Vec field.Fq from fl.mq).val) :
    batch.entries_of (if C.keeps then o else none) d C.cls pts ⦃ v => owned v.val = (further C.t 4).map
      (entryAt C.party C.t C.i C.A C.R s ((sentAt C.t γ C.i 4).body (C.p.own s))) ⦄ := by
  have r3 := (h.r3 le_rfl).1
  obtain ⟨-, -, -, -, -, -, -, s1, s2, -⟩ := (Packed.sizes G C.t hC.task).sizes
  rw [(further_eq hC.task.packed).2.1]
  by_cases hk : C.keeps = true
  · have hm' : C.party = true := h.pk.indexed hk
    have ki : C.i ∈ C.t.signers := by simpa [Setting.keeps, hm'] using hk
    obtain ⟨L, rfl⟩ := Option.isSome_iff_exists.1 (hm.trans hm')
    have c1 := h.cx; have c2 := h.mq
    rw [if_pos hk] at c1 c2 ⊢
    refine spec_mono (hC.laws.entries x s L d pts h.stage eo ki (r3 ▸ hd) (h1 ▸ c1) (h2 ▸ c2)) fun v e => e.trans ?_
    have told : ((sentAt C.t γ C.i 4).body (C.p.own s)).toCoordinator = (C.t.plan.audit C.t C.i (C.p.own s) (γ 3)).toCoordinator := by
      rw [sentAt_show le_rfl (by omega)]; simp only [if_true]
    simp only [List.map_cons, List.map_nil, entryAt, if_pos hm', Field.senders, Finset.mem_sort, mem_parties.2, if_pos ki, told, r3]
  · rw [if_neg hk]
    have two : batch.entries_of none d C.cls pts ⦃ r => owned r.val = [[], []] ⦄ := by
      unfold batch.entries_of
      simp only [alloc.vec.Vec.with_capacity]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      rw [hb, ha]; rfl
    refine spec_mono two fun v e => e.trans ?_
    cases hm' : C.party
    · simp [entryAt]
    · have ki : C.i ∉ C.t.signers := by simpa [Setting.keeps, hm'] using hk
      have ri : C.i ∉ C.t.rounders := fun m => ki (s1 (s2 m))
      simp [entryAt, Field.senders, mem_parties.2, ki, ri]

omit X in
theorem Flew.after {γ s c mw ms r s1 s2 c' ms'} (hF : Flew C 4 γ s c mw ms r s1 c' ms') (hk : C.R.Keeps 4 s1 s2)
    (hown : C.p.own s2 = C.p.own s1) : Flew C 4 γ s c mw ms r s2 c' ms' := by
  have V2 : C.V s2 = C.V s1 := congrArg (valsOf C.party C.t C.i) hown
  refine ⟨⟨hk.sid.trans hF.views.sid, fun e => (hk.nu e).trans (hF.views.nu e),
      fun e => (hk.r3 e).trans (hF.views.r3 e), fun e => (hk.word e).trans (hF.views.word e), fun e => (hk.told e).trans (hF.views.told e),
      fun e => (hk.dy e).trans (hF.views.dy e), fun e => (hk.read e).trans (hF.views.read e)⟩, ?_, ?_, ?_,
    hF.grows, hF.ext, hF.named, hF.reads, (absurd · (by omega)), hF.records⟩
  · rw [V2]; exact hF.agrees
  · rw [hown]; exact hF.cx
  · rw [V2, hown]; exact hF.pk

theorem fourth_meets (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl fl' : packed.prepare.Flow} {mw ms mw' : Prog}
    (h : Stage C 4 x s γ fl' mw ms) (e : fl' = { fl with packed := fl'.packed, dy := fl'.dy }) {d : audit.Drawn} (hd : Drawn C γ d)
    {sums m} {p : packed.program.Packed} (hb : Built C.t 4 mw ms mw' ms) (ep : p = { fl'.packed with wide := p.wide })
    (hp : Is p C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ 4 mw' ms)
    (hB : Boardable p C.t C.party (C.V s) γ 4 mw')
    (hs : ∀ V', Agrees C.t 4 (C.V s) V' → SumsAt C.t V' (nextW C V' (γ 3) 4 mw') sums.val ∧
      BitsAt C.t V' (nextW C V' (γ 3) 4 mw') m.values) :
    Meets X.toTables (line2 C) endKind (fourth C.I x fl C.cls C.coord d sums m p fl'.dy) ((earlyP C.p (staged C.t C.i γ 3 1)).run s)
      (C.line x) fun r z v => ∃ y γ', r = .Ok y ∧ v.1 = .done γ' ∧ Past 3 γ γ' ∧ After4 C y z γ' v.2 := by
  have ok' := hC.task
  obtain ⟨o, eo, hm, hpl⟩ := hC.laws.linked x s (.inl ⟨4, h.stage⟩)
  have e1 : fl.cx = fl'.cx ∧ fl.mq = fl'.mq ∧ fl.ground = fl'.ground ∧ fl.on = fl'.on := by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  have none : p.named.val.drop p.next.val = [] := by rw [ep]; exact List.drop_eq_nil_of_le (h.rests.named le_rfl).ge
  unfold fourth
  refine meets_pre (spec_both (Audit.fields_spec hd) (fields_to hd)) fun fs ⟨hfs, hto⟩ => ?_
  obtain ⟨vals, ev⟩ : ∃ y, dealt.Points.Insts.CoreDefaultDefault.default = ok y := by
    simp [dealt.Points.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  simp only [ev, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, bind_tc_ok, show C.run.link x = ok o from eo]
  refine meets_pre (to_vec_val _ _ fun _ => rfl) fun v5 h5 => meets_pre (to_vec_val _ _ fun _ => rfl) fun v7 h7 => ?_
  refine meets_pre (signer_link_spec (e1.2.2.1 ▸ h.ground.shape) hm hpl) fun kl hkl => ?_
  rw [Audit.deref_val] at h5 h7
  refine meets_pre (hkl ▸ entries_at hC h hd eo hm _ (e1.1 ▸ h5) (e1.2.1 ▸ h7)) fun dt hdt => ?_
  obtain ⟨⟨w1, w2⟩, w3, -, -, -, w6⟩ := h.rests.room
  have fly := send_meets hC (n := 4) (by omega) (by omega) h.stage h.r3 hp hB (e1.2.2.1 ▸ h.ground) (by rw [none]; exact fun _ m => absurd m List.not_mem_nil)
    (absurd · (by omega)) (absurd · (by omega))
    (by rw [ep]; exact h.rests.reads) ⟨Prog.Fits.after (k := 2 ^ 24) ⟨by omega, by omega⟩ hb.wide.1, w3.mono (by omega), by omega⟩
    (fun _ => h.rests.ready.2) (absurd · (by omega)) (more := fs) (data := dt) (by rw [(further_eq ok'.packed).2.1]; exact hfs)
    (fun c m => ⟨(thin_all hfs (by simp) c m).1, (thin_all hfs (by simp) c m).2, hto c m⟩) hdt
  rw [staged, earlyP_sendOn, sendOn_after, LawfulMonad.bind_assoc, StateT.run_bind]
  refine meets_seq fly ?_ fun e z => ⟨(z.1, _), by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok]; rfl, rfl⟩
  rintro _ ⟨x1, p5⟩ ⟨_, s1⟩ ⟨⟨ld, first⟩, y, rfl, rfl, hf, hmid, -, ms', hF⟩
  obtain rfl : first = 1#usize := UScalar.eq_of_val_eq hf
  have on1 : RoundsOn C.t C.R C.cls s1 fl.on := e1.2.2.2 ▸
    ⟨h.on.1, h.on.2.1, by rw [hF.views.sid]; exact h.on.2.2.1, by rw [hF.views.nu (by omega)]; exact h.on.2.2.2⟩
  have r3 : γ 3 = C.R.r3 s1 := by rw [hF.views.r3 (by omega)]; exact (h.r3 le_rfl).1
  have dy0 : Tab IsQ fl'.dy.val (if C.party = true then 0 else 2816 * C.t.candidates) (C.R.dy s) := by simpa using h.dy
  have aud := hC.laws.audits x1 s1 ld fl.on d (alloc.vec.Vec.deref fl'.dy) hmid on1 (r3 ▸ hd)
    (by rw [hF.views.dy (by omega)]; exact dy0.deref)
  have code : ∀ F : core.result.Result Unit End × Self → Result (core.result.Result (audit.Drawn ×
      alloc.vec.Vec (Std.Array program.Masked 3#usize) × program.Wires) End × Self × packed.prepare.Flow),
      (∀ x2, F (.Ok (), x2) = ok (.Ok (d, sums, m.values), x2, { fl with packed := p5, dy := fl'.dy })) →
      (∀ e x2, F (.Err e, x2) = ok (.Err e, x2, { fl with packed := p5, dy := fl'.dy })) →
      Meets X.toTables (line2 C) endKind (batch.audited C.I x1 C.coord d fl.on (alloc.vec.Vec.deref fl'.dy) ld >>= F)
        ((C.p.after ∅ false false).run s1 >>= fun u => (earlyP C.p (.done (Function.update γ 4 y.1))).run u.2) (C.line x1)
        fun r z v => ∃ y γ', r = .Ok y ∧ v.1 = .done γ' ∧ Past 3 γ γ' ∧ After4 C y z γ' v.2 := fun F f1 f2 => by
    refine meets_seq aud ?_ fun e x2 => ⟨_, f2 e x2, rfl⟩
    rintro _ x2 ⟨_, s2⟩ ⟨rfl, h5, hk, hown⟩
    dsimp only at h5 hk hown
    have hF2 := hF.after hk hown
    have st := h.next hC (by omega) hb hB hF2 h5 (absurd · (by omega)) (absurd · (by omega)) (dy := fl'.dy) (by rw [hF2.views.dy (by omega)]; exact dy0)
    have u3 : Function.update γ 4 y.1 3 = γ 3 := Function.update_of_ne (by omega) _ _
    rw [f1]
    refine meets_done ⟨_, _, rfl, rfl, fun e he => Function.update_of_ne (by omega) _ _, _, _, by rw [e] at st; exact st,
      by unfold Drawn; rw [u3]; exact hd, ?_⟩
    rw [u3]; exact hs _ hF2.agrees
  simp only [Std.uncurry, branch_ok', bind_tc_ok, massert, if_true, LawfulMonad.bind_assoc, StateT.run_bind, pure_bind, staged,
    if_pos (test_other (t := C.t) (γ := Function.update γ (3 + 1) y.1) (n := 3 + 1) (by omega))]
  cases eh : C.coord with
  | none =>
    have := code (fun z => match z.1 with
      | .Ok _ => ok (.Ok (d, sums, m.values), z.2, { fl with packed := p5, dy := fl'.dy })
      | .Err e => ok (.Err e, z.2, { fl with packed := p5, dy := fl'.dy })) (fun _ => rfl) fun _ _ => rfl
    rw [eh, batch.audited, bind_tc_ok] at this
    exact this
  | some hb =>
    have := fun F => code F
    rw [eh] at this
    exact this _ (fun _ => by simp only [Std.uncurry, branch_ok', bind_tc_ok])
      fun _ _ => by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok]
end Refine.MoulinMajorityFull.PackedRun
