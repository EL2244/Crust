import Sylvanite.Spec.Code.Pw.Harden
import Sylvanite.Proof.Impl.Pw.Gate
import Sylvanite.Proof.Impl.Pw.Quota
import Sylvanite.Proof.Impl.Pw.Login
import Sylvanite.Gen.Pw.Harden
import Sylvanite.Spec.Passwords.Harden
/-! Hardening. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α β : Type} {I : host.Host η K St SK} (H : HostSpec I)

/-- A step whose specification does not use the host. -/
theorem pure_bind' {ρ τ} {x : Result (Res ρ)} {e : Except Err α} {v : ρ → α} {ok : ρ → Prop}
    (hx : x ⦃ r => resV v r = some e ∧ ∀ a, r = .Ok a → ok a ⦄) {k : Res ρ → Result τ} {Q : τ → Prop}
    (h₁ : ∀ a, e = .ok (v a) → ok a → k (.Ok a) ⦃ t => Q t ⦄)
    (h₂ : ∀ x e', errV x = some e' → e = .error e' → k (.Err x) ⦃ t => Q t ⦄) : (x >>= k) ⦃ t => Q t ⦄ := by
  refine WP.spec_bind hx fun r ⟨e, h⟩ => ?_
  cases r with
  | Ok o => exact h₁ o (Option.some.inj e).symm (h _ rfl)
  | Err x => obtain ⟨e', h1, h2⟩ := resV_err_eq e; exact h₂ x e' h1 h2

private theorem readMsg_all (b : Bytes) : Harden.readMsg.all b = (Pw.take 32 b).bind fun o => (Pw.field8 o.2).bind fun p =>
    (requests.all p.2).map (o.1, p.1, ·) := by
  simp only [parser_all, Harden.readMsg, parser_bind, parser_pure]
  rcases Pw.take 32 b with _ | ⟨a, r⟩
  · rfl
  simp only [Except.bind]
  rcases Pw.field8 r with _ | ⟨a, r⟩
  · rfl
  simp only
  rcases requests r with _ | ⟨a, r⟩
  · rfl
  · simp only; split <;> rfl

theorem serve_spec {C T : Type} (IC : gate.Cache C) {IT : quota.Table T} (S : TableSpec IT) (h : η) (keys) (c : C)
    (rates) (tenant msg : Str) (now) (t : T) {seen} (hc : CacheSpec IC c seen) (hm : msg.length < 2 ^ 23)
    (hS : ∀ g, tag "harden" (sV tenant) ((sV msg).take 32) = .ok g → S.serves (hashV 16 "quota" [g]) := by
      intros; trivial) :
    H.Does (harden.serve I IC IT h keys c rates tenant msg now t) h
      (Harden.serve H.shape (keysV keys.val) seen (ratesV rates) (sV tenant) (sV msg) now.val (S.full t) (S.view t))
      (fun o => (o.1.map bV, entriesV o.2.1.val, S.view o.2.2)) fun o => ∀ v ∈ o.1, v.length < 2 ^ 21 := by
  unfold HostSpec.Does harden.serve Harden.serve
  rw [exec_run_bind, exec_lift, readMsg_all]
  refine reads_bind (take_spec msg _) (fun handle b e1 s1 k1 => ?_) fun x e hx he => by
    simp at he; simp [hx, he, Except.bind]
  simp only [branch_ok, bind_tc_ok, uncurry]
  simp at e1
  refine reads_bind (field8_spec b) (fun kref b1 e2 s2 k2 => ?_) fun x e hx he => by simp [hx, he, e1, Except.bind]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine pure_bind' (requests_spec kref b1) (fun asks e3 k3 => ?_) fun x e hx he => by
    rcases hq : requests.all (sV b1) with _ | _ <;> simp [hq] at he
    simp [hx, he, e1, e2, hq, Except.bind]
  rcases hq : requests.all (sV b1) with _ | reqs <;> simp only [hq, except_map_ok, except_map_error, reduceCtorEq,
    Except.ok.injEq] at e3
  simp only [branch_ok, bind_tc_ok, Std.lift, e1, e2, hq, Except.bind, except_map_ok, Option.bind_some, exec_run_bind,
    exec_lift]
  refine pure_bind' (tag_spec _ tenant handle "harden" (by decide)) (fun tg e4 k4 => ?_) fun x e hx he => by
    simp [hx, he]
  simp only [branch_ok, bind_tc_ok, buf_clone, e4, e3]
  have l1 := s1.length_le
  have l2 := s2.length_le
  refine WP.spec_bind (evaluate_spec' H IC _ h keys c tg.deref asks.deref _ hc
    (allowance_spec H S ⟨t, rates, tg, now⟩ (by scalar_tac)
      (hS _ (by rw [← bytesV_take, ← show handle.val = msg.val.take 32 from k1.2]; exact e4))) (s := S.view t) ⟨rfl, rfl, rfl⟩
    (by scalar_tac) (by scalar_tac) fun a ha => ?_) ?_
  · obtain ⟨g1, g2⟩ := k3.2 a (by simpa using ha)
    exact ⟨by rw [g1]; scalar_tac, by scalar_tac⟩
  rintro ⟨r, h', b'⟩ ⟨e, g1, g2, g3, g4⟩
  simp only [deref_sV, deref_val] at g1
  rcases r with ⟨out, fresh⟩ | er
  · rcases e with _ | o <;> simp at g2
    simp only [branch_ok, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨⟨_, rfl, g1.trans ?_⟩, by rintro _ ⟨⟩; exact g4 _ rfl⟩
    simp only [g2.1, g2.2, (g3 o rfl).2.1]
  · obtain ⟨e', g5, g6⟩ := resV_err_eq g2
    rcases e with _ | o <;> simp at g6
    simp only [branch_err, residual_err, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨⟨_, by simp [g5, g6], g1⟩, by simp⟩

theorem record_parse_spec (b : Str) : harden.Record.parse b ⦃ r =>
    resV recordV r = some (Harden.Record.read.all (sV b)) ∧
      ∀ x, r = .Ok x → x.kref.length < 256 ∧ x.handle.length = 32 ⦄ := by
  unfold harden.Record.parse Harden.Record.read
  rw [parser_all]
  refine reads_bind (get8_spec b) (fun ver b1 e1 _ _ => ?_) fun x e hx he => by simp [parser_step, hx, he]
  simp only [branch_ok, bind_tc_ok, uncurry]
  by_cases hv : ver = 1#u8
  swap
  · have : ver.val ≠ 1 := by scalar_tac
    simp [hv, parser_step, e1, this, errV, parser_throw]
  subst hv
  simp only [decide_true, check_true, branch_ok, bind_tc_ok]
  simp at e1
  refine reads_bind (field8_spec b1) (fun kref b2 e2 _ k2 => ?_) fun x e hx he => by
    simp [parser_step, parser_pure, hx, he, e1]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine reads_bind (take_spec b2 _) (fun handle b3 e3 _ k3 => ?_) fun x e hx he => by
    simp at he; simp [parser_step, parser_pure, hx, he, e1, e2]
  simp only [branch_ok, bind_tc_ok, uncurry]
  simp at e3
  refine reads_bind (stretch_read_spec b3) (fun c b4 e4 _ _ => ?_) fun x e hx he => by
    simp [parser_step, parser_pure, hx, he, e1, e2, e3]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine reads_bind (take_spec b4 _) (fun env b5 e5 _ _ => ?_) fun x e hx he => by
    simp [envelope.ENVELOPE] at he; simp [parser_step, parser_pure, parser_map, hx, he, e1, e2, e3, e4]
  simp only [branch_ok, bind_tc_ok, uncurry]
  simp [envelope.ENVELOPE] at e5
  step as ⟨r, hr⟩
  by_cases hb : b5.val = []
  · simp only [hr, hb, if_true, branch_ok, bind_tc_ok]
    step with to_vec_spec as ⟨v1, h1⟩
    step with to_vec_spec as ⟨v2, h2⟩
    step with to_vec_spec as ⟨v3, h3⟩
    simp [parser_step, parser_pure, parser_pure', parser_map, e1, e2, e3, e4, e5, hb, recordV, bV, h1, h2, h3] at k2 k3 ⊢
    exact ⟨k2, k3.1⟩
  · simp [hr, hb, parser_step, parser_pure, parser_pure', parser_map, e1, e2, e3, e4, e5, errV]

theorem record_bytes_spec (x : harden.Record) (h1 : Small x.handle.val) (h2 : x.envelope.length < 2 ^ 21) :
    harden.Record.bytes x ⦃ r => resV bV r = some (recordV x).bytes ∧
      ∀ v, r = .Ok v → v.length ≤ 269 + x.handle.length + x.envelope.length ⦄ := by
  unfold harden.Record.bytes Harden.Record.bytes
  have := usize_big
  step as ⟨b, hb⟩
  step with put8_spec b x.kref.deref (by simp [hb]) as ⟨r, b1, hr⟩
  split at hr
  · obtain ⟨rfl, g1, g2, g3⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    have : b.val.length = 1 := by simp [hb]
    step as ⟨b2, hb2⟩
    step as ⟨v, hv, hv'⟩
    step with extend_spec b2 v.deref (by simp [hb2]; scalar_tac) as ⟨b3, hb3⟩
    step with extend_spec b3 x.envelope.deref (by simp [hb2, hb3]; scalar_tac) as ⟨b4, hb4⟩
    simp only [deref_sV] at g1 g2
    refine ⟨?_, by simp [hb4, hb3, hb2]; scalar_tac⟩
    simp only [recordV, g1, resV_ok, ← hv]
    simp [bV, hb4, hb3, hb2, hb] at g2 ⊢
    rw [g2]; rfl
  · obtain ⟨rfl, g1, -⟩ := hr
    simp only [deref_sV] at g1
    simp [recordV, g1, errV]; rfl

private theorem blank_spec {w : harden.Web K} {v} (hw : WebIs w v) (handle : Buf) : harden.blank w handle ⦃ r =>
    recordV r = v.blank (bV handle) ∧ r.handle = handle ⦄ := by
  unfold harden.blank
  have hk := hw.keys
  rcases hl : w.keys.val with _ | ⟨k, l⟩ <;> simp [hl, keysV] at hk
  have : 0 < w.keys.val.length := by simp [hl]
  step as ⟨n, hn⟩
  step as ⟨a, ha⟩
  step as ⟨z, hz, hz'⟩
  simp [recordV, Harden.Web.blank, ha, hn, hl, ← hk.1, namedV, hw.stretch, bV, hz, envelope.ENVELOPE]

private theorem start_spec {w : harden.Web K} {v} (hw : WebIs w v) (h : η) (account : Str) (x : Buf) (r) (n : Usize)
    (ha : Small account.val) (hx : Small x.val) (hr : r.handle.length = 32) (hn : n.val ≤ 2) :
    H.Does (harden.start I h w account x r n) h (Harden.start H.shape v (sV account) (bV x) (recordV r) n.val)
      (Prod.map bV waitingV) fun o => WaitingWf o.2 ∧ o.1.length < 2 ^ 23 := by
  unfold HostSpec.Does harden.start Harden.start
  obtain ⟨o, ho, h1, h2⟩ := WP.spec_imp_exists (find_spec w.keys.deref r.kref.deref)
  simp only [deref_sV, deref_val, hw.keys] at h1 h2
  simp only [ho, bind_tc_ok, recordV, h1, exec_run_bind, exec_need, ← hw.tenant]
  rcases o with _ | i
  · simp [errV]
  obtain ⟨hi, hk⟩ := h2 i rfl
  have hi' : i.val < w.keys.val.length := by simpa using hi
  simp only [need_some, branch_ok, bind_tc_ok, Std.lift, Option.bind_some, List.getElem?_eq_getElem hi',
    Option.map_some, Option.elim_some, exec_lift]
  refine pure_bind' (tag_spec _ w.tenant.deref r.handle.deref "harden" (by decide)) (fun tg e4 k4 => ?_)
    fun x e hx he => by simp at he; simp [hx, he]
  simp only [deref_sV] at e4
  simp only [branch_ok, bind_tc_ok, buf_clone, e4]
  step with put8_spec r.handle r.kref.deref (by scalar_tac) as ⟨q, m, hq⟩
  simp only [deref_sV] at hq
  split at hq
  swap
  · obtain ⟨rfl, g1, -⟩ := hq
    simp [g1, errV]
  obtain ⟨rfl, g1, g2, g3⟩ := hq
  simp only [branch_ok, bind_tc_ok, g1]
  step as ⟨k, hk'⟩
  refine WP.spec_bind (ask_n_spec H h k tg.deref x.deref n m (by scalar_tac) hn) ?_
  rintro ⟨q, h', m'⟩ ⟨e, f1, f2, f3, f4⟩
  have : namedV k = (bV r.kref, w.keys.val[i.val].key) := by rw [hk', namedV]; congr 1
  simp only [this, deref_sV] at f1
  simp only [uncurry, f1]
  rcases q with st | er
  · rcases e with _ | a <;> simp at f2
    simp only [branch_ok, bind_tc_ok]
    step with to_vec_spec as ⟨acc, hacc⟩
    refine ⟨by simp [(f3 a rfl).1, g2, waitingV, recordV, f2, bV, hacc], ?_⟩
    rintro _ ⟨⟩
    have := (f3 a rfl).2
    exact ⟨⟨by simpa [hacc] using ha, hx, by scalar_tac, by scalar_tac, hr, f4 _ rfl⟩, by scalar_tac⟩
  · obtain ⟨e', g5, g6⟩ := resV_err_eq f2
    rcases e with _ | o <;> simp at g6
    simp [g5, g6]

theorem rand_spec (h : η) (n : Usize) (hn : n.val ≤ 256) :
    H.Does (I.rand h n) h (Pw.rand n.val) bV (·.length = n.val) := by
  apply WP.spec_mono (H.rand h n hn)
  rintro ⟨r, h'⟩ ⟨v, rfl, h1, h2⟩
  exact ⟨⟨_, rfl, by rw [exec_rand, ← h2]⟩, by rintro _ ⟨⟩; exact h1⟩

theorem or_random_spec (h : η) (keep : Option Buf) (n : Usize) (hn : n.val ≤ 256) (hk : ∀ s ∈ keep, s.length = n.val) :
    H.Does (harden.or_random I h keep n) h ((keep.map bV).elim (Pw.rand n.val) pure) bV (·.length = n.val) := by
  unfold harden.or_random
  rcases keep with _ | s
  · exact rand_spec H h n hn
  · simpa [HostSpec.Does] using hk s rfl

theorem enrol_spec {w : harden.Web K} {v} (hw : WebIs w v) (h : η) (account pw : Str) (keep : Option Buf)
    (ha : Small account.val) (hp : Small pw.val) (hk : ∀ s ∈ keep, s.length = 32) :
    H.Does (harden.enrol I h w account pw keep) h (Harden.enrol H.shape v (sV account) (sV pw) (keep.map bV))
      (Prod.map bV (Prod.map waitingV bV)) fun o => WaitingWf o.2.1 ∧ o.2.2.length = 32 ∧ o.1.length < 2 ^ 23 := by
  unfold HostSpec.Does harden.enrol Harden.enrol
  refine does_bind H (or_random_spec H h keep 32#usize (by simp) hk) (fun s h1 e1 k1 => ?_) fun x e h' hx he => by
    simp at he; simp [hx, he]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine does_bind H (rand_spec H h1 _ (by simp)) (fun hd h2 e2 k2 => ?_) fun x e h' hx he => by
    simp at he
  simp only [branch_ok, bind_tc_ok, uncurry]
  step with blank_spec hw as ⟨r, hr, hr'⟩
  rw [show (32#usize).val = 32 from rfl] at e1 e2 k1 k2
  rw [exec_run_bind]; erw [e1]; simp only [Option.bind_some]
  rw [exec_run_bind]; erw [e2]; simp only [Option.bind_some, ← hr]
  refine gives_bind H (enrolment_spec H h2 _) (fun n e3 k3 => ?_) fun x e hx he => by
    simp at he; simp [hx, he, recordV]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨x, hx, hx'⟩
  simp only [deref_sV] at e3
  refine does_bind H (start_spec H hw h2 account x r n ha (by scalar_tac) (hr' ▸ k2) k3)
    (fun ⟨m, p⟩ h3 e4 k4 => ?_) fun x e h' hx' he => by
      simp [recordV] at he; simp [hx', recordV, e3, input, ← hx, he]
  simp [recordV] at e4
  have k5 := k4.2
  simp at k5
  simp [recordV, e3, input, ← hx, e4, k4.1, k1, k5]

theorem rekey_spec {w : harden.Web K} {v} (hw : WebIs w v) (h : η) (o) (ho : OpenedWf o) :
    H.Does (harden.rekey I h w o) h (Harden.rekey H.shape v (openedV o))
      (Prod.map bV (Prod.map waitingV bV)) fun o => WaitingWf o.2.1 ∧ o.2.2.length = 32 ∧ o.1.length < 2 ^ 23 := by
  unfold HostSpec.Does harden.rekey Harden.rekey
  step with blank_spec hw as ⟨r, hr, hr'⟩
  simp only [openedV, exec_run_bind, ← hr]
  refine gives_bind H (enrolment_spec H h _) (fun n e3 k3 => ?_) fun x e hx he => by
    simp at he; simp [hx, he, recordV]
  simp only [deref_sV] at e3
  rcases hs : o.stale with _ | x
  · simp [recordV, e3, errV]
  simp only [branch_ok, bind_tc_ok, need_some]
  refine does_bind H (start_spec H hw h o.account.deref x r n (by simpa using ho.account) (ho.stale x hs)
    (hr' ▸ ho.handle) k3) (fun ⟨m, p⟩ h3 e4 k4 => ?_) fun x e h' hx' he => by
      simp [recordV] at he; simp [hx', recordV, e3, he]
  simp [recordV] at e4
  have k5 := k4.2
  simp at k5
  simp [recordV, e3, e4, k4.1, ho.secret, k5]

theorem verify_spec {w : harden.Web K} {v} (hw : WebIs w v) (h : η) (account pw : Str) (record : Option Str)
    (ha : Small account.val) (hp : Small pw.val) :
    H.Does (harden.verify I h w account pw record) h (Harden.verify H.shape v (sV account) (sV pw) (record.map sV))
      (Prod.map bV (Prod.map waitingV id)) fun o => WaitingWf o.2.1 ∧ o.1.length < 2 ^ 23 := by
  unfold HostSpec.Does harden.verify Harden.verify
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (frame_spec _ "decoy handle" (by decide) (by decide)) fun f hf => ?_
  have := hw.small
  step as ⟨f1, h1⟩
  step as ⟨f2, h2⟩
  step as ⟨d, hd, hd'⟩
  step with blank_spec hw as ⟨dec, hr, hr'⟩
  simp only [deref_sV, List.nil_append, List.cons_append, hw.decoy] at hd
  have key : harden.or_decoy record dec ⦃ r => resV recordV r = some ((record.map sV).elim (.ok (recordV dec))
      Harden.Record.read.all) ∧ ∀ x, r = .Ok x → x.handle.length = 32 ⦄ := by
    unfold harden.or_decoy
    rcases record with _ | b
    · simpa [hr'] using hd'
    · exact WP.spec_mono (record_parse_spec b) fun r hr => ⟨hr.1, fun x hx => (hr.2 x hx).2⟩
  have e0 (h : η) : exec H.ans ((record.map sV).elim (pure (recordV dec)) fun b => Pw.lift (Harden.Record.read.all b) :
      Party K St SK _).run h = some ((record.map sV).elim (.ok (recordV dec)) Harden.Record.read.all, h) := by
    cases record <;> rfl
  simp only [exec_run_bind, exec_hash, Option.bind_some]
  erw [← hd, ← hr, e0]
  refine pure_bind' key (fun r e1 k1 => ?_) fun x e hx he => by simp [hx, he]
  simp only [branch_ok, bind_tc_ok, e1]
  have hk := hw.keys
  rcases hl : w.keys.val with _ | ⟨k, l⟩ <;> simp [hl, keysV] at hk
  have : 0 < w.keys.val.length := by simp [hl]
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  refine WP.spec_bind (Pₘ := fun s => s = decide ((recordV r).kref ≠ v.key.1 ∨ (recordV r).stretch ≠ v.stretch)) ?_
    fun s hs => ?_
  · simp only [deref_sV, hn, hl] at hb
    split
    · step as ⟨c, hc⟩
      simp_all [recordV, ← hk.1, namedV, ← hw.stretch]
    · simp_all [recordV, ← hk.1, namedV]
  step as ⟨x, hx, hx'⟩
  refine does_bind H (start_spec H hw h account x r _ ha (by scalar_tac) k1 (by simp))
    (fun ⟨m, p⟩ h3 e4 k4 => ?_) fun x e h' hx' he => by
      simp at he; simp [hx', input, ← hx, he]
  simp at e4
  simp only [branch_ok, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨by simp [input, ← hx, e4, hs], by rintro _ ⟨⟩; exact k4⟩

theorem enrolled_spec (h : η) (p) (secret resp : Str) (hp : WaitingWf p) (hs : Small secret.val) :
    H.Does (harden.enrolled I h p secret resp) h (Harden.enrolled (waitingV p) (sV secret) (sV resp)) bV
      fun v => v.length ≤ num(333 + digestBytes) + secret.length := by
  unfold HostSpec.Does harden.enrolled harden.sealed Harden.enrolled Harden.Waiting.rw
  refine does_bind H (agree_spec H h p.states resp hp.states) (fun y h1 e1 k1 => ?_) fun x e h' hx he => by
    simp [hx, he, waitingV]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine does_bind H (rw_spec H h1 _ _ _ _ _ (by simpa using hp.kref) (by simpa using hp.tag) (by simpa using hp.x)
    (by simpa using k1)) (fun key h2 e2 k2 => ?_) fun x e h' hx he => by
      simp at he; simp [hx, he, waitingV, recordV, e1]
  simp only [branch_ok, bind_tc_ok, uncurry, Std.lift]
  step with to_vec_spec as ⟨l, hl⟩
  have hl' : bV l = str "harden" := by rw [bV, hl]; decide
  have := hp.account
  refine does_bind H (enclose_spec H h2 _ secret _ (by scalar_tac) hs (by simp) (by
    simp [make_val, hl]; scalar_tac)) (fun env h3 e3 k3 => ?_) fun x e h' hx he => by
      simp [make_val, hl'] at he e2; simp [hx, he, waitingV, recordV, e1, e2]
  simp only [branch_ok, bind_tc_ok, uncurry]
  step with record_bytes_spec { p.record with envelope := env } (by have := hp.handle; scalar_tac) (by scalar_tac) as ⟨r, g1, g2⟩
  simp [make_val, hl'] at e3 e2
  refine ⟨⟨_, g1, by simp [waitingV, recordV, e1, e2, e3]⟩, fun a ha => ?_⟩
  have := g2 a ha
  have := hp.handle
  scalar_tac

theorem verified_spec (h : η) (p) (stale : Bool) (resp : Str) (hp : WaitingWf p) :
    H.Does (harden.verified I h p stale resp) h (Harden.verified (waitingV p) stale (sV resp)) openedV OpenedWf := by
  unfold HostSpec.Does harden.verified harden.opened Harden.verified Harden.Waiting.rw
  refine does_bind H (agree_spec H h p.states resp hp.states) (fun y h1 e1 k1 => ?_) fun x e h' hx he => by
    simp [hx, he, waitingV]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine does_bind H (rw_spec H h1 _ _ _ _ _ (by simpa using hp.kref) (by simpa using hp.tag) (by simpa using hp.x)
    (by simpa using k1)) (fun key h2 e2 k2 => ?_) fun x e h' hx he => by
      simp at he; simp [hx, he, waitingV, recordV, e1]
  simp only [branch_ok, bind_tc_ok, uncurry, Std.lift]
  step with to_vec_spec as ⟨l, hl⟩
  have hl' : bV l = str "harden" := by rw [bV, hl]; decide
  have := hp.account
  simp only [buf_clone, bind_tc_ok]
  refine gives_bind H (disclose_spec H _ _ _ (by scalar_tac) (by simp) (by simp [make_val, hl]; scalar_tac))
    (fun s e3 k3 => ?_) fun x e hx he => by
      simp [make_val, hl'] at he e2; simp [hx, he, waitingV, recordV, e1, e2]
  simp [make_val, hl'] at e3 e2
  cases stale <;> simp [waitingV, recordV, openedV, e1, e2, e3]
  · exact ⟨k3, hp.account, hp.handle, by simp⟩
  · exact ⟨k3, hp.account, hp.handle, by simpa using hp.x⟩

end Sylvanite.Impl.Pw
