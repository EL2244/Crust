import Sylvanite.Proof.Impl.Pw.WebFlaky
/-! The steps of harden.rs that call the generator or Argon2id, with faults. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Sylvanite.Pw.Web

variable {η K St SK α β ρ : Type} {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

omit [Hashing 𝒪] in
@[simp] theorem cut_epure (a : ∀ q : Call K St SK, η → q.Ans × η) (x : α) (s) : cut a (ExceptT.pure x) s = some (.ok x, s) := rfl

private theorem mac_spec (key head : Str) (ctx : Slice Buf) (hk : Small key.val) (hh : head.length < 2 ^ 21)
    (hc : ctx.length ≤ 4) (hc' : ∀ v ∈ ctx.val, v.length < 2 ^ 24) :
    envelope.mac key head ctx ⦃ v => bV v = hashV num(digestBytes) "envelope tag" (sV key :: sV head :: bsV ctx.val) ∧
      v.length = num(digestBytes) ⦄ := by
  unfold envelope.mac sylvanite_core.params.DIGEST_BYTES
  step as ⟨s, hs⟩
  step with frame_spec s "envelope tag" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step with put_all_spec _ _ _ _ _ h2 (by scalar_tac) hc hc' as ⟨f3, h3⟩
  exact hash_spec _ _ _ _ num(digestBytes)#usize h3 (by scalar_tac) (by simp)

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

theorem rw_cuts (h c) (kref t x y : Str) (hk : Small kref.val) (ht : Small t.val) (hx : Small x.val)
    (hy : Small y.val) : Cuts H (envelope.rw (flaky I) h c kref t x y) h
      (Pw.rw (stretchV c) (sV kref) (sV t) (sV x) (sV y)) bV (·.length = num(digestBytes)) := by
  unfold Cuts envelope.rw sylvanite_core.params.DIGEST_BYTES
  step as ⟨s, hs⟩
  step with frame_spec s "salt" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step with hash_spec _ _ _ _ _ h2 as ⟨salt, e1, l1⟩
  refine cuts_bind H (hard_cuts H h c salt.deref y) (fun v h' ev hv => ?_) fun x h' ev => by
    rw [deref_sV, e1] at ev
    simp only [branch_err, residual_err, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair, Pw.rw, cut_bind, cut_hash,
      Option.bind_some]
    erw [ev]; exact ⟨rfl, nofun⟩
  rw [deref_sV, e1] at ev
  simp only [branch_ok, bind_tc_ok, uncurry]
  step as ⟨s2, hs2⟩
  step with frame_spec s2 "rw" (by rw [hs2]; decide +kernel) (by simp [hs2]) as ⟨f3, h3⟩
  step with put_spec _ _ _ _ _ h3 as ⟨f4, h4⟩
  step with put_spec _ _ _ _ _ h4 as ⟨f5, h5⟩
  step as ⟨cb, e2, l2⟩
  have := deref_len cb; have := deref_len salt; have := deref_len v
  step with put_spec _ _ _ _ _ h5 as ⟨f6, h6⟩
  step with put_spec _ _ _ _ _ h6 as ⟨f7, h7⟩
  step with put_spec _ _ _ _ _ h7 as ⟨f8, h8⟩
  step with put_spec _ _ _ _ _ h8 as ⟨f9, h9⟩
  step with put_spec _ _ _ _ _ h9 as ⟨f10, h10⟩
  step with hash_spec _ _ _ _ _ h10 as ⟨o, e3, l3⟩
  refine ⟨?_, by rintro _ ⟨⟩; exact l3⟩
  simp only [deref_sV, e1, e2] at e3
  simp only [Pw.rw, cut_bind, cut_hash, Option.bind_some]
  erw [ev]
  simp [failV, e3]

theorem enclose_cuts (h) (key secret : Str) (ctx : Slice Buf) (hk : Small key.val) (hs : Small secret.val)
    (hc : ctx.length ≤ 4) (hc' : ∀ v ∈ ctx.val, v.length < 2 ^ 24) :
    Cuts H (envelope.enclose (flaky I) h key ctx secret) h (enclose (sV key) (bsV ctx.val) (sV secret)) bV
      (·.length = num(32 + digestBytes) + secret.length) := by
  unfold Cuts envelope.enclose
  refine cuts_bind H (rand_cuts H h 32#usize (by simp)) (fun n h' en hn => ?_) fun x h' en => by
    simp only [branch_err, residual_err, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair, enclose, cut_bind]
    erw [en]; exact ⟨rfl, nofun⟩
  replace hn : n.length = 32 := hn
  simp only [branch_ok, bind_tc_ok, uncurry]
  step as ⟨s, hs⟩
  step with frame_spec s "envelope pad" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  have := deref_len n
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step with mask_spec _ _ _ _ _ h2 as ⟨m, em, lm⟩
  have := deref_len m
  step as ⟨head, eh⟩
  have lh : head.length = 32 + secret.length := by
    simp only [alloc.vec.Vec.length, eh, deref_val, List.length_append] at *; scalar_tac
  have := deref_len head
  step with mac_spec key head.deref ctx hk (by scalar_tac) hc hc' as ⟨t, et, lt⟩
  have := deref_len t
  step as ⟨o, eo⟩
  refine ⟨?_, ?_⟩
  · have : bV head = bV n ++ bV m := by simp [bV, eh]
    have : bV o = bV head ++ bV t := by simp [bV, eo]
    simp only [deref_sV] at em et
    simp only [enclose, cut_bind]
    erw [en]
    simp [failV, *]
  · rintro _ ⟨⟩
    simp only [alloc.vec.Vec.length, eo, deref_val, List.length_append] at *; scalar_tac

theorem enrol_cuts {w : harden.Web K} {v} (hw : WebIs w v) (h) (account pw : Str) (keep : Option Buf)
    (ha : Small account.val) (hp : Small pw.val) (hk : ∀ s ∈ keep, s.length = 32) :
    Cuts H (harden.enrol (flaky I) h w account pw keep) h (Harden.enrol H.shape v (sV account) (sV pw) (keep.map bV))
      (Prod.map bV (Prod.map waitingV bV)) fun o => WaitingWf o.2.1 ∧ o.2.2.length = 32 ∧ o.1.length < 2 ^ 23 := by
  have : Cuts H (harden.or_random (flaky I) h keep 32#usize) h ((keep.map bV).elim (Pw.rand 32) pure) bV (·.length = 32) := by
    unfold harden.or_random
    rcases keep with _ | s
    · exact rand_cuts H h _ (by simp)
    · exact (WP.spec_ok _).2 ⟨rfl, by rintro _ ⟨⟩; exact hk s rfl⟩
  unfold Cuts harden.enrol Harden.enrol
  rw [cut_bind]
  refine cuts_bind H this (fun s h1 e1 k1 => ?_) fun x h' he => by
    simp only [branch_err, residual_err, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair]
    erw [he]; exact ⟨rfl, nofun⟩
  erw [e1]
  simp only [branch_ok, bind_tc_ok, uncurry, Option.bind_some]
  rw [cut_bind]
  refine cuts_bind H (rand_cuts H h1 _ (by simp)) (fun hd h2 e2 k2 => ?_) fun x h' he => by
    simp only [branch_err, residual_err, bind_tc_ok, uncurry, WP.spec_ok, WP.uncurry'_pair]
    erw [he]; exact ⟨rfl, nofun⟩
  erw [e2]
  simp only [branch_ok, bind_tc_ok, uncurry, Option.bind_some]
  step with blank_spec hw as ⟨r, hr, hr'⟩
  simp only [← hr, cut_bind, cut_quiet _ (Quiet.enrolment ..)]
  refine gives_bind H (show H.Gives (session.enrolment (flaky I) h2 r.kref.deref) _ _ _ from enrolment_spec H h2.1 _)
    (fun n e3 k3 => ?_) fun x e hx he => by
      simp at he; simp [hx, he, recordV, failV, Except.mapError]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨x, hx, hx'⟩
  simp only [deref_sV] at e3
  refine cuts_bind H (Cuts.quiet H (.start ..) (start_spec (steady_spec H) hw h2 account x r n ha (by scalar_tac) (hr' ▸ k2) k3))
    (fun ⟨m, p⟩ h3 e4 k4 => ?_) fun y h' he => by
      simp [recordV, steady_spec] at he; simp [recordV, e3, input, ← hx, he, failV, Except.mapError]
  simp [recordV, steady_spec] at e4
  have k5 := k4.2
  simp at k5
  simp [recordV, e3, input, ← hx, e4, k4.1, k1, k5, failV, Except.mapError]

theorem enrolled_cuts (h p) (secret resp : Str) (hp : WaitingWf p) (hs : Small secret.val) :
    Cuts H (harden.enrolled (flaky I) h p secret resp) h (Harden.enrolled (waitingV p) (sV secret) (sV resp)) bV
      fun v => v.length ≤ num(333 + digestBytes) + secret.length := by
  unfold Cuts harden.enrolled harden.sealed Harden.enrolled Harden.Waiting.rw
  refine cuts_bind H (agree_cuts H h p.states resp hp.states) (fun y h1 e1 k1 => ?_) fun x h' he => by
    simp [he, waitingV, failV]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine cuts_bind H (rw_cuts H h1 _ _ _ _ _ (by simpa using hp.kref) (by simpa using hp.tag) (by simpa using hp.x)
    (by simpa using k1)) (fun key h2 e2 k2 => ?_) fun x h' he => by
      simp at he; simp [he, waitingV, recordV, e1, failV]
  simp only [branch_ok, bind_tc_ok, uncurry, Std.lift]
  step with to_vec_spec as ⟨l, hl⟩
  have hl' : bV l = Sylvanite.Pw.str "harden" := by rw [bV, hl]; decide
  have := hp.account
  refine cuts_bind H (enclose_cuts H h2 _ secret _ (by scalar_tac) hs (by simp) (by
    simp [hl]; scalar_tac)) (fun env h3 e3 k3 => ?_) fun x h' he => by
      simp [hl'] at he e2; simp [he, waitingV, recordV, e1, e2, failV]
  simp only [branch_ok, bind_tc_ok, uncurry]
  step with record_bytes_spec { p.record with envelope := env } (by have := hp.handle; scalar_tac) (by scalar_tac) as ⟨r, g1, g2⟩
  simp [hl'] at e3 e2
  refine ⟨by rw [failV_of_resV g1]; simp [waitingV, recordV, e1, e2, e3], fun a ha => ?_⟩
  have := g2 a ha
  have := hp.handle
  scalar_tac

theorem verified_cuts (h p) (stale : Bool) (resp : Str) (hp : WaitingWf p) :
    Cuts H (harden.verified (flaky I) h p stale resp) h (Harden.verified (waitingV p) stale (sV resp)) openedV OpenedWf := by
  unfold Cuts harden.verified harden.opened Harden.verified Harden.Waiting.rw
  refine cuts_bind H (agree_cuts H h p.states resp hp.states) (fun y h1 e1 k1 => ?_) fun x h' he => by
    simp [he, waitingV, failV]
  simp only [branch_ok, bind_tc_ok, uncurry]
  refine cuts_bind H (rw_cuts H h1 _ _ _ _ _ (by simpa using hp.kref) (by simpa using hp.tag) (by simpa using hp.x)
    (by simpa using k1)) (fun key h2 e2 k2 => ?_) fun x h' he => by
      simp at he; simp [he, waitingV, recordV, e1, failV]
  simp only [branch_ok, bind_tc_ok, uncurry, Std.lift]
  step with to_vec_spec as ⟨l, hl⟩
  have hl' : bV l = Sylvanite.Pw.str "harden" := by rw [bV, hl]; decide
  have := hp.account
  simp only [buf_clone, bind_tc_ok]
  refine gives_bind H (disclose_spec H _ _ _ (by scalar_tac) (by simp) (by simp [hl]; scalar_tac))
    (fun s e3 k3 => ?_) fun x e hx he => by
      simp [hl'] at he e2
      simp [hx, he, waitingV, recordV, e1, e2, failV, cut_quiet _ (Quiet.disclose ..), Except.mapError]
  simp [hl'] at e3 e2
  cases stale <;> simp [waitingV, recordV, openedV, e1, e2, e3, failV, cut_quiet _ (Quiet.disclose ..), Except.mapError]
  · exact ⟨k3, hp.account, hp.handle, by simp⟩
  · exact ⟨k3, hp.account, hp.handle, by simpa using hp.x⟩

end Sylvanite.Impl.Pw.WebPlay
