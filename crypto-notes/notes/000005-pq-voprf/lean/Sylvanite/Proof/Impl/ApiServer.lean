import Sylvanite.Proof.Impl.ApiServe
import Sylvanite.Proof.Impl.ApiClient
/-! The server's side of the API. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api
open Params Hash

private theorem clone_vec {T} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = .ok v := by
  obtain ⟨s, e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e]

private theorem to_vec_ok (s : Str) : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok ⟨s⟩ := by
  obtain ⟨v, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  exact e

private theorem deref_inj (x y : Buf) : x.deref = y.deref ↔ x = y := by
  rw [Slice.eq_iff, deref_val, deref_val, alloc.vec.Vec.eq_iff]

private theorem mk_deref (v : Buf) : (⟨v.deref⟩ : Buf) = v := alloc.vec.Vec.ext _ _ (deref_val v)

private theorem exists_same (b : DigestArr) : ∃ d, Same b d := by
  obtain ⟨d, -, h⟩ := WP.spec_imp_exists (from_bytes_spec b)
  exact ⟨d, h⟩

private theorem same_eq (a b : Str) : api.same_bytes a b = .ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (same_bytes_spec a b)
  rw [e]; congr 1; rw [Bool.eq_iff_iff, h, decide_eq_true_iff]

private theorem of_bind {α β} {x : Result α} {f : α → Result β} {y} (h : Std.bind x f = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_ok a f).symm.trans h⟩
  | vis e k => exact (vis_not_ok ((bind_vis e k f).symm.trans h)).elim
  | div => exact (div_not_ok ((bind_div f).symm.trans h)).elim

private theorem same_pair_eq (a b) : api.same_pair a b = .ok (decide (a = b)) := by
  have : api.same_pair a b ⦃ r => r = true ↔ a = b ⦄ := by
    obtain ⟨p, s⟩ := a
    obtain ⟨p', s'⟩ := b
    unfold api.same_pair
    simp only [uncurry]
    split
    · rename_i h
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨⟩; simp at h
    split
    · rename_i h
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨⟩; simp at h
    step with gather_spec p.deref p'.deref _ (by simp only [Slice.length, deref_val]; scalar_tac) as ⟨x, hx⟩
    step with gather_spec s.deref s'.deref _ (by simp only [Slice.length, deref_val]; scalar_tac) as ⟨y, hy⟩
    step as ⟨r, hr⟩
    simp [hr, hy, hx, deref_inj]
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists this
  rw [e]; congr 1; rw [Bool.eq_iff_iff, h, decide_eq_true_iff]

private theorem pair_wiped {β} (a) (k : Result β) : (do let _ ← api.erase_pair a; k) = k := by
  have : api.erase_pair a ⦃ _ => True ⦄ := by
    obtain ⟨p, s⟩ := a
    unfold api.erase_pair
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    step*
  obtain ⟨y, e, -⟩ := WP.spec_imp_exists this
  rw [e, bind_tc_ok]

theorem agreed_eq (a b) : api.agreed a b = .ok (if a = b then some a else none) := by
  simp only [api.agreed, same_pair_eq, bind_tc_ok, pair_wiped, decide_eq_true_eq]
  split <;> rfl

theorem twice_eq (a b) : api.twice a b = .ok (match a, b with
    | .Ok x, .Ok y => if x = y then .Ok x else .Err .Fault
    | .Err e, .Err _ => .Err e
    | _, _ => .Err .Fault) := by
  cases a <;> cases b <;> simp only [api.twice, agreed_eq, bind_tc_ok, pair_wiped]
  split_ifs <;> rfl

theorem settle_eq (r o) : api.settle r o = if r = o then good r else bad .Fault := by
  simp only [api.settle, same_eq, bind_tc_ok, wiped, deref_inj, decide_eq_true_eq]; rfl

open Classical in
theorem conclude_eq (s : api.Server) (r o) : s.conclude r o = if ¬ Damaged s ∧ r = o then good r else bad .Fault := by
  simp only [api.Server.conclude, damaged_eq, bind_tc_ok, wiped, settle_eq, decide_eq_true_eq]
  by_cases h : Damaged s <;> simp [h, bad]

open Classical in
theorem checked_eq {srv : api.Server} (req info) {lo hi : Usize} (e1 : sizes.min_request srv.cx.s = .ok lo)
    (e2 : sizes.max_request srv.cx.s = .ok hi) : api.Server.blind_evaluate srv req info =
      if lo.val ≤ req.length ∧ req.length ≤ hi.val then
        if Damaged srv then bad .Fault else via (server.blind_evaluate srv.cx srv.key info req) fun r =>
          if srv.check then Std.bind (api.Server.again srv req info) (srv.conclude r) else good r
      else bad .InvalidRequest := by
  simp only [api.Server.blind_evaluate, e1, e2, bind_tc_ok, damaged_eq, decide_eq_true_eq]
  split
  · rw [if_neg (by scalar_tac)]; rfl
  split
  · rw [if_neg (by scalar_tac)]; rfl
  rw [if_pos (by scalar_tac : lo.val ≤ req.length ∧ req.length ≤ hi.val)]
  split
  · rfl
  refine congrArg (Std.bind _) (funext fun r => ?_)
  cases r with
  | Err e => simp [widen_eq]
  | Ok r => simp only [sylvanite_ct.hide_ref, bind_tc_ok]; rfl

private theorem seed_of_spec (sk : Str) (h : num(digestBytes + 2) ≤ sk.length) :
    api.seed_of sk ⦃ s => bytesV s.val = ((bytesV sk.val).drop 2).take num(digestBytes) ⦄ := by
  unfold api.seed_of params.DIGEST_BYTES
  step as ⟨s, back, hs, hback⟩
  rw [add_lit num(digestBytes + 2)#usize (by simp), bind_tc_ok]
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ (by simpa using l1), h1]
  simp [bytesV, List.slice, List.map_take, List.map_drop]

section
variable {cx : params_ctx.Ctx} {n : Sizes} (Y : Ready cx) (Cl : Client cx n)

include Y in
private theorem load_eq (sk) : api.Server.load cx.s.id sk =
    via (server.load_sk cx sk) fun key => good (serverOf cx sk key) := by
  simp only [api.Server.load, Y.context, bind_tc_ok, via]
  refine congrArg (Std.bind _) (funext fun r => ?_)
  cases r with
  | Ok key =>
    simp [clone_vec core.clone.CloneU64 fun _ => rfl, to_vec_ok, good, serverOf, sylvanite_ct.hide_ref]
  | Err e => simp [widen_eq]

include Y in
private theorem gen_eq {seed d} (h : Same seed d) : api.generate cx.s.id seed =
    via (keygen.generate cx d) good := by
  simp only [api.generate, Y.context, bind_tc_ok, from_bytes_eq h, via]
  refine congrArg (Std.bind _) (funext fun r => ?_)
  cases r with
  | Ok key => rfl
  | Err e => simp [widen_eq]

include Y in
private theorem finish_eq (pk) {sk : Buf} {key} (e : server.load_sk cx sk.deref = .ok (.Ok key)) :
    api.finish cx.s.id pk sk = good (serverOf cx sk.deref key, pk) := by
  simp only [api.finish, load_eq Y, e, via_ok, good, bind_tc_ok, wiped]

private def hasId (kid : Words) : core.result.Result keygen.Key params_ctx.Error → Bool
  | .Ok key => decide (key.kid = kid)
  | .Err _ => false

include Cl in
private theorem owns_eq {srv : api.Server} (hc : srv.cx = cx) {pk r} (e : keygen.validate cx pk = .ok r) :
    api.Server.owns srv pk = .ok (hasId srv.key.key.kid r) := by
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists (make_ref_spec cx.s.id srv.key.key.kid)
  simp only [api.Server.owns, api.Server.key_ref, ea, hc, lift, sylvanite_ct.public_slice, bind_tc_ok, Cl.validate, e]
  cases r with
  | Err _ => simp [bad, hasId]
  | Ok key =>
    have : IsRef a cx.s.id key.kid ↔ key.kid = srv.key.key.kid := ⟨fun h => (h.inj ha).2, fun h => h ▸ ha⟩
    by_cases c : key.kid = srv.key.key.kid <;> simp [named, this, c, good, bad, ha, hasId]

include Y Cl in
private theorem check_eq {srv : api.Server} (hc : srv.cx = cx) (pk) : api.Server.check_public_key srv pk =
    via (keygen.validate cx pk) fun key =>
      if key.kid = srv.key.key.kid then good () else bad .InvalidKey := by
  obtain ⟨r, e⟩ := Y.total.validate pk
  simp only [api.Server.check_public_key, owns_eq Cl hc e, bind_tc_ok, e]
  cases r with
  | Err x => rw [Y.kinds.validate _ _ e, via_err]; rfl
  | Ok key => by_cases c : key.kid = srv.key.key.kid <;> simp [c, good, bad, hasId]

include Y Cl in
open Classical in
private theorem releases_eq {srv : api.Server} (hc : srv.cx = cx) (pk) : api.Server.releases srv pk =
    .ok (decide (api.Server.check_public_key srv pk = good ())) := by
  obtain ⟨r, e⟩ := Y.total.validate pk
  simp only [api.Server.releases, sylvanite_ct.public_slice, api.Server.check_public_key, owns_eq Cl hc e,
    bind_tc_ok]
  cases hasId srv.key.key.kid r <;> simp [good]

include Y Cl in
open Classical in
private theorem public_key_eq (srv : api.Server) (d) (hc : srv.cx = cx) (hl : num(digestBytes + 2) ≤ srv.sk.length)
    (hd : digestBytes d = ((bytesV srv.sk.val).drop 2).take num(digestBytes)) : api.Server.public_key srv =
      via (keygen.generate cx d) fun k =>
        if k.2 = srv.sk ∧ api.Server.check_public_key srv k.1.deref = good () then good k.1 else bad .Fault := by
  obtain ⟨seed, es, hs⟩ := WP.spec_imp_exists
    (seed_of_spec srv.sk.deref (by simpa only [Slice.length, deref_val] using hl))
  rw [deref_val, ← hd] at hs
  obtain ⟨r, eg⟩ := Y.total.generate d
  simp only [api.Server.public_key, es, hc, bind_tc_ok, gen_eq Y hs, eg]
  cases r with
  | Err x => simp [bad]
  | Ok k =>
    obtain ⟨pk, sk⟩ := k
    simp only [via_ok, good, bind_tc_ok]
    show (do let same ← api.same_bytes sk.deref srv.sk.deref; _) = _
    simp only [same_eq, bind_tc_ok, wiped, deref_inj, releases_eq Y Cl hc, decide_eq_true_eq]
    split_ifs <;> simp_all [good, bad]

include Y in
private theorem from_pair_eq (a b) : api.from_pair cx.s.id a b = Std.bind (api.twice a b) fun
    | .Ok k => Std.bind (server.load_sk cx k.2.deref) fun
      | .Ok key => good (serverOf cx k.2.deref key, k.1)
      | .Err _ => bad .Fault
    | .Err e => bad e := by
  unfold api.from_pair
  refine congrArg (Std.bind _) (funext fun r => ?_)
  cases r with
  | Err e => rfl
  | Ok k =>
    obtain ⟨pk, sk⟩ := k
    obtain ⟨r, e⟩ := Y.total.loadSk sk.deref
    show api.finish cx.s.id pk sk = _
    cases r with
    | Ok key => simp only [e, bind_ok]; exact finish_eq Y _ e
    | Err x => simp only [api.finish, load_eq Y, e, via_err, bad, bind_tc_ok, bind_ok, wiped]

include Y Cl in
open Classical in
private theorem last_step_eq (srv : api.Server) (pk ref) (hc : srv.cx = cx) : api.expecting srv pk ref =
    if IsRef ref cx.s.id srv.key.key.kid ∧ api.Server.check_public_key srv pk.deref = good () then
      good (srv, pk) else bad .Fault := by
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists (make_ref_spec cx.s.id srv.key.key.kid)
  have ea' : api.Server.key_ref srv = .ok a := by rw [api.Server.key_ref, hc]; exact ea
  have iff : a.to_slice = ref.to_slice ↔ IsRef ref cx.s.id srv.key.key.kid := by
    rw [Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]
    exact ⟨fun c => by rw [IsRef, ← c]; exact ha, fun c => by rw [ha.unique c]⟩
  simp only [api.expecting, ea', bind_tc_ok, erase_server, wiped, releases_eq Y Cl hc]
  simp only [lift, bind_tc_ok, same_eq, decide_eq_true_eq, iff]
  split_ifs <;> simp_all [good, bad]

end

variable {E : Env} {n : Sizes} (R : E.Refines) (G : E.Good) (Y : Ready E.cx)
  (L : Lengths E.cx n) (Cl : Client E.cx n)

include R G in
/-- A generated key loads, and its public key is valid under the server's id. -/
private theorem generated {d pk sk} (e : keygen.generate E.cx d = .ok (.Ok (pk, sk))) :
    ∃ srv key, server.load_sk E.cx sk.deref = .ok (.Ok srv) ∧ keygen.validate E.cx pk.deref = .ok (.Ok key) ∧
      key.kid = srv.key.kid ∧ digestBytes d = ((bytesV sk.val).drop 2).take num(digestBytes) := by
  obtain ⟨⟨a, k⟩, hk, hw, hpk, hsk⟩ := Computes.ok (spec_of_ok (R.generate d) e)
  have hc := Seeding.checkKey_keyGen G.supported G.pk G.detPk hk
  obtain ⟨rv, ev, -, hv⟩ := WP.spec_imp_exists (R.validate pk.deref)
  obtain ⟨key, rfl, hkey⟩ := (hv k.pk k.π hw (by rw [deref_val]; exact hpk)).of_some hc
  obtain ⟨rs, es, -, hl, -⟩ := WP.spec_imp_exists (R.loadSk sk.deref)
  obtain ⟨srv, rfl, hsrv⟩ := hl _ a k hk (by rw [deref_val]; exact hsk)
  refine ⟨srv, key, es, ev, digestV_inj (hkey.kid.trans hsrv.key.kid.symm), ?_⟩
  have l : (encD (digestV d)).length = num(digestBytes) := by rw [encD, length_bytes]; rfl
  rw [show bytesV sk.val = _ from hsk]
  unfold Env.skBytes Consts.encSk
  rw [header_eq E.wf]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  exact (List.take_left' l).symm

include R G Y in
private theorem generate_eq {seed d} (h : Same seed d) : api.Server.generate E.cx.s.id seed =
    via (keygen.generate E.cx d) fun k => via (server.load_sk E.cx k.2.deref) fun key =>
      good (serverOf E.cx k.2.deref key, k.1) := by
  obtain ⟨r, e⟩ := Y.total.generate d
  simp only [api.Server.generate, gen_eq Y h, e]
  cases r with
  | Ok k =>
    obtain ⟨srv, -, e1, -⟩ := generated R G (pk := k.1) (sk := k.2) e
    simp only [via_ok, good, bind_tc_ok, e1]
    exact finish_eq Y _ e1
  | Err e => simp [bad]

include R in
private theorem again_eq {srv req info st st' r} (h : IsServer E.cx srv)
    (e : server.blind_evaluate E.cx { srv.key with st } info req = .ok (.Ok r)) :
    Std.bind (api.Server.again { srv with key := { srv.key with st }, second := st' } req info) good =
      via (server.blind_evaluate E.cx { srv.key with st := st' } info req) good := by
  obtain ⟨sk, key, c, el, rfl⟩ := h
  obtain ⟨k, hk, -⟩ := (spec_of_ok (R.loadSk sk) el).1 key rfl
  rcases both E hk.key info req with h | ⟨ct, u, v, h1, h2⟩
  · cases ok_injective ((h st key.ek).symm.trans e)
  · rw [h2 _ rfl rfl]
    refine Eq.trans ?_ (congrArg (via · good) (h1 st' key.ek)).symm
    show _ = Std.bind (Std.bind _ _) _
    refine Eq.trans ?_ (bind_assoc_eq ..).symm
    exact congrArg (Std.bind _) (funext fun r => by simp [good])

include R G Y Cl in
open Classical in
private theorem expecting_eq (seed ref) : api.Server.from_seed_expecting E.cx.s.id seed ref =
    Std.bind (api.Server.generate E.cx.s.id seed) fun
      | .Ok k => if IsRef ref E.cx.s.id k.1.key.key.kid then good k else bad .Fault
      | .Err e => bad e := by
  obtain ⟨d, h⟩ := exists_same seed
  obtain ⟨r, e⟩ := Y.total.generate d
  simp only [api.Server.from_seed_expecting, generate_eq R G Y h, e]
  cases r with
  | Err x => simp [bad]
  | Ok k =>
    obtain ⟨pk, sk⟩ := k
    obtain ⟨srv, key, e1, e2, hk, -⟩ := generated R G e
    simp only [via_ok, e1, good, bind_tc_ok, bind_ok]
    refine (last_step_eq Y Cl _ pk ref rfl).trans ?_
    have : api.Server.check_public_key (serverOf E.cx sk.deref srv) pk.deref = good () := by
      rw [check_eq Y Cl rfl, e2, via_ok]; exact if_pos hk
    simp only [this, and_true, good]

include R Y L in
private theorem blind_evaluate_eq (srv req info) (h : IsServer E.cx srv) :
    api.Server.blind_evaluate srv req info = via (server.blind_evaluate E.cx srv.key info req) good := by
  have h' := h
  obtain ⟨sk, key, c, e, rfl⟩ := h
  obtain ⟨r, er⟩ := Y.total.blindEvaluate sk key info req e
  obtain ⟨lo, e1, h1⟩ := WP.spec_imp_exists L.minReq
  obtain ⟨hi, e2, h2⟩ := WP.spec_imp_exists L.maxReq
  have ce := checked_eq (srv := ⟨E.cx, key, key.st, ⟨sk⟩, c⟩) req info e1 e2
  dsimp only at ce
  show api.Server.blind_evaluate ⟨E.cx, key, key.st, ⟨sk⟩, c⟩ req info =
    via (server.blind_evaluate E.cx key info req) good
  have whole : ¬ Damaged ⟨E.cx, key, key.st, ⟨sk⟩, c⟩ := h'.whole
  rw [ce, if_neg whole, er]
  cases r with
  | Err x => rw [Y.kinds.blindEvaluate _ _ _ _ er, via_err, via_err]; split <;> rfl
  | Ok r =>
    have l := L.request sk key info req r e er
    rw [if_pos ⟨h1 ▸ l.1, h2 ▸ l.2.1⟩, via_ok, via_ok]
    split; swap; · rfl
    have ag : Std.bind (api.Server.again ⟨E.cx, key, key.st, ⟨sk⟩, c⟩ req info) good =
        via (server.blind_evaluate E.cx key info req) good :=
      by simpa only [serverOf] using again_eq R (st := key.st) (st' := key.st) (r := r) h' (by simpa only [serverOf] using er)
    rw [er, via_ok] at ag
    obtain ⟨o, eo, e'⟩ := of_bind ag
    cases ok_injective e'
    rw [eo, bind_ok, conclude_eq, if_pos ⟨whole, rfl⟩]

include R G Y L Cl in
private theorem public_key_again (seed srv pk) (h : api.Server.generate E.cx.s.id seed = good (srv, pk)) :
    api.Server.public_key srv = good pk := by
  obtain ⟨d, hd⟩ := exists_same seed
  obtain ⟨r, eg⟩ := Y.total.generate d
  rw [generate_eq R G Y hd, eg] at h
  cases r with
  | Err x => rw [via_err] at h; cases ok_injective h
  | Ok k =>
    obtain ⟨pk', sk⟩ := k
    obtain ⟨s, key, e1, e2, hk, hseed⟩ := generated R G eg
    simp only [via_ok, e1] at h
    cases ok_injective h
    have l := L.loadSk _ _ e1
    rw [public_key_eq Y Cl (serverOf E.cx sk.deref s) d rfl (show num(digestBytes + 2) ≤ sk.deref.length by omega)
      (by rw [hseed, ← deref_val sk]; rfl), eg, via_ok, if_pos]
    refine ⟨(mk_deref sk).symm, ?_⟩
    rw [check_eq Y Cl rfl, e2, via_ok]; exact if_pos hk

include R G Y L Cl in
theorem server_of : Server E.cx where
  load := load_eq Y
  generate _ _ := generate_eq R G Y
  fromSeed seed := by
    obtain ⟨d, h⟩ := exists_same seed
    obtain ⟨r, e⟩ := Y.total.generate d
    simp only [api.Server.from_seed, api.Server.generate, gen_eq Y h, e, sylvanite_ct.hide_ref, bind_tc_ok]
    cases r <;> simp [good, bad, api.from_pair, twice_eq]
  fromSeedExpecting := expecting_eq R G Y Cl
  agreed := agreed_eq
  twice := twice_eq
  fromPair := from_pair_eq Y
  expecting := last_step_eq Y Cl
  skip _ := rfl
  toBytes _ := clone_vec core.clone.CloneU8 (fun _ => rfl) _
  keyRef srv h := by
    obtain ⟨sk, key, c, -, rfl⟩ := h
    exact make_ref_spec ..
  blindEvaluate := blind_evaluate_eq R Y L
  checked srv req info lo hi hc e1 e2 := by rw [← hc] at e1 e2 ⊢; exact checked_eq req info e1 e2
  damaged := damaged_spec
  settle := settle_eq
  conclude := conclude_eq
  again srv req info st st' r h e := again_eq R h e
  evaluate srv x info r hc e := by
    simp only [api.Server.evaluate, api.evaluate, hc, e, bind_tc_ok]
    cases r with
    | Err x => simp [widen_eq]
    | Ok d => step with to_bytes_spec as ⟨b, hb⟩; exact ⟨b, rfl, hb⟩
  evaluationKey srv hc := by rw [api.Server.evaluation_key, hc]
  checkPublicKey srv pk h := by
    obtain ⟨sk, key, c, -, rfl⟩ := h
    exact check_eq Y Cl rfl pk
  publicKey := public_key_eq Y Cl
  publicKeyValid srv h := by
    obtain ⟨sk, key, c, e, rfl⟩ := h
    have l := L.loadSk _ _ e
    obtain ⟨seed, -, hs⟩ := WP.spec_imp_exists (seed_of_spec sk (by omega))
    obtain ⟨d, hd⟩ := exists_same seed
    obtain ⟨r, eg⟩ := Y.total.generate d
    rw [public_key_eq Y Cl { serverOf E.cx sk key with check := c } d rfl (show num(digestBytes + 2) ≤ sk.length by omega) (hd.symm.trans hs), eg]
    cases r with
    | Err x => rw [via_err, bad, WP.spec_ok]; nofun
    | Ok k =>
      rw [via_ok]
      split
      · rename_i c; rw [good, WP.spec_ok]; rintro _ ⟨⟩; exact c.2
      · rw [bad, WP.spec_ok]; nofun
  publicKeyAgain := public_key_again R G Y L Cl

end Sylvanite.Impl.Api
