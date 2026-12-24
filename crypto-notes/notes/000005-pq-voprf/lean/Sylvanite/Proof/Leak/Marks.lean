import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Traced.Marks
import Meta.Quiet
import Sylvanite.Proof.Leak.Code.Top
import Sylvanite.Spec.Leak.Ideal
import Sylvanite.Proof.Impl.HashInst
/-! In each suite, each call of api.rs returns and declassifies the words of Spec/Leak. -/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
namespace Sylvanite.LeakCode
open Impl Api Leak Classical Nizk Consts Suites
open Leak.Of.sylvanite_core hiding api.same_bytes.tr

section
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

theorem Declassifies.of {α} {m : Result α} {t dm w} (h : D [] m t dm) (r : Returns m) (e : dm = .ok w) :
    Declassifies m t w :=
  ⟨r, r.elim fun _ ha => Result.ok_injective ((h.run ha).symm.trans e)⟩

theorem returns {α} {m : Result α} {P : α → Prop} (h : m ⦃ a => P a ⦄) : Returns m :=
  (WP.spec_imp_exists h).imp fun _ => And.left

theorem ShowsAs.said {E : Env} {α} {c : E.Z.M (Shown × α)} {dm} (h : ShowsAs E.H c dm) : dm = .ok (said E c) := by
  obtain ⟨d, e, o, ho, rfl⟩ := WP.spec_imp_exists h
  rw [e, LeakCode.said, ho]; rfl

theorem silent {d} (q : Quiet d) : Silent d where
  deriveSeed _ _ _ := (good.sylvanite_core.api.derive_seed_8 d _ _ _ q).quiet
  eraseSession _ := (good.sylvanite_core.api.Session.erase _).quiet
  eraseServer _ := (good.sylvanite_core.api.Server.erase _).quiet
  eraseEvaluator _ := (good.sylvanite_core.api.Evaluator.erase _).quiet
  toBytes _ := (good.sylvanite_core.api.Server.to_bytes _).quiet
  keyRef _ := (good.sylvanite_core.api.Server.key_ref _).quiet
  evaluatorRef _ := (good.sylvanite_core.api.Evaluator.key_ref _).quiet
  skip _ := (good.sylvanite_core.api.Server.skip_fault_check _).quiet
  evaluationKey _ := (good.sylvanite_core.api.Server.evaluation_key _).quiet
  sameBytes a b := .of (api.same_bytes.dec.sound a b) ⟨_, same_bytes_eq a b⟩ <| by
    split
    · rw [same_dec a b ‹_›, Words.bit]; by_cases h : a = b <;> simp [h]
    · unfold api.same_bytes.dec; dsimp only; rw [if_pos (by scalar_tac)]

section
variable {E : Env} {L : E.N.Shows} {n} {d} (q : Quiet d) (R : E.Refines) (C : CoreShows E L) (A : ApiShows E.cx)
  (Cl : Client E.cx n) (S : Server E.cx) (Ev : Evaluator E.cx) (T : Total E.cx.s.id) (cm : Common)

include S in
theorem server_total {srv} (h : IsServer E.cx srv) : IsSrv E.cx.s.id srv := by
  obtain ⟨sk, key, check, e, rfl⟩ := h
  refine ⟨serverOf E.cx sk key, .inl ⟨sk, by rw [S.load, e, via_ok]⟩, ?_⟩
  cases check
  · exact .inr (S.skip _)
  · exact .inl rfl

include q S T in
theorem owns_dec {srv pk r} (h : IsServer E.cx srv) (hr : IsRef r E.cx.s.id srv.key.key.kid) :
    api.Server.owns.dec srv pk = .ok (checking E d pk r) := by
  obtain ⟨k, ek, hk⟩ := WP.spec_imp_exists (S.keyRef srv h)
  obtain rfl := hk.unique hr
  have hc : srv.cx = E.cx := by obtain ⟨_, _, _, -, rfl⟩ := h; rfl
  obtain ⟨v, ev⟩ := T.validate pk k
  simp [api.Server.owns.dec, ek, hc, lift, sylvanite_ct.public_slice, checking, entry, Word.word,
    (api.PublicKey.validate.dec.sound_8 d _ _ _ q).run ev]

include R C A in
theorem generate_dec {seed s} (h : Same seed s) :
    api.Server.generate.dec E.cx.s.id seed = .ok (said E (keyGen L (digestV s)) ++ thenLoad E (digestV s) []) ∧
    api.Server.from_seed.dec E.cx.s.id seed =
      .ok (said E (keyGen L (digestV s)) ++ said E (keyGen L (digestV s)) ++ thenLoad E (digestV s) [[1]]) := by
  obtain ⟨r, e, o, ho, hm⟩ := WP.spec_imp_exists (R.generate s)
  have g := (C.generate s).said
  rw [thenLoad, thenLoad, ho]
  match r, o, hm with
  | .Err x, none, _ => simpa using A.generateErr seed s x _ h e g
  | .Ok k, some (a, k'), hm =>
    obtain ⟨l, el, hl⟩ := WP.spec_imp_exists (C.loadSk k.2.deref _ a k' ho (by rw [deref_val]; exact hm.2.2))
    simpa only [Option.join_some, Option.elim_some, loading, hl, Option.getD_some, List.nil_append, List.append_assoc]
      using A.generateOk seed s k _ l h e g el

include S in
theorem generated_server {seed srv pk} (h : api.Server.generate E.cx.s.id seed = good (srv, pk)) :
    ∀ s, Same seed s → IsServer E.cx srv ∧ keygen.generate E.cx s = .ok (.Ok (pk, srv.sk)) := by
  intro s hs
  rw [S.generate _ _ hs] at h
  obtain ⟨k | _, e0, h⟩ := Leak.bind_eq_ok (m := keygen.generate E.cx s) h
  · obtain ⟨_ | _, e, h⟩ := Leak.bind_eq_ok (m := server.load_sk E.cx _) h
    · cases Result.ok_injective h; exact ⟨⟨_, _, true, e, rfl⟩, by rw [e0]; simp [serverOf, slice_deref]⟩
    · cases Result.ok_injective h
  · cases Result.ok_injective h

include q R C A Cl S Ev T cm in
theorem marks : Marks E L d where
  generate seed s h := .of (api.Server.generate.dec.sound_8 d _ _ q) (T.generate seed).1 (generate_dec R C A h).1
  fromSeed seed s h := .of (api.Server.from_seed.dec.sound_8 d _ _ q) (T.generate seed).2.1 (generate_dec R C A h).2
  expecting seed r := by
    obtain ⟨g, e⟩ := (T.generate seed).1
    have eg := (api.Server.generate.dec.sound_8 d _ _ q).run e
    refine ⟨g, e, .of (api.Server.from_seed_expecting.dec.sound_8 d _ _ _ q) ((T.generate seed).2.2 r) ?_⟩
    match g, e with
    | .Err x, e => simp [api.Server.from_seed_expecting.dec, e, eg]
    | .Ok (srv, pk), e =>
      obtain ⟨s, hs⟩ := digest_of seed
      have hv := (generated_server S e s hs).1
      obtain ⟨k, -, hk⟩ := WP.spec_imp_exists (S.keyRef srv hv)
      rw [A.expecting seed r srv pk _ _ e eg (owns_dec q S T hv hk)]
      dsimp only
      split
      · rw [hk.unique ‹_›]; rfl
      · rfl
  load b seed a k h hb := by
    obtain ⟨l, el, hl⟩ := WP.spec_imp_exists (C.loadSk b seed a k h hb)
    exact .of (api.Server.load.dec.sound_8 d _ _ q) (T.load b) (by rw [A.load, el, loading, hl]; rfl)
  loadEk b kid k h := by
    obtain ⟨l, el, rfl⟩ := WP.spec_imp_exists (C.loadEk b kid k h)
    exact .of (api.Evaluator.load.dec.sound _ _) (T.evaluator b).1 (by rw [A.loadEk, el])
  checkPublicKey srv pk r h hr := .of (api.Server.check_public_key.dec.sound_8 d _ _ q)
    ((T.server _ (server_total S h)).2.2.2.2.1 pk) (owns_dec q S T h hr)
  publicKey seed s srv pk r h e hr := by
    obtain ⟨hv, eg⟩ := generated_server S e s h
    obtain ⟨_, e', o, ho, hm⟩ := WP.spec_imp_exists (R.generate s)
    cases Result.ok_injective (eg.symm.trans e')
    obtain _ | k := o
    · exact hm.elim
    have e48 : ∀ x, (encD x).length = num(digestBytes) := fun x => by simp [encD, Hash.length_bytes]
    have hb : bytesV srv.sk.val = _ := hm.2.2
    have hc : srv.cx = E.cx := by obtain ⟨_, _, _, -, rfl⟩ := hv; rfl
    refine .of (api.Server.public_key.dec.sound_8 d _ q) (T.server _ (server_total S hv)).2.1
      (A.publicKey srv s pk _ _ hc ?_ ?_ eg (C.generate s).said (owns_dec q S T hv hr))
    · have := congrArg List.length hb
      simp only [bytesV, List.length_map, Env.skBytes, Consts.encSk, Consts.header, List.length_append, e48] at this
      simp only [alloc.vec.Vec.length]; omega
    · rw [hb]
      simp only [Env.skBytes, Consts.encSk, Consts.header, List.append_assoc, List.cons_append, List.nil_append,
        List.drop_succ_cons, List.drop_zero]
      rw [List.take_left' (e48 _)]; rfl
  blind key ck xs info rnd s hk h := by
    refine .of (api.PublicKey.blind.dec.sound_8 d _ _ _ _ q) ?_ ((A.blind _ _ _ _ s h).trans (C.blind _ _ _ _ _ hk).said)
    rw [Cl.blind _ _ _ _ s h]
    exact via_returns (returns (R.blind key ck info xs s hk)) fun _ _ => ⟨_, rfl⟩
  finalize key st cs resp h := by
    obtain ⟨r, e⟩ := returns (R.finalize st cs resp h)
    obtain ⟨r', e', -⟩ := Cl.finalize key st resp r e
    obtain ⟨w, ew, o, ho, rfl⟩ := WP.spec_imp_exists (C.finalize st cs resp h)
    have : api.PublicKey.finalize.dec ⟨E.cx, key⟩ ⟨E.cx.s.id, false, st⟩ resp = _ := (A.finalize ..).trans (by simpa using ew)
    simp only [ho, Option.join_some]
    exact ⟨.of (api.PublicKey.finalize.dec.sound_8 d _ _ _ q) ⟨_, e'⟩ this,
      .of (api.PublicKey.finalize_one.dec.sound_8 d _ _ _ q) ⟨_, cm.finalizeOne _ _ _ _ _ e'⟩ this⟩
  spent key s resp h := by
    have e := cm.spent ⟨E.cx, key⟩ s resp h
    have : api.PublicKey.finalize.dec ⟨E.cx, key⟩ s resp = _ := (A.finalize ..).trans (if_pos h)
    exact ⟨.of (api.PublicKey.finalize.dec.sound_8 d _ _ _ q) ⟨_, e⟩ this,
      .of (api.PublicKey.finalize_one.dec.sound_8 d _ _ _ q) ⟨_, cm.finalizeOne _ _ _ _ _ e⟩ this⟩
  blindEvaluate srv req info lo hi h el eh := by
    obtain ⟨r, e⟩ := ((T.server _ (server_total S h)).2.2.2.2.2 req info).1
    have e1 := e
    rw [S.blindEvaluate _ _ _ h] at e1
    obtain ⟨r0, e0, -⟩ := Leak.bind_eq_ok (m := server.blind_evaluate E.cx srv.key info req) e1
    unfold server.blind_evaluate at e0
    obtain ⟨o, eo, -⟩ := Leak.bind_eq_ok e0
    exact ⟨r, e, Result.ok_injective (((api.Server.blind_evaluate.dec.sound_8 d _ _ _ q).run e).symm.trans
      (A.blindEvaluate srv req info r _ h e ((server.verify_request.dec.sound_8 d _ _ _ _ q).run eo) lo hi el eh))⟩
  evaluate srv k x info hc h := by
    obtain ⟨r, e⟩ := returns (R.evaluate _ _ _ info x h)
    exact .of (api.Server.evaluate.dec.sound_8 d _ _ _ q) (returns (S.evaluate srv x info r hc e))
      ((A.evaluate _ _ _ hc).trans (C.evaluate _ _ _ _ h).said)
  evaluator ek k x info h := by
    obtain ⟨r, e⟩ := returns (R.evaluate _ _ _ info x h)
    exact .of (api.Evaluator.evaluate.dec.sound_8 d _ _ _ q) (returns (Ev.evaluate ek x info r e))
      ((A.evaluator ..).trans (C.evaluate _ _ _ _ h).said)
  verify ek k x info out hl h := by
    obtain ⟨r, e⟩ := returns (R.evaluate _ _ _ info x h)
    exact .of (api.Evaluator.verify.dec.sound_8 d _ _ _ _ q) (returns (Ev.verify ek x info out r hl e))
      ((A.verify ..).trans (C.verify _ _ _ _ _ h).said)
end

theorem marked_of {s n} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k}
    (w : Shows s C h f) (a : Api.Refines s n) (T : Total s.id) {d} (q : Quiet d) : Marked s C h f d := by
  obtain ⟨cx, e, rfl, wf, L, R, Cs, A, -⟩ := w
  obtain ⟨cx', e', -, -, -, Cl, S, Ev⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  exact ⟨cx, e, rfl, wf, L, R, silent q, marks (E := L.env) q R Cs A Cl S Ev T api_common⟩

protected theorem _root_.Sylvanite.SuiteId.marked (s : SuiteId) {d} (q : Quiet d) : Marked s.rust s.C s.fits s.proofFits d :=
  marked_of s.codeShows s.api s.api_noPanic q
end

attribute [local instance] Hashing.shake
/-! The library's SHAKE256. -/
protected theorem _root_.Sylvanite.SuiteId.shipped_marks (s : SuiteId) : Marked s.rust s.C s.fits s.proofFits Of.shake.tr :=
  s.marked quiet_shake
end Sylvanite.LeakCode
