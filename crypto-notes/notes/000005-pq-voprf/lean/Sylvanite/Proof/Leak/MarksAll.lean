import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Traced.MarksAll
import Sylvanite.Proof.Leak.Marks
import Sylvanite.Proof.Leak.Verifiers
/-! Proofs of `Helpers` and `MarksAll`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.LeakCode
open Impl Api Leak Classical Nizk Consts Suites Words
open Leak.Of.sylvanite_core hiding api.same_bytes.tr
section
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

theorem Reveals.of {α} {m : Result α} {t dm w} (h : D [] m t dm) (e : dm = .ok w) : Reveals m t w :=
  fun r => (Declassifies.of h r e).2

theorem bit_decide (p : Prop) [Decidable p] : [[(decide p).toNat]] = bit p := bit_of decide_eq_true_iff

theorem same_words (a b : Buf) :
    api.same_bytes.dec a.deref b.deref = .ok (if a.length = b.length then bit (a = b) else []) := by
  have l : ∀ v : Buf, v.deref.length = v.length := fun v => by simp only [Slice.length, deref_val]
  split
  · rw [same_dec _ _ (by rwa [l, l]), bit_decide]
    exact congrArg (fun p => Result.ok (bit p)) (propext ⟨deref_inj, fun h => h ▸ rfl⟩)
  · have := l a; have := l b
    unfold api.same_bytes.dec; dsimp only; rw [if_pos (by scalar_tac)]

theorem pair_words (a b : Buf × Buf) : api.same_pair.dec a b = .ok (pairWords a b) := by
  obtain ⟨p, s⟩ := a; obtain ⟨p', s'⟩ := b
  unfold api.same_pair.dec pairWords
  simp only [uncurry]
  split
  · rw [if_neg (by scalar_tac)]
  split
  · rw [if_neg (by scalar_tac)]
  have h1 : p.length = p'.length := by scalar_tac
  have h2 : s.length = s'.length := by scalar_tac
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists (gather_spec p.deref p'.deref 0#u8 (by simpa only [Slice.length, deref_val] using h1))
  obtain ⟨y, e', hy⟩ := WP.spec_imp_exists (gather_spec s.deref s'.deref x (by simpa only [Slice.length, deref_val] using h2))
  rw [e, bind_tc_ok, e', bind_tc_ok, if_pos ⟨h1, h2⟩, bit_decide]
  refine congrArg (fun p => Result.ok (bit p)) (propext ?_)
  rw [hy, hx, Prod.mk.injEq]
  exact ⟨fun h => ⟨deref_inj h.1.2, deref_inj h.2⟩, fun h => ⟨⟨rfl, h.1 ▸ rfl⟩, h.2 ▸ rfl⟩⟩

theorem helpers {d} (q : Quiet d) : Helpers d where
  settle a b := .of (api.settle.dec.sound a b) (same_words a b)
  damaged s := .of (api.Server.damaged.dec.sound s) (by rw [LeakCode.damaged_dec, bit_decide, copyWords])
  conclude s a b := .of (api.Server.conclude.dec.sound s a b) (by
    simp only [api.Server.conclude.dec, LeakCode.damaged_dec, bit_decide, damaged_eq, bind_tc_ok, copyWords, decide_eq_true_eq]
    by_cases d : Damaged s
    · simp [d]
    · simp only [d, if_false, api.settle.dec, same_words, bind_tc_ok])
  early s req info lo hi h el eh := .of (api.Server.blind_evaluate.dec.sound_8 d _ _ _ q) (by
    simp only [api.Server.blind_evaluate.dec, el, eh, LeakCode.damaged_dec, bit_decide, damaged_eq, bind_tc_ok, copyWords, h,
      decide_true, if_true]
    split
    · rw [if_neg (by scalar_tac)]
    split
    · rw [if_neg (by scalar_tac)]
    rw [if_pos (by scalar_tac : lo.val ≤ req.length ∧ req.length ≤ hi.val)])
  agreed a b := .of (api.agreed.dec.sound a b) (pair_words a b)
  twice a b := .of (api.twice.dec.sound a b) (by cases a <;> cases b <;> first | rfl | exact pair_words ..)
  finish id pk sk r := by
    obtain ⟨a, e⟩ := r
    have e1 := e
    unfold api.finish at e1
    obtain ⟨o, eo, -⟩ := Leak.bind_eq_ok e1
    exact Result.ok_injective (((api.finish.dec.sound_8 d _ _ _ q).run e).symm.trans
      ((api.Server.load.dec.sound_8 d _ _ q).run eo))
  unknown id h seed r b := by
    have c : api.context id = .ok none := by simp [api.context, h]
    have g : ∀ s, api.generate id s = .ok (.Err .KeyGen) := fun s => by simp [api.generate, c]
    have g' : ∀ s, api.generate.dec id s = .ok [] := fun s => by simp [api.generate.dec, c]
    have G : api.Server.generate.dec id seed = .ok [] := by simp [api.Server.generate.dec, g, g']
    refine ⟨.of (api.Server.generate.dec.sound_8 d _ _ q) G, .of (api.Server.from_seed.dec.sound_8 d _ _ q) ?_,
      .of (api.Server.from_seed_expecting.dec.sound_8 d _ _ _ q) ?_,
      .of (api.Server.load.dec.sound_8 d _ _ q) (by simp [api.Server.load.dec, c]),
      .of (api.Evaluator.load.dec.sound _ _) (by simp [api.Evaluator.load.dec, c])⟩
    · simp [api.Server.from_seed.dec, api.from_pair.dec, g, g', sylvanite_ct.hide_ref, api.twice.dec, api.twice]
    · simp [api.Server.from_seed_expecting.dec, G, api.Server.generate, g]

theorem load_words (E : Env) (b : Slice U8) (h seed n dp kid) (lh : h.length = 2)
    (e : bytesV b.val = h ++ encD seed ++ [n] ++ encD dp ++ encD kid) :
    server.load_sk.dec E.cx b ⦃ w => w = loadWords E h seed n dp kid ⦄ := by
  have hl : b.val.length = num(3 * digestBytes + 3) := by rw [← length_bytesV, e]; simp [length_encD, lh]
  have hh : (bytesV b.val).take 2 = h := by rw [e]; simp only [List.append_assoc]; exact List.take_left' lh
  unfold server.load_sk.dec params.SK_BYTES loadWords params.DIGEST_BYTES
  dsimp only
  rw [if_neg (by scalar_tac)]
  step with header_ok_dec E.wf as ⟨d0, hd0⟩
  rw [if_neg (by scalar_tac), hh] at hd0
  step with header_ok_spec E.wf as ⟨o, ho⟩
  rw [hh] at ho
  by_cases c : h = E.C.header
  swap
  · rw [if_neg (mt ho.1 c), if_pos c, WP.spec_ok, hd0, List.append_nil]
  rw [if_pos (ho.2 c), if_neg (not_not.2 c)]
  rw [add_lit num(digestBytes + 2)#usize (by simp), bind_tc_ok, sub_lit num(2 * digestBytes + 3)#usize (by simp), bind_tc_ok]
  step as ⟨s, hs, ls⟩
  step with read_digest s (by simpa using ls) as ⟨o1, six1⟩
  obtain ⟨w1, rfl, lw1, hw1⟩ := six1
  dsimp only
  rw [add_lit num(digestBytes + 3)#usize (by simp), bind_tc_ok]
  step as ⟨s1, hs1, ls1⟩
  step with read_digest s1 (by simpa using ls1) as ⟨o2, six2⟩
  obtain ⟨w2, rfl, lw2, hw2⟩ := six2
  step as ⟨s2, hs2, ls2⟩
  step with read_digest s2 (by simpa using ls2) as ⟨o3, six3⟩
  obtain ⟨w3, rfl, lw3, hw3⟩ := six3
  step with digest_at6 w1 _ lw1 hw1 as ⟨sd, hsd⟩
  step as ⟨i1, hi1⟩
  simp only [Std.lift, bind_tc_ok]
  step with attempt_seed_spec E.wf as ⟨σ, hσ⟩
  have eσ : digestV σ = E.sigmaOf (digestV sd) i1.val := by rw [hσ]; simp [Env.sigmaOf]
  have sp := split_sk b.val hl
  rw [hh, ← show s.val = b.val.slice 2 num(digestBytes + 2) from hs, ← show s1.val = b.val.slice num(digestBytes + 3) num(2 * digestBytes + 3) from hs1,
    ← show s2.val = b.val.slice num(2 * digestBytes + 3) num(3 * digestBytes + 3) from hs2, ← show i1 = b.val[num(digestBytes + 2)] from hi1, ← hsd] at sp
  have e' := sp.symm.trans e
  have l2 : (bytesV s2.val).length = num(digestBytes) := by rw [length_bytesV]; simpa using ls2
  have l1 : (bytesV s1.val).length = num(digestBytes) := by rw [length_bytesV]; simpa using ls1
  obtain ⟨e', c3⟩ := List.append_inj' e' (by rw [l2]; exact (length_encD _).symm)
  obtain ⟨e', c2⟩ := List.append_inj' e' (by rw [l1, length_encD])
  obtain ⟨e', c1⟩ := List.append_inj' e' rfl
  obtain rfl := key_encD_inj (List.append_cancel_left e')
  obtain rfl := List.singleton_injective c1
  rw [show E.sigmaOf (digestV sd) i1.bv.toNat = digestV σ from eσ.symm]
  step with draw_dec E as ⟨d1, hd1⟩
  step with draw_spec E as ⟨od, hd⟩
  cases eA : expandA E.C (rhoOf E.C (digestV σ)) with
  | none =>
    rw [eA] at hd
    subst hd
    simp [hd0, hd1]
  | some A =>
    rw [eA] at hd
    obtain ⟨dr, rfl, hd⟩ := hd
    step with put_body_spec E dr.body hd.body as ⟨w, hw⟩
    step with digest_at6 w2 _ lw2 hw2 as ⟨dp', hdp⟩
    step with key_id_spec E.wf as ⟨kid', hk⟩
    have ek : digestV kid' = E.kidOf (E.pkOf (digestV σ) A) dp := by
      rw [hk, deref_val, hw, ← key_encD_inj (hdp.trans c2)]; rfl
    step with digest_at6 w3 _ lw3 hw3 as ⟨kd, hkd⟩
    step with digest_eq_dec as ⟨d3, hd3⟩
    step with digest_eq_spec as ⟨b1, hb1⟩
    rw [ek, key_encD_inj (hkd.trans c3)] at hd3 hb1
    by_cases k : E.kidOf (E.pkOf (digestV σ) A) dp = kid
    · rw [if_pos (hb1.2 k)]
      step with k2_dec E dr hd (smallKey_keyCoins _) as ⟨d4, hd4⟩
      simp only [hd0, hd1, hd3, hd4, Option.elim_some, if_neg (not_not.2 k), List.append_assoc]
      rfl
    · rw [if_neg (mt hb1.1 k), WP.spec_ok]
      simp only [hd0, hd1, hd3, Option.elim_some, if_pos k, List.append_assoc, List.append_nil]

theorem loadEk_words (E : Env) (b : Slice U8) : server.load_ek.dec E.cx b ⦃ w => w =
    if b.length ≠ num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1) then [] else bit ((bytesV b.val).take 2 = E.C.header) ++
      if (bytesV b.val).take 2 = E.C.header then elements E.P (E.P.e + 1) ((bytesV b.val).drop num(digestBytes + 2)) else [] ⦄ := by
  have h := E.wf
  have he := h.num.small.2.2.2.2.1
  have ht := h.num.tau
  unfold server.load_ek.dec params.DIGEST_BYTES params.FP_BYTES
  step as ⟨o, ho⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  by_cases lb : b.val.length = num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1)
  swap
  · rw [if_pos (by scalar_tac), if_pos lb, WP.spec_ok]
  rw [if_neg (by scalar_tac), if_neg (not_not.2 lb)]
  step with header_ok_dec h as ⟨d0, hd0⟩
  rw [if_neg (by scalar_tac)] at hd0
  step with header_ok_spec h as ⟨c, hc⟩
  by_cases hh : (bytesV b.val).take 2 = E.C.header
  swap
  · rw [if_neg (mt hc.1 hh), if_neg hh, WP.spec_ok, hd0, List.append_nil]
  rw [if_pos (hc.2 hh), if_pos hh]
  step as ⟨s, s1, s2⟩
  step with read_digest s (by scalar_tac) as ⟨o1, six⟩
  obtain ⟨w, rfl, -⟩ := six
  dsimp only
  step as ⟨s', t1, t2⟩
  have es' : bytesV s'.val = (bytesV b.val).drop num(digestBytes + 2) := by
    simp [t1, bytesV, List.slice, ho, List.map_take, List.map_drop, lb]
  step with get_fps_dec h s' E.cx.s.tau (by scalar_tac) as ⟨d1, hd1⟩
  rw [hd0, hd1, es', ht]

theorem ok_of {α} {m : Result α} {w} (h : m ⦃ a => a = w ⦄) : m = .ok w := by
  obtain ⟨a, e, rfl⟩ := WP.spec_imp_exists h; exact e

theorem marksAll {E : Env} {L : E.N.Shows} {d} (q : Quiet d) (R : E.Refines) (C : CoreShows E L) (A : ApiShows E.cx)
    (S : Server E.cx) (T : Total E.cx.s.id) (hc : api.context E.cx.s.id = .ok (some E.cx))
    (len : ∀ b key, server.load_sk E.cx b = .ok (.Ok key) → b.length = num(3 * digestBytes + 3)) : MarksAll E L d where
  loadLength b h := .of (api.Server.load.dec.sound_8 d _ _ q) (T.load b) <| by
    rw [A.load]; unfold server.load_sk.dec params.SK_BYTES params.DIGEST_BYTES; dsimp only; rw [if_pos (by scalar_tac)]
  load b h seed n dp kid lh e := .of (api.Server.load.dec.sound_8 d _ _ q) (T.load b)
    ((A.load b).trans (ok_of (load_words E b h seed n dp kid lh e)))
  loadEk b := .of (api.Evaluator.load.dec.sound _ _) (T.evaluator b).1 ((A.loadEk b).trans (ok_of (loadEk_words E b)))
  publicKey srv s r hv hr hs := by
    obtain ⟨g, eg, o, ho, hm⟩ := WP.spec_imp_exists (R.generate s)
    refine ⟨g, eg, .of (api.Server.public_key.dec.sound_8 d _ q) (T.server _ (server_total S hv)).2.1 ?_⟩
    have hx : srv.cx = E.cx := by obtain ⟨_, _, _, -, rfl⟩ := hv; rfl
    have hl : srv.sk.length = num(3 * digestBytes + 3) := by
      obtain ⟨sk, key, _, e, rfl⟩ := hv
      exact len sk key e
    obtain ⟨seed, es, h⟩ := WP.spec_imp_exists
      (seed_of_bytes srv.sk.deref (by have : srv.sk.val.length = num(3 * digestBytes + 3) := hl; simp only [Slice.length, deref_val]; omega))
    rw [deref_val, ← hs] at h
    simp only [api.Server.public_key.dec, es, hx, bind_tc_ok, api_gen_dec hc h, api_gen_eq hc h eg, (C.generate s).said]
    match g, o, hm with
    | .Err x, _, _ => simp [bad]
    | .Ok (pk, sk), some k, hm =>
      have lk : sk.length = num(3 * digestBytes + 3) := by
        exact (length_bytesV _).symm.trans ((congrArg List.length hm.2.2).trans (length_sk ..))
      have hw := releases_dec (owns_dec (pk := pk.deref) q S T hv hr)
      rw [deref_val] at hw
      obtain ⟨y, e, -⟩ := WP.spec_imp_exists (erase_bytes_spec sk.slice)
      have iff : sk.deref = srv.sk.deref ↔ sk = srv.sk := ⟨deref_inj, fun h => h ▸ rfl⟩
      simp only [via_ok, good, bind_tc_ok, uncurry, same_words, if_pos (lk.trans hl.symm), same_bytes_eq, lift,
        alloc.vec.Vec.deref_mut, e, hw, decide_eq_true_eq, iff]
      split <;> simp [entry]
  request seed srv pk e := by
    obtain ⟨s, hs⟩ := digest_of seed
    obtain ⟨⟨sk, key, _, el, rfl⟩, eg⟩ := generated_server S e s hs
    obtain ⟨sh, k, e1, e2, h1, h2⟩ := reload E eg (srv := key) (by rw [show ({ serverOf E.cx sk key with check := _ } : api.Server).sk.deref = sk from RSlice.toEq _ _ (by rw [RSlice, List.forall₂_eq_eq_eq]; exact deref_val _)]; exact el) R
    exact ⟨sh, k, e1, e2, fun info req => (verify_congr h1.symm h2.symm d info req).2⟩
  requestKey k k' info req h h' := (verify_congr h h' d info req).2

theorem markedAll_of {s n} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k}
    (w : Shows s C h f) (a : Api.Refines s n) (T : Total s.id) {d} (q : Quiet d) : MarkedAll s C h f d := by
  obtain ⟨cx, e, rfl, wf, L, R, Cs, A, -⟩ := w
  obtain ⟨cx', e', -, ln, sh, -, S, -⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  exact ⟨cx, e, rfl, wf, L, R, helpers q,
    marksAll (E := L.env) q R Cs A S T (by simp [api.context, show L.env.cx = cx from rfl, sh.suite, e]) ln.loadSk⟩

end

attribute [local instance] Hashing.shake
/-! The library's SHAKE256. -/
protected theorem _root_.Sylvanite.SuiteId.shipped_marksAll (s : SuiteId) : MarkedAll s.rust s.C s.fits s.proofFits Of.shake.tr :=
  markedAll_of s.codeShows s.api s.api_noPanic quiet_shake
end Sylvanite.LeakCode
