import Sylvanite.Spec.Math.Final.LawsSim
import Sylvanite.Proof.Math.Final.LawsKey
import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Final.PlayedExact
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Proof.Math.Protocol.Dummy
/-! The simulated client and the honest server, under every fixed function. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp

section
variable {S : Suite} {H : ∀ q, S.R q}

/-- What is true of every simulated request. -/
theorem dummyFacts {ck : S.ClientKey} {t n r z}
    (h : May H (S.dummyBlind ck t) (n, some (r, z))) :
    ∃ hv c, S.H.toH (H (.inl (.ht ck.kid t))) = some hv ∧
      some c ∈ (S.encCoins hv fun _ => none).support ∧ r.ct = c.ct ck.K ∧ z = S.P.slots c.w ∧
      c.wit.Short ck.K hv r.ct ∧ some r.π ∈ ((S.cl.prove ⟨ck.kid, t, hv, r.ct⟩ ck.K c.wit c.mask).eval
        fun q => H (.inr (.inl q))).support := by
  simp only [May, dummyBlind, eval_bind, eval_hash, PMF.pure_bind] at h
  split at h
  swap; · simp at h
  rename_i h' hh
  rw [eval_liftCl] at h
  replace h := Dummy.mem_retryN h
  simp only [dummyAttempt, eval_bind, eval_coin, PMF.mem_support_bind_iff] at h
  obtain ⟨_ | c, hc, h⟩ := h
  · simp at h
  simp only [eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨_ | π, hπ, h⟩ := h
  · simp at h
  dsimp only at h
  split_ifs at h with hs
  swap; · simp at h
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨h', c, hh, hc, rfl, rfl, hs, hπ⟩

/-- The reply to slot values. -/
noncomputable def replyOf (H : ∀ q, S.R q) (kid : S.H.Kid) (t : S.H.Tag) (ct : S.P.Ct)
    (z : S.P.Slot → S.P.F) : S.Response :=
  ⟨fun i => S.P.chi (z (S.P.main i)), if S.P.nChk = 0 then none else
    some (H (.inl (.hc kid t ct (fun i => S.P.chi (z (S.P.main i)))
      fun γ => S.P.chi (S.P.fold (fun j => z (S.P.chk j)) γ))))⟩

theorem respond_gives (kid t ct z) : Gives H (S.respond kid t ct z) (replyOf H kid t ct z) := by
  unfold respond replyOf; dsimp only; split_ifs <;> rfl

theorem delta_replyOf (kid t ct) {z} (hz : ∀ j, z j ≠ 0) :
    S.delta z (replyOf H kid t ct z) = fun _ => 1 :=
  funext fun _ => div_self (S.P.ne_zero_of_pow_l (S.P.chi_pow_l (hz _)))

theorem simAccept_replyOf (kid t ct) {z} (hz : ∀ j, z j ≠ 0) {b}
    (h : May H (S.simAccept kid t ct z (replyOf H kid t ct z)) b) : b = true := by
  unfold simAccept at h
  rw [if_neg (fun ⟨i, c⟩ => c (S.P.chi_pow_l (hz _)))] at h
  split_ifs at h with h0
  · rw [may_pure h]; simp [replyOf, h0]
  obtain ⟨sel, -, h⟩ := may_bind h
  obtain ⟨hc, h1, h⟩ := may_bind h
  rw [may_pure h, may_eq h1 (eval_hash ..), delta_replyOf _ _ _ hz]
  have e : (fun γ => S.P.chi (S.P.fold (fun j => z (S.P.chk j)) γ)) =
      S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map fun _ => (1 : S.P.F)).getD 1 := by
    funext γ; rw [S.P.chi_fold]; congr 1; funext j; cases sel j <;> simp
  refine decide_eq_true ?_
  rw [← e, replyOf, if_neg h0]

/-- The server's answer, for a request whose tag has a value. -/
theorem evaluate_gives (hd : ∀ st K π, (S.cl.verify st K π).Det) (sk : S.ServerKey) (t) (r : S.Request)
    {hv} (hh : S.H.toH (H (.inl (.ht sk.kid t))) = some hv) :
    ∃ v, Gives (fun q => H (.inr (.inl q))) (S.cl.verify ⟨sk.kid, t, hv, r.ct⟩ sk.full r.π) v ∧
      Gives H (S.evaluate sk t r)
        (if v then some (replyOf H sk.kid t r.ct (decrypt sk.coins.S r.ct)) else none) := by
  obtain ⟨v, h⟩ := (hd ⟨sk.kid, t, hv, r.ct⟩ sk.full r.π).eval_pure fun q => H (.inr (.inl q))
  refine ⟨v, h, ?_⟩
  have := respond_gives (H := H) sk.kid t r.ct (decrypt sk.coins.S r.ct)
  cases v <;> simp [Gives, evaluate, hh, h, this, PMF.pure_map]
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
theorem gives_map {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {a} (f : α → β)
    (h : Gives H c a) : Gives H (f <$> c) (f a) := by rw [Gives, eval_map, h, PMF.pure_map]
theorem gives_liftR {α} {H : ∀ q, TR C N q} {c : (C.seeding N).M α} {a} (h : Gives (zf H) c a) :
    Gives H (liftR c : Comp (TQ C N) (TR C N) α) a := (eval_zf ..).trans h
theorem may_zlift {S : Suite} {Z : Seeding S} {α} {H : ∀ q, Z.R q} {c : S.M α} {a}
    (h : May H (Z.lift c) a) : May (induced H) c a := by rwa [May, eval_induced] at h

namespace Setting
variable (T : Setting C N) {H : ∀ q, TR C N q}

theorem resp_inj : Function.Injective T.W.resp := by
  rintro ⟨y, c⟩ ⟨y', c'⟩ e
  obtain ⟨h1, h2⟩ := List.append_inj e ((length_encFs _).trans (length_encFs _).symm)
  cases encFs_injective T.fits.p h1
  rcases c with _ | c <;> rcases c' with _ | c'
  · rfl
  · exact absurd ((congrArg List.length h2).trans (length_encD _)) (show ¬ 0 = num(digestBytes) by decide)
  · exact absurd ((congrArg List.length h2).symm.trans (length_encD _)) (show ¬ 0 = num(digestBytes) by decide)
  · cases encD_injective h2; rfl

theorem take_req (r : (C.suite N).Request) : (T.W.req r).take (8 * P.ctWords) = Ct.enc (P := P) r.ct :=
  List.take_left' (Ct.length_enc _)

variable {T}

theorem of_start {ck t lens l req st} (h : May H (T.X₀.start ck t lens) (l, some (req, st))) :
    ∃ t' r z, partialInv T.W.tag t = some t' ∧ lens.length = P.nMain ∧ (∀ n ∈ lens, n < 65535) ∧
      May (induced (zf H)) ((C.suite N).dummyBlind ck t') (l, some (r, z)) ∧ req = T.W.req r ∧
      st = some (ck.kid, t', r.ct, z) := by
  dsimp only [X₀, clientSim] at h
  split at h
  swap; · cases may_pure h
  rename_i t' ht
  split_ifs at h with c
  · cases may_pure h
  obtain ⟨⟨n, o⟩, h', e⟩ := may_map h
  obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
  obtain ⟨⟨r, z⟩, rfl, e₂⟩ := Option.map_eq_some_iff.1 e₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  exact ⟨t', r, z, ht, by_contra fun a => c (.inl a),
    fun n hn => lt_of_not_ge fun a => c (.inr ⟨n, hn, a⟩), may_zlift (may_liftR h'), rfl, rfl⟩

theorem of_finish {kid t ct z resp o}
    (h : May H (T.X₀.finish (some (kid, t, ct, z)) resp) o) : o.2 = none ∧ (o.1.2 = none ∧
      partialInv T.W.resp resp = none ∨ ∃ r ok, partialInv T.W.resp resp = some r ∧
      May (induced (zf H)) ((C.suite N).simAccept kid t ct z r) ok ∧
      o.1.2 = if ok then some (List.ofFn ((C.suite N).delta z r)) else none) := by
  dsimp only [X₀, clientSim] at h
  split at h
  · rename_i e; cases may_pure h; exact ⟨rfl, .inl ⟨rfl, e⟩⟩
  rename_i r e
  obtain ⟨ok, h', rfl⟩ := may_map h
  exact ⟨rfl, .inr ⟨r, ok, e, may_zlift (may_liftR h'), rfl⟩⟩

theorem names : T.X₀.Names H where
  det _ _ _ _ := ⟨_, (eval_zf ..).trans (T.keyFn_gives ..)⟩
  full _ _ _ _ h _ _ := (eval_zf ..).trans (fn_eq T.plain_attempts h ..).symm

theorem namesShort (hH : T.Ok H) : T.X₀.NamesShort H := fun pk r l ck sh l' ck' h hs h' t x => by
  have k := keyLaws T.plain_attempts hH
  obtain ⟨_, g⟩ := k.validate pk r
  obtain ⟨_, gs⟩ := k.shorten pk
  obtain ⟨_, g'⟩ := k.stored sh (T.S₀.cref ck)
  cases may_eq h g; cases may_eq hs gs; cases may_eq h' g'
  rw [k.short _ _ _ _ _ _ _ g gs g']
  exact names.full _ _ _ _ h t x

/-- The output of direct evaluation. -/
noncomputable def valOf (T : Setting C N) (H : ∀ q, TR C N q) (sk : (C.suite N).ServerKey)
    (t x : Bytes) : Option Bytes :=
  (T.pointOf (zf H) sk.kid sk.coins.k t x).map fun p =>
    encD (zf H (.inl (.inl (.h2 sk.kid p.1 p.2.1 p.2.2))))

theorem evaluate₀ (sk t x) : Gives H (T.S₀.evaluate sk t x) (0, T.valOf H sk.1 t x) :=
  (gives_map _ (gives_liftR (gives_map _ (T.wPrf_gives ..)))).trans
    (congrArg (fun o => PMF.pure (0, o)) (Option.map_map ..))

theorem verify₀ (sk t x y) :
    Gives H (T.S₀.verify sk t x y) (0, decide (T.valOf H sk.1 t x = some y)) :=
  (gives_liftR (gives_map _ (T.wPrf_gives ..))).trans
    (congrArg (fun o => PMF.pure (0, decide (o = some y))) (Option.map_map ..))

theorem verifies : T.S₀.Verifies H := fun sk t x y => by
  rw [evaluate₀, verify₀, PMF.pure_map, PMF.pure_map]

theorem derives {Leak} (Y : Parties C N Leak) : (typed T.W Y T.Good).Derives H := fun m l s h => by
  obtain ⟨d, -, rfl⟩ := may_map h
  exact (PMF.mem_support_map_iff ..).2 ⟨d, by simp, rfl⟩

theorem finish_once (st resp o st') (h : May H (T.X₀.finish st resp) (o, st')) : st' = none := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  · cases may_pure h; rfl
  · exact (of_finish h).1

theorem finish_length {kid t ct z resp l d st'}
    (h : May H (T.X₀.finish (some (kid, t, ct, z)) resp) ((l, some d), st')) : d.length = P.nMain := by
  rcases (of_finish h).2 with e | ⟨r, ok, -, -, e⟩
  · cases e.1
  · cases ok <;> cases e; exact List.length_ofFn

/-- A simulated request under an honest key. -/
theorem answer (hL : T.Lens) {Hz seed a sk}
    (hk : ((C.seeding N).keyGen seed).val Hz = some (some (a, sk))) {t t' n r z}
    (ht : partialInv T.W.tag t = some t')
    (h : May (induced Hz) ((C.suite N).dummyBlind ⟨sk.kid, sk.full⟩ t') (n, some (r, z))) :
    (∀ j, z j ≠ 0) ∧ Gives Hz ((C.seeding N).wEvaluate T.W sk t (cut (T.W.req r)))
      (some (T.W.resp (replyOf (induced Hz) sk.kid t' r.ct z))) ∧
    ∀ req', req'.take (8 * P.ctWords) = (T.W.req r).take (8 * P.ctWords) →
      ((C.seeding N).wEvaluate T.W sk t (cut req')).eval Hz = (again T.W (T.W.pk (sk.pk, sk.π)) t req'
        (T.W.resp (replyOf (induced Hz) sk.kid t' r.ct z))).eval Hz := by
  obtain ⟨hv, c, hh, hc, hct, rfl, hs, hπ⟩ := dummyFacts h
  have f := Seeding.keyFacts T.supported hk
  have hf : sk.full = ⟨sk.coins.pub sk.A, sk.A⟩ := by rw [ServerKey.full, f.mat]
  have hdec : decrypt sk.coins.S r.ct = (C.suite N).P.slots c.w := funext fun j => by
    rw [hct]; dsimp only
    rw [hf, decrypt_honest T.bounded hc T.noWrap f.K2 ((C.suite N).H.toH_short _ _ hh)
      (by rw [← hf]; exact hct ▸ hs) j]
    simp [muOf]
  have key : ∀ r' : (C.suite N).Request, r'.ct = r.ct → ∃ v,
      Gives (fun q => induced Hz (.inr (.inl q)))
        ((C.suite N).cl.verify ⟨sk.kid, t', hv, r'.ct⟩ sk.full r'.π) v ∧
      Gives Hz (Option.map T.W.resp <$> (C.seeding N).lift ((C.suite N).evaluate sk t' r'))
        (if v then some (T.W.resp (replyOf (induced Hz) sk.kid t' r.ct ((C.suite N).P.slots c.w)))
          else none) := fun r' e => by
    obtain ⟨v, h1, h2⟩ := evaluate_gives T.costCl.det sk t' r' hh
    refine ⟨v, h1, ?_⟩
    rw [Gives, eval_map, eval_induced, h2, PMF.pure_map, e, hdec]
    cases v <;> rfl
  refine ⟨(mem_encCoins hc).2.1, ?_, fun req' e => ?_⟩
  · obtain ⟨v, h1, h2⟩ := key r rfl
    obtain rfl := eq_of_pure (h1.symm.trans (T.completeCl _ _ _ _ _ _ trivial hπ))
    rw [hL.dummy _ _ _ _ _ _ h, wEvaluate, ht, Function.partialInv_left T.req_inj]
    exact h2
  · unfold wEvaluate again
    rw [ht]
    cases hr : partialInv T.W.req (cut req') with
    | none => rfl
    | some r' =>
      have e2 : r'.ct = r.ct := Ct.enc_injective (P := P) (by
        have h0 := T.take_req r'
        rw [partialInv_some hr, cut] at h0
        split_ifs at h0
        · rw [← h0, e, T.take_req]
        · have l := (congrArg List.length h0).trans (Ct.length_enc _)
          rw [← h0]
          exact (List.take_nil).trans (List.eq_nil_of_length_eq_zero
            ((Ct.length_enc _).trans (by simpa using l.symm))).symm)
      obtain ⟨v, h1, h2⟩ := key r' e2
      refine h2.trans (Eq.symm ?_)
      simp only [eval_bind, wValidate_keyGen hL hk, PMF.pure_bind, eval_induced, eval_hash]
      erw [hh]
      simp only [eval_map, eval_liftCl]
      erw [h1, PMF.pure_map]

theorem honestLaws (hL : T.Lens) :
    T.S₀.HonestLaws T.X₀ (echo T.W T.Good).reply (echo T.W T.Good).again H where
  names := names
  consistent := consistent T.plain_attempts hL
  loads s _ l sk pk h := let ⟨l', g⟩ := loads T.plain_attempts hL h; ⟨l', _, g, rfl⟩
  answer s _ l sk pk h l' ck g t lens l₁ req st hs := by
    obtain ⟨_, g'⟩ := loads T.plain_attempts hL h
    cases eq_of_pure (g.symm.trans g')
    obtain ⟨seed, a, hk, rfl⟩ := of_keyGen T.plain_attempts h
    obtain ⟨t', r, z, ht, hn, -, hd, rfl, rfl⟩ := of_start hs
    obtain ⟨hz, h1, h2⟩ := answer hL hk ht hd
    refine ⟨T.W.resp (replyOf (induced (zf H)) sk.1.kid t' r.ct z), ?_, fun req' e => ?_,
      fun o ho => ?_, fun o ho => ?_⟩
    · refine (eval_zf ..).trans ((eval_map ..).trans ?_)
      rw [eval_induced, respond_gives, PMF.pure_map]
    · refine (eval_zf ..).trans ((eval_map ..).trans (Eq.symm ((eval_map ..).trans ?_)))
      rw [eval_zf, h2 req' e]
    · obtain ⟨a, ha, rfl⟩ := may_map (may_liftR ho)
      exact may_eq ha h1
    · rcases (of_finish ho).2 with e | ⟨r', ok, e, ha, e'⟩
      · rw [Function.partialInv_left T.resp_inj] at e; cases e.2
      rw [Function.partialInv_left T.resp_inj] at e
      cases e
      cases simAccept_replyOf _ _ _ hz ha
      rw [e', if_pos rfl, delta_replyOf _ _ _ hz]
      exact congrArg some ((List.ofFn_const ..).trans ((congrArg (List.replicate · _) hn.symm).trans
        List.map_const'.symm))
  devs ck t lens l req st hs resp l' d st' hf := by
    obtain ⟨t', r, z, -, hn, -, -, -, rfl⟩ := of_start hs
    exact (finish_length hf).trans hn.symm
  once st resp o st' h resp' o' st'' h' := by
    cases finish_once _ _ _ _ h
    cases may_pure h'; rfl

end Setting
end Sylvanite.Final
