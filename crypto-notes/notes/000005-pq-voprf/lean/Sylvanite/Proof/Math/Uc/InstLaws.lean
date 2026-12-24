import Sylvanite.Proof.Math.Uc.InstLower
import Sylvanite.Proof.Math.Final.LawsLast
/-! The typed laws for parties with the results of `attempts`, and for `clientSim`. -/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Suite Seeding Bridge Hash Params _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Final.Setting C N}

theorem h2Of_inj : Function.Injective (h2Of T.W) := fun a b e => by
  have := Consts.hEnc_injective N T.fits T.E.hw (a₁ := ⟨.h2 a.1 a.2.1 a.2.2.1 a.2.2.2, ()⟩)
    (a₂ := ⟨.h2 b.1 b.2.1 b.2.2.1 b.2.2.2, ()⟩) e
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  cases this; rfl

theorem lastIn_kref (kid : Digest) (t x v) : lastIn C (kref C kid) t x v = h2In C (kid, t, x, encF v) := by
  rw [lastIn, Function.partialInv_left kref_inj]; rfl

theorem symbol_gives (H kid k t x) :
    Gives H (symbol T.W k (kref C kid) t x) ((T.pointOf H kid k t x).map (·.2.2)) := by
  unfold symbol Final.Setting.pointOf
  rw [Function.partialInv_left kref_inj]
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' =>
    cases partialInv T.W.input x with
    | none => rfl
    | some x' =>
      refine (eval_induced ..).trans ?_
      simp only [eval_bind, eval_hash, PMF.pure_bind, symAt, Option.bind_some]
      cases (C.suite N).H.toH (induced H (.inl (.ht kid t'))) with
      | none => rfl
      | some h =>
        simp only [eval_bind, eval_hash, PMF.pure_bind, Option.bind_some]
        split_ifs with c c' c'
        exacts [rfl, absurd c c', absurd c' c, rfl]

theorem of_pointOf {H kid k t x p} (h : T.pointOf H kid k t x = some p) :
    T.W.tag p.1 = t ∧ T.W.input p.2.1 = x ∧ p.2.2 ≠ 0 := by
  obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h', -, hF⟩ := Option.bind_eq_some_iff.1 hF
  refine ⟨partialInv_some ht, partialInv_some hx, ?_⟩
  dsimp only at hF
  split_ifs at hF with c
  cases hF
  exact pow_ne_zero _ (not_or.1 c).2

variable {H : ∀ q, TR C N q}

theorem h2_eq (hH : T.Ok H) (kid t x F) : zf H (.inl (.inl (.h2 kid t x F))) =
    digest (H (.inl (h2In C (kid, T.W.tag t, T.W.input x, encF F)))) := hH _

/-- Further results of the parties that equal those of Spec/WireGames. -/
structure Plain {Leak} (T : Final.Setting C N) (Y : Parties C N Leak) : Prop extends T.Plain Y where
  blindEval : ∀ H k t r, ((Y.blindEval k t r).eval H).map Prod.snd =
    ((C.seeding N).wEvaluate T.W k t (cut r)).eval H
  finalize : ∀ H st r, ((Y.finalize st r).eval H).map Prod.snd =
    ((C.seeding N).wFinalize T.W st r).eval H

theorem plain_attempts : Plain T (attempts T.W) :=
  { T.plain_attempts with
    blindEval := fun _ _ _ _ => (congrArg _ (eval_map ..)).trans (map_snd_pair ..)
    finalize := fun _ _ _ => (congrArg _ (eval_map ..)).trans (map_snd_pair ..) }

/-- Honest requests are not cut. -/
def ReqFits (T : Final.Setting C N) : Prop :=
  ∀ H ck t xs rnd n r st, ((C.seeding N).blindN ck t xs rnd).val H = some (n, some (r, st)) →
    cut (T.W.req r) = T.W.req r

theorem det_blindN (T : Final.Setting C N) (ck t xs rnd) : ((C.seeding N).blindN ck t xs rnd).Det := by
  refine Det.bind (Det.bind ?_ fun _ => Det.bind (det_forFin fun _ => ?_) fun _ =>
    det_forFin fun _ => ?_) fun ts => det_zlift ((det_hash _).bind fun r => ?_)
  iterate 3 exact .ask _
  split
  swap; · exact .pure _
  refine (det_forFin fun _ => (det_hash _).map _).bind fun x => ?_
  split
  · exact .pure _
  refine det_liftCl ?_
  generalize List.ofFn ts = l
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    refine Det.bind ?_ fun o => ?_
    · unfold Seeding.blindAttempt; dsimp only
      split
      swap; · exact .pure _
      split
      swap; · exact .pure _
      refine Det.bind (T.detCl ..) fun o => ?_
      rcases o with _ | π
      · exact .pure _
      · dsimp only; split_ifs <;> exact .pure _
    · cases o
      exacts [ih.map _, .pure _]

/-- An answer is the response to the decrypted slots of the request. -/
theorem of_wEvaluate {Hz sk t b a} (h : May Hz ((C.seeding N).wEvaluate T.W sk t b) (some a)) :
    ∃ t' r resp, T.W.tag t' = t ∧ T.W.req r = b ∧ a = T.W.resp resp ∧
      May (induced Hz) ((C.suite N).respond sk.kid t' r.ct (decrypt sk.coins.S r.ct)) resp := by
  unfold wEvaluate at h
  split at h
  swap; · cases may_pure h
  rename_i t' r ht hr
  obtain ⟨_ | resp, g, e⟩ := may_map h <;> cases e
  rw [May, eval_induced] at g
  obtain ⟨_, -, h⟩ := may_bind g
  split at h
  swap; · cases may_pure h
  obtain ⟨ok, -, h⟩ := may_bind h
  split_ifs at h
  swap; · cases may_pure h
  obtain ⟨_, h, e⟩ := may_map h
  cases e
  exact ⟨t', r, _, partialInv_some ht, partialInv_some hr, rfl, h⟩

theorem ct_of_take {r r' : (C.suite N).Request} {b : Bytes} (e : T.W.req r' = cut b)
    (h : b.take (8 * P.ctWords) = (T.W.req r).take (8 * P.ctWords)) : r'.ct = r.ct := by
  have l : ∀ r : (C.suite N).Request, (T.W.req r).take (8 * P.ctWords) = Ct.enc r.ct := fun r =>
    List.take_left' (Ct.length_enc r.ct)
  unfold cut at e
  split_ifs at e
  · exact Ct.enc_injective ((l r').symm.trans (e ▸ h.trans (l r)))
  · have : Ct.enc r'.ct = [] := (l r').symm.trans (by rw [e]; simp)
    refine Ct.enc_injective (this.trans (List.eq_nil_of_length_eq_zero ?_).symm)
    rw [Ct.length_enc, ← Ct.length_enc r'.ct, this]; rfl

theorem forall₂_ofFn {α β : Type} {r : α → β → Prop} {n} {a : Fin n → α} {ys}
    (f : List.Forall₂ r (List.ofFn a) ys) : ∃ y : Fin n → β, ys = List.ofFn y ∧ ∀ j, r (a j) (y j) := by
  obtain rfl : n = ys.length := List.length_ofFn.symm.trans f.length_eq
  exact ⟨ys.get, (List.ofFn_get ys).symm, fun j => by simpa using f.get (i := j) (by simp) j.2⟩

variable {Leak : Type} {Y : Parties C N Leak}

theorem partyLaws (hY : Plain T Y) (hL : T.Lens) (hR : ReqFits T) (hH : T.Ok H) :
    PartyLaws T.W Y T.Good H where
  key := Final.Setting.keyLaws hY.toPlain hH
  symbol k r t x := by
    cases e : partialInv (kref C) r with
    | none => exact ⟨none, by unfold symbol; rw [e]; rfl, nofun⟩
    | some kid =>
      obtain rfl := partialInv_some e
      refine ⟨_, symbol_gives .., fun c hc => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
      obtain ⟨rfl, rfl, h0⟩ := of_pointOf hp
      refine ⟨h0, fun v => ?_⟩
      rw [lastIn_kref]
      exact congrArg _ (Function.partialInv_left h2Of_inj (kid, p.1, p.2.1, v))
  fn ck δ t x o g := by
    obtain rfl := eq_of_pure (g.symm.trans (symbol_gives ..))
    refine (T.keyFn_gives ..).trans (congrArg _ ?_)
    cases e : T.pointOf (zf H) ck.kid ((C.suite N).keyOf T.Good ck.K) t x with
    | none => rfl
    | some p =>
      obtain ⟨rfl, rfl, -⟩ := of_pointOf e
      exact congrArg (fun d => some (encD d)) ((h2_eq hH ..).trans (congrArg (fun b => digest (H (.inl b))) (lastIn_kref ..).symm))
  keyOf sk pk l ck m g := by
    obtain ⟨s, -, l₀, m⟩ := m
    obtain ⟨l', g'⟩ := Final.Setting.loads hY.toPlain hL m
    cases eq_of_pure (g.symm.trans g')
    obtain ⟨seed, a, hk, -⟩ := Final.Setting.of_keyGen hY.toPlain m
    have f := Seeding.keyFacts T.supported hk
    exact T.determined.keyOf f.cert f.K2 f.mat
  unpinned pk r l ck g := by
    obtain ⟨l', o, h1, h2⟩ := Final.Setting.validate_eq hY.toPlain (H := H) pk none
    obtain rfl := eq_of_pure (h1.symm.trans (Final.Setting.of_validate hY.toPlain (may_of g)))
    exact ⟨l', h2⟩
  repinned pk r l ck g := by
    obtain ⟨l', o, h1, h2⟩ := Final.Setting.validate_eq hY.toPlain (H := H) pk (some (kref C ck.kid))
    obtain rfl := eq_of_pure (h1.symm.trans (Final.Setting.of_validate hY.toPlain (may_of g)))
    exact ⟨l', h2.trans (congrArg (fun o => PMF.pure (l', o)) (by simp [Option.filter]; rfl))⟩
  correct sk pk l ck m g t xs l₁ req st b := by
    obtain ⟨s, -, l₀, m⟩ := m
    obtain ⟨l', g'⟩ := Final.Setting.loads hY.toPlain hL m
    cases eq_of_pure (g.symm.trans g')
    obtain ⟨seed, a, hk, -⟩ := Final.Setting.of_keyGen hY.toPlain m
    obtain ⟨rnd, -, b⟩ := may_bind b
    obtain ⟨⟨l₂, _ | ⟨req, st⟩⟩, b', e⟩ := may_map b <;> cases e
    replace b := may_snd (hY.blind ..) (may_liftR b')
    unfold wBlind at b
    split at b
    swap
    · obtain ⟨_, h, e⟩ := (PMF.mem_support_map_iff ..).1 b
      cases may_pure h; exact nomatch (e : none = some _)
    rename_i t' xs' ht hx
    rw [PMF.mem_support_map_iff] at b
    obtain ⟨_, b₁, e⟩ := b
    obtain rfl := partialInv_some ht
    obtain rfl := partialInv_some hx
    obtain ⟨⟨n, _ | ⟨r, st₀⟩⟩, b₂, rfl⟩ := may_map b₁
    · cases e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rename' st₀ => st
    obtain ⟨v, hv⟩ := (det_blindN T ⟨sk.1.kid, sk.1.full⟩ t' xs' rnd).eval_pure (zf H)
    obtain rfl := may_eq b₂ hv
    dsimp only [id]
    have hn := (det_blindN T ..).val_of_eval hv
    have hb : ((C.seeding N).blind ⟨sk.1.kid, sk.1.full⟩ t' xs' rnd).val (zf H) = some (some (r, st)) := by
      exact (val_map ..).trans (congrArg (Option.map Prod.snd) hn)
    obtain ⟨h, x, sel, c, hh, -, -, -, -, hπ, -⟩ := Seeding.blindFacts T.supported hb
    have hv := T.completeCl _ _ _ _ _ _ trivial hπ
    have ev : ((C.suite N).evaluate sk.1 t' r).eval (induced (zf H)) =
        (some <$> (C.suite N).respond sk.1.kid t' r.ct (decrypt sk.1.coins.S r.ct)).eval (induced (zf H)) := by
      dsimp only at hh hv
      simp [Suite.evaluate, hh, hv]
    refine ⟨fun o m => ?_, fun q l₂ a i m ys f o m' => ?_⟩
    · have := may_snd (hY.blindEval ..) (may_liftR m)
      rw [hR _ _ _ _ _ _ _ _ hn, wEvaluate, Function.partialInv_left T.W_ok.tag,
        Function.partialInv_left T.req_inj] at this
      obtain ⟨_, h, e⟩ := may_map this
      rw [May, eval_induced, ev] at h
      obtain ⟨_, -, rfl⟩ := may_map h
      exact e ▸ rfl
    obtain ⟨t₁, r', resp', e₁, e₂, rfl, m₁⟩ := of_wEvaluate (may_snd (hY.blindEval ..) (may_liftR m))
    obtain rfl := T.W_ok.tag e₁
    rw [ct_of_take e₂ i] at m₁
    have dir : ∀ j y, (∃ l₃, Gives H ((typed T.W Y T.Good).evaluate sk (T.W.tag t₁) (T.W.input (xs' j)))
        (l₃, some y)) → ∀ o, ((C.seeding N).lift ((C.suite N).direct sk.1 t₁ (xs' j))).val (zf H) = some o →
        o.map encD = some y := by
      rintro j y ⟨l₃, g⟩ o e
      have := Final.Setting.evaluate_snd hY.toPlain (H := H) sk (T.W.tag t₁) (T.W.input (xs' j))
      rw [g, wPrf, Function.partialInv_left T.W_ok.tag, Function.partialInv_left T.W_ok.input] at this
      exact (eq_of_pure ((PMF.pure_map ..).symm.trans (this.trans
        ((congrArg _ (eval_of_val e)).trans (PMF.pure_map ..))))).symm
    obtain ⟨y, rfl, hy⟩ := forall₂_ofFn (a := fun j => T.W.input (xs' j)) f
    obtain ⟨resp, out, h1, h2, h3⟩ := Seeding.correct T.supported T.noWrap T.bounded T.completeCl
      T.costCl.det hk hb fun j e => by cases dir j _ (hy j) _ e
    have h1 := eval_of_val h1
    rw [eval_induced, ev] at h1
    obtain rfl : resp' = resp := Option.some.inj
      (may_eq (H := induced (zf H)) (by rw [May, eval_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, m₁, rfl⟩) h1)
    obtain ⟨⟨l₄, o⟩, m₂, rfl⟩ := may_map m'
    have := may_snd (hY.finalize ..) (may_liftR m₂)
    rw [wFinalize, Function.partialInv_left T.resp_inj] at this
    obtain rfl := may_eq this (eval_of_val h2)
    exact congrArg (fun y => some (List.ofFn y)) (funext fun j => Option.some.inj (dir j _ (hy j) _ (h3 j)))

/-! ### The simulated client -/

theorem of_dummyBlind {S : Suite} {H ck t n r z} (h : May H (S.dummyBlind ck t) (n, some (r, z))) :
    (S.H.toH (H (.inl (.ht ck.kid t)))).isSome ∧ ∀ j, z j ≠ 0 := by
  simp only [May, dummyBlind, eval_bind, eval_hash, PMF.pure_bind] at h
  split at h
  swap; · simp at h
  rename_i h' hh
  refine ⟨by rw [hh]; rfl, ?_⟩
  rw [eval_liftCl] at h
  obtain ⟨_ | c, hc, h⟩ := may_bind (Dummy.mem_retryN h)
  · cases may_pure h
  obtain ⟨_ | π, -, h⟩ := may_bind h
  · cases may_pure h
  dsimp only at h
  split_ifs at h <;> cases may_pure h
  exact (mem_encCoins (by simpa [May] using hc)).2.1

/-- What a simulated session is. -/
theorem of_start {ck t lens l req st} (h : May H ((clientSim T.W T.Good).start ck t lens) (l, some (req, st))) :
    OkLens P lens ∧ ∃ t' ct z, T.W.tag t' = t ∧ st = some (ck.kid, t', ct, z) ∧
      ((C.suite N).H.toH (induced (zf H) (.inl (.ht ck.kid t')))).isSome ∧ ∀ j, z j ≠ 0 := by
  simp only [clientSim] at h
  split at h
  swap; · cases may_pure h
  rename_i t' ht
  split_ifs at h with c
  · cases may_pure h
  obtain ⟨⟨n, _ | ⟨r, z⟩⟩, g, e⟩ := may_map h <;> cases e
  have g := may_liftR g
  rw [May, eval_induced] at g
  push Not at c
  exact ⟨c, t', _, z, partialInv_some ht, rfl, of_dummyBlind g⟩

/-- What an accepted response is. -/
theorem of_finish {kid t ct z r l d st}
    (h : May H ((clientSim T.W T.Good).finish (some (kid, t, ct, z)) r) ((l, some d), st)) :
    ∃ r', T.W.resp r' = r ∧ d = List.ofFn ((C.suite N).delta z r') ∧
      May (induced (zf H)) ((C.suite N).simAccept kid t ct z r') true := by
  simp only [clientSim] at h
  split at h
  · cases may_pure h
  rename_i r' hr
  obtain ⟨_ | _, g, e⟩ := may_map h <;> cases e
  have g := may_liftR g
  rw [May, eval_induced] at g
  exact ⟨r', partialInv_some hr, rfl, g⟩

theorem root_of_accept {S : Suite} {H kid t ct z r} (h : May H (S.simAccept kid t ct z r) true) (i) :
    r.y i ^ S.P.l = 1 := by
  unfold simAccept at h
  split_ifs at h with c
  · cases may_pure h
  all_goals exact not_not.1 (not_exists.1 c i)

/-- A response without deviation that is accepted is the honest one. -/
theorem respond_of_accept {S : Suite} {H kid t ct z r} (h : May H (S.simAccept kid t ct z r) true)
    (hd : ∀ i, S.delta z r i = 1) : Gives H (S.respond kid t ct z) r := by
  have hy : r.y = fun i => S.P.chi (z (S.P.main i)) := funext fun i => eq_of_div_eq_one (hd i)
  obtain ⟨y, hc⟩ := r
  cases hy
  unfold simAccept at h
  unfold respond
  dsimp only
  split_ifs at h with c c'
  · cases may_pure h
  · obtain rfl : hc = none := of_decide_eq_true (may_pure h).symm
    rw [if_pos c']; rfl
  rw [if_neg c']
  obtain ⟨sel, -, h⟩ := may_bind h
  obtain ⟨d, g, h⟩ := may_bind h
  have e : hc = some d := of_decide_eq_true (may_pure h).symm
  simp only [Gives, eval_bind, eval_hash, PMF.pure_bind]
  refine congrArg (fun c => PMF.pure (⟨_, c⟩ : S.Response)) (Eq.trans ?_ (e.trans (congrArg some (may_eq g rfl))).symm)
  refine congrArg (fun c => some (H (.inl (.hc kid t ct _ c)) : S.H.Dig)) (funext fun γ => ?_)
  rw [chi_fold]
  congr 1; funext j
  cases sel j <;> simp [hd]

theorem respond_y {S : Suite} {H kid t ct z r} (h : May H (S.respond kid t ct z) r) :
    r.y = fun i => S.P.chi (z (S.P.main i)) := by
  unfold respond at h
  dsimp only at h
  split_ifs at h
  · cases may_pure h; rfl
  · obtain ⟨_, -, h⟩ := may_bind h
    cases may_pure h; rfl

theorem ratio_of {kid t ct z a r l d st}
    (ga : Gives H ((echo T.W T.Good).reply (some (kid, t, ct, z))) a)
    (gf : May H (T.X₀.finish (some (kid, t, ct, z)) r) ((l, some d), st)) :
    d.map id = ratio T.W r a ∧ ((∀ e ∈ d, e = (1 : P.F)) → r = a) := by
  obtain ⟨r', rfl, rfl, hr⟩ := of_finish gf
  obtain ⟨a', ha, rfl⟩ := may_map (may_liftR (may_of ga))
  rw [May, eval_induced] at ha
  refine ⟨?_, fun e => congrArg _ (may_eq ha (respond_of_accept hr fun i =>
    e _ (List.mem_ofFn.2 ⟨i, rfl⟩))).symm⟩
  rw [ratio, Function.partialInv_left T.resp_inj, Function.partialInv_left T.resp_inj]
  dsimp only
  rw [respond_y ha]; exact List.map_id _

theorem dev_ne_of {kid t ct z r l d st} (hz : ∀ j, z j ≠ 0)
    (gf : May H (T.X₀.finish (some (kid, t, ct, z)) r) ((l, some d), st)) :
    ∀ e ∈ d, e ≠ (0 : P.F) := fun e he => by
  obtain ⟨r', -, rfl, hr⟩ := of_finish gf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  refine div_ne_zero (fun e => ?_) (pow_ne_zero _ (hz _))
  have l0 : P.l ≠ 0 := fun l0 => by
    have := P.hlg; have := P.primep.out.one_lt
    simp_all
  exact zero_ne_one ((zero_pow l0).symm.trans (e ▸ root_of_accept hr i : (0 : P.F) ^ P.l = 1))

theorem again_of {G pk t r a b} (g : May G (again T.W pk t r a) (some b)) : b = a := by
  unfold again at g
  split at g
  swap; · cases may_pure g
  obtain ⟨_ | ck, -, g⟩ := may_bind g
  · cases may_pure g
  rw [May, eval_induced] at g
  obtain ⟨_, -, g⟩ := may_bind g
  split at g
  swap; · cases may_pure g
  obtain ⟨_ | _, -, e⟩ := may_map g <;> cases e
  rfl

theorem simLaws (hL : T.Lens) (hH : T.Ok H) :
    SimLaws (X := T.X₀) id T.L₀ (echo T.W T.Good) H where
  honest := Final.Setting.honestLaws hL
  last := Final.Setting.lastLaws hH
  point sk t x o g := by
    obtain rfl := eq_of_pure (g.symm.trans (symbol_gives ..))
    simp only [Gives, lastT, Final.Setting.pointOf]
    cases partialInv T.W.tag t with
    | none => rfl
    | some t' =>
      cases partialInv T.W.input x with
      | none => rfl
      | some x' =>
        refine (eval_zf ..).trans ((eval_induced ..).trans ?_)
        simp only [eval_bind, eval_hash, PMF.pure_bind, symAt, Option.bind_some]
        cases (C.suite N).H.toH (induced (zf H) (.inl (.ht sk.1.kid t'))) with
        | none => rfl
        | some h =>
          simp only [eval_bind, eval_hash, PMF.pure_bind, Option.bind_some]
          split_ifs with c c' c'
          exacts [rfl, absurd c c', absurd c' c,
            congrArg (fun b => PMF.pure (some (Sum.inl b))) (lastIn_kref ..).symm]
  fn _ _ _ _ := eval_zf ..
  start ck t lens l o g := by
    obtain ⟨c, t', -, -, rfl, -, h, -⟩ := of_start g
    refine ⟨c, fun n hn => ⟨0, ?_⟩⟩
    have e : partialInv (kref C) (kref C ck.kid) = some ck.kid := Function.partialInv_left kref_inj _
    simp only [Gives, lastT]
    rw [e, Function.partialInv_left T.W_ok.tag]
    dsimp only
    rw [if_neg (c.2 n hn).not_ge, eval_map, eval_zf, eval_induced]
    exact (PMF.pure_map ..).trans (congrArg (fun b => PMF.pure (0, b)) h)
  relen ck t _ _ g g' := by
    have n : ∀ {l : List ℕ}, OkLens P l → ¬ (l.length ≠ P.nMain ∨ ∃ n ∈ l, 65535 ≤ n) := fun g => by
      push Not; exact g
    dsimp only [Final.Setting.X₀, clientSim]
    split
    · rw [if_neg (n g), if_neg (n g')]
    · rfl
  ratio ck t lens l req st g a ga r l' d st' gf := by
    obtain ⟨-, t', ct, z, -, rfl, -, -⟩ := of_start g
    exact ratio_of ga gf
  dev_ne ck t lens l req st g r l' d st' gf := by
    obtain ⟨-, t', ct, z, -, rfl, -, hz⟩ := of_start g
    exact dev_ne_of hz gf
  again pk t r a l b g := by
    obtain ⟨o, g, e⟩ := may_map g
    cases e
    exact again_of (may_liftR g)

/-- The laws over strings, for every lowering that agrees with the bridge. -/
theorem laws (hL : T.Lens) (hR : ReqFits T) (E : Finder C N)
    {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)} {O}
    (a : Agrees T.L₀ (echo T.W T.Good) ι O (T.ext O)) :
    Laws (aux (X := T.X₀) T.W id T.L₀ E (echo T.W T.Good) ι) encD O :=
  a.laws E (partyLaws plain_attempts hL hR (T.ok_ext O)) (simLaws hL (T.ok_ext O))

end Sylvanite.Final.Uc
