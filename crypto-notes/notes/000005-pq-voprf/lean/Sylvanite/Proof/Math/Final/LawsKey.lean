import Sylvanite.Proof.Math.Final.Setting
/-! How keys load and what they define, under every fixed function. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The typed part of a function on strings and typed queries. -/
abbrev zf (H : ∀ q, TR C N q) : ∀ q, (C.seeding N).R q := fun q => H (.inr q)

@[simp] theorem eval_zf {α} (H : ∀ q, TR C N q) (c : (C.seeding N).M α) :
    (liftR c : Comp (TQ C N) (TR C N) α).eval H = c.eval (zf H) :=
  eval_subst_of _ _ _ (fun _ => rfl) c

@[simp] theorem eval_induced {S : Suite} {Z : Seeding S} {α} (H : ∀ q, Z.R q) (c : S.M α) :
    (Z.lift c).eval H = c.eval (induced H) :=
  eval_subst_of _ _ _ (fun q => eval_of_val (val_base H q)) c

theorem det_liftR {α} {c : (C.seeding N).M α} (h : c.Det) :
    (liftR c : Comp (TQ C N) (TR C N) α).Det := h.subst fun _ => .ask _

theorem det_zlift {S : Suite} {Z : Seeding S} {α} {c : S.M α} (h : c.Det) : (Z.lift c).Det := by
  refine h.subst fun q => ?_
  rcases q with (_ | _ | _ | _ | _ | _) | _
  all_goals first | exact .ask _ | exact .query _ _ fun _ => .query _ _ fun _ => .ask _

theorem det_hash {S : Suite} (q : S.HQ) : (hash q).Det := .ask _

theorem eq_of_pure {α} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have : a ∈ (PMF.pure b).support := by rw [← h]; simp
  simpa using this

section
variable {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α}
theorem may_of {a} (h : Gives H c a) : May H c a := by rw [May, h]; simp
theorem may_eq {a b} (h : May H c a) (h' : Gives H c b) : a = b := by
  rw [May, h'] at h; simpa using h
theorem may_bind {f : α → Comp Q R β} {b} (h : May H (c >>= f) b) : ∃ a, May H c a ∧ May H (f a) b := by
  simpa only [May, eval_bind, PMF.mem_support_bind_iff] using h
theorem may_map {f : α → β} {b} (h : May H (f <$> c) b) : ∃ a, May H c a ∧ f a = b := by
  simpa only [May, eval_map, PMF.mem_support_map_iff] using h
theorem may_pure {a b : α} (h : May H (Pure.pure a : Comp Q R α) b) : b = a := may_eq h rfl
theorem may_snd {c : Comp Q R (α × β)} {p : PMF β} {a b} (e : (c.eval H).map Prod.snd = p)
    (h : May H c (a, b)) : b ∈ p.support := e ▸ (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
end

theorem may_liftR {α} {H : ∀ q, TR C N q} {c : (C.seeding N).M α} {a}
    (h : May H (liftR c : Comp (TQ C N) (TR C N) α) a) : May (zf H) c a := by
  rwa [May, eval_zf] at h

theorem det_liftPk {S : Suite} {α} {c : Comp S.pk.Q S.pk.R α} (h : c.Det) : (liftPk c).Det :=
  h.subst fun _ => .ask _
theorem det_liftCl {S : Suite} {α} {c : Comp S.cl.Q S.cl.R α} (h : c.Det) : (liftCl c).Det :=
  h.subst fun _ => .ask _

theorem map_snd_pair {α β} (a : α) (p : PMF β) : (p.map (a, ·)).map Prod.snd = p := by
  rw [PMF.map_comp]; exact PMF.map_id _

theorem det_prf {S : Suite} (kid k t x) : (S.prf kid k t x).Det := by
  refine (det_hash _).bind fun r => ?_
  split
  · refine (det_hash _).bind fun r => ?_
    dsimp only
    split_ifs
    exacts [.pure _, (det_hash _).map _]
  · exact .pure _

/-- The symbol that direct evaluation hashes. -/
noncomputable def symAt {S : Suite} (H : ∀ q, S.R q) (kid : S.H.Kid) (k : S.P.Blk → S.P.F)
    (t : S.H.Tag) (x : S.H.Input) : Option S.P.F :=
  (S.H.toH (H (.inl (.ht kid t)))).bind fun h =>
    let v := S.H.toX (H (.inl (.h1 kid t x)))
    if v = 0 ∨ S.P.tagKey k h + v = 0 then none else some (S.P.chi (S.P.tagKey k h + v))

theorem eval_pre {S : Suite} {α} (H : ∀ q, S.R q) (kid k t x) (f : S.P.F → S.M (Option α)) :
    (do
      let some h := S.H.toH (← hash (.ht kid t)) | Pure.pure none
      let v := S.H.toX (← hash (.h1 kid t x))
      let z := S.P.tagKey k h + v
      if v = 0 ∨ z = 0 then Pure.pure none else f (S.P.chi z) : S.M (Option α)).eval H =
    (symAt H kid k t x).elim (PMF.pure none) fun F => (f F).eval H := by
  simp only [eval_bind, eval_hash, PMF.pure_bind, symAt]
  cases S.H.toH (H (.inl (.ht kid t))) with
  | none => rfl
  | some h =>
    simp only [eval_bind, eval_hash, PMF.pure_bind, Option.bind_some]
    split_ifs <;> rfl

namespace Setting
variable (T : Setting C N)

include T in
theorem det_checkKey (pk π) : ((C.suite N).checkKey pk π).Det := by
  refine (det_hash _).bind fun r => ?_
  split
  · refine Det.bind (det_liftPk (T.costPk.det ..)) fun b => ?_
    split_ifs
    exacts [(det_hash _).bind fun _ => .pure _, .pure _]
  · exact .pure _

theorem det_wValidate (b) : ((C.seeding N).wValidate T.W b).Det := by
  unfold wValidate; split
  exacts [det_zlift (T.det_checkKey ..), .pure _]

theorem det_wPrf (kid k t x) : ((C.seeding N).wPrf T.W kid k t x).Det := by
  unfold wPrf; split
  exacts [det_zlift (det_prf ..), .pure _]

theorem det_keyFn (ck δ t x) : (keyFn T.W T.Good ck δ t x).Det := by
  unfold keyFn; split
  swap; · exact .pure _
  refine det_zlift ((det_hash _).bind fun r => ?_)
  split
  · refine (det_hash _).bind fun r => ?_
    dsimp only
    split_ifs
    exacts [.pure _, (det_hash _).map _]
  · exact .pure _

omit T in
theorem det_loadShort (b) : (loadShort C N b).Det := by
  unfold loadShort; split
  · exact .pure _
  refine (det_zlift (det_hash _)).bind fun r => ?_
  split
  · refine Det.bind ?_ fun _ => .pure _
    exact .query _ _ fun _ => .ask _
  · exact .pure _

include T in
theorem det_keyGen (s) : ((C.seeding N).keyGen s).Det := by
  refine Det.bind (Det.bind (det_forFin fun _ => ?_) fun _ => det_forFin fun _ => ?_) fun ts =>
    det_zlift ?_
  · exact .ask _
  · exact .ask _
  generalize List.finRange _ = l
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    refine Det.bind (Det.map ((det_hash _).bind fun r => ?_) _) fun o => ?_
    · split
      · dsimp only
        split_ifs
        · split
          · refine Det.bind (det_liftPk (T.detPk ..)) fun o => ?_
            split
            exacts [(det_hash _).bind fun _ => .pure _, .pure _]
          · exact .pure _
        · exact .pure _
      · exact .pure _
    · cases o
      exacts [ih, .pure _]

/-- The tag, input and symbol of a direct evaluation. -/
noncomputable def pointOf (H : ∀ q, (C.seeding N).R q) (kid : Digest) (k : P.Blk → P.F)
    (tag x : Bytes) : Option (Consts.Tag P × Short × P.F) :=
  (partialInv T.W.tag tag).bind fun t => (partialInv T.W.input x).bind fun x' =>
    (symAt (S := C.suite N) (induced H) kid k t x').map fun F : P.F => (t, x', F)

theorem wPrf_gives (H kid k t x) : Gives H ((C.seeding N).wPrf T.W kid k t x)
    ((T.pointOf H kid k t x).map fun p => H (.inl (.inl (.h2 kid p.1 p.2.1 p.2.2)))) := by
  unfold wPrf pointOf
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' =>
    cases partialInv T.W.input x with
    | none => rfl
    | some x' =>
      refine (eval_induced ..).trans ((eval_pre (S := C.suite N) _ kid k t' x'
        fun F => some <$> hash (.h2 kid t' x' F)).trans ?_)
      simp only [Option.bind_some]
      cases symAt (S := C.suite N) (induced H) kid k t' x' with
      | none => rfl
      | some F => exact (eval_map ..).trans (PMF.pure_map ..)

theorem keyFn_gives (H ck δ t x) : Gives H (keyFn T.W T.Good ck δ t x)
    ((T.pointOf H ck.kid ((C.suite N).keyOf T.Good ck.K) t x).map fun p : _ × _ × P.F =>
      encD (H (.inl (.inl (.h2 ck.kid p.1 p.2.1 (δ * (p.2.2 : P.F))))))) := by
  unfold keyFn pointOf
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' =>
    cases partialInv T.W.input x with
    | none => rfl
    | some x' =>
      refine (eval_induced ..).trans ?_
      simp only [eval_bind, eval_hash, PMF.pure_bind, symAt, Option.bind_some]
      cases (C.suite N).H.toH (induced H (.inl (.ht ck.kid t'))) with
      | none => rfl
      | some h =>
        simp only [eval_bind, eval_hash, PMF.pure_bind, Option.bind_some]
        split_ifs with c c' c'
        exacts [rfl, absurd c c', absurd c' c, (eval_map ..).trans (PMF.pure_map ..)]

/-- The results of the parties `Y` are those of Spec/WireGames, and loading tosses no coin. -/
structure Plain {Leak} (Y : Parties C N Leak) : Prop where
  keyGen : ∀ H s, ((Y.keyGen s).eval H).map Prod.snd = ((C.seeding N).keyGen s).eval H
  validate : ∀ H b, ∃ l o, (Y.validate b).eval H = PMF.pure (l, o) ∧
    ((C.seeding N).wValidate T.W (cut b)).eval H = PMF.pure o
  load : ∀ H b, ∃ l o, (Y.load b).eval H = PMF.pure (l, o) ∧ (loadShort C N b).eval H = PMF.pure o
  blind : ∀ H k t xs r, ((Y.blind k t xs r).eval H).map Prod.snd =
    (((C.seeding N).wBlind T.W k t xs r).eval H).map Prod.snd
  evaluate : ∀ H k t x, ((Y.evaluate k t x).eval H).map Prod.snd =
    ((C.seeding N).wPrf T.W k.kid k.coins.k t x).eval H

theorem plain_attempts : T.Plain (attempts T.W) where
  keyGen H s := (congrArg _ (eval_map ..)).trans (map_snd_pair ..)
  validate H b := by
    obtain ⟨o, h⟩ := (T.det_wValidate (cut b)).eval_pure H
    exact ⟨0, o, by simp [attempts, h, PMF.pure_map], h⟩
  load H b := by
    obtain ⟨o, h⟩ := (det_loadShort (C := C) (N := N) b).eval_pure H
    exact ⟨0, o, by simp [attempts, h, PMF.pure_map], h⟩
  blind _ _ _ _ _ := rfl
  evaluate H k t x := (congrArg _ (eval_map ..)).trans (map_snd_pair ..)

variable {T} {Leak : Type} {Y : Parties C N Leak} (hY : T.Plain Y) {H : ∀ q, TR C N q}

omit T in
theorem encPk_inj (hq : P.q ≤ 2 ^ C.qb) :
    Function.Injective fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨h1, h2⟩ := List.append_inj (Hash.bytes_injective (List.append_cancel_left e))
    (C.length_bodyWords _ _)
  exact Prod.ext (C.bodyWords_injective hq h1) h2

/-- What an accepted key is. -/
theorem of_wValidate {Hz : ∀ q, (C.seeding N).R q} {b ck}
    (h : ((C.seeding N).wValidate T.W b).eval Hz = PMF.pure (some ck)) :
    ∃ pk π A, b = T.W.pk (pk, π) ∧ C.toA (Hz (.inl (.inl (.expA pk.seed)))) = some A ∧
      ck = ⟨Hz (.inr (.kid0 (Hz (.inr (.kid1 pk))) (Hz (.inr (.kid2 π))))), ⟨pk.mat, A⟩⟩ := by
  unfold wValidate at h
  split at h
  swap; · cases eq_of_pure h
  rename_i k hk
  simp only [eval_induced, checkKey, eval_bind, eval_hash, PMF.pure_bind] at h
  split at h
  swap; · cases eq_of_pure h
  rename_i A hA
  obtain ⟨v, hv⟩ := (T.costPk.det k.1 A k.2).eval_pure fun q => induced Hz (.inr (.inr q))
  simp only [checkKeyWith, eval_bind, eval_liftPk, hv, PMF.pure_bind] at h
  cases v
  · cases eq_of_pure h
  · exact ⟨k.1, k.2, A, (partialInv_some hk).symm, hA, (Option.some.inj (eq_of_pure h)).symm⟩

include hY

theorem validate_eq (pk r) : ∃ l o, ((C.seeding N).wValidate T.W (cut pk)).eval (zf H) = PMF.pure o ∧
    Gives H ((typed T.W Y T.Good).validate pk r) (expect r (l, o)) := by
  obtain ⟨l, o, h, h'⟩ := hY.validate (zf H) pk
  exact ⟨l, o, h', by simp [Gives, typed, h, PMF.pure_map]⟩

theorem of_validate {pk r l ck} (h : May H ((typed T.W Y T.Good).validate pk r) (l, some ck)) :
    ((C.seeding N).wValidate T.W (cut pk)).eval (zf H) = PMF.pure (some ck) := by
  obtain ⟨l', o, h1, h2⟩ := validate_eq hY (H := H) pk r
  exact h1.trans (congrArg _ (Option.filter_eq_some_iff.1 (Prod.mk.inj (may_eq h h2)).2.symm).1)

theorem keyLaws (hH : T.Ok H) : (typed T.W Y T.Good).KeyLaws H where
  validate pk r := let ⟨_, _, _, h⟩ := validate_eq hY pk r; ⟨_, h⟩
  shorten pk := by
    refine Det.eval_pure H ?_
    simp only [typed]; split
    · exact .pure _
    refine (det_liftR (det_zlift (det_hash _))).bind fun r => ?_
    split
    exacts [((Det.ask _).map _).map _, .pure _]
  stored sh r := by
    obtain ⟨l, o, h, -⟩ := hY.load (zf H) sh
    exact ⟨_, by simp only [Gives, typed, eval_map, eval_zf, h, PMF.pure_map]; rfl⟩
  fn pk r t x := by
    refine Det.eval_pure H (det_liftR ((T.det_wValidate _).bind fun o => ?_))
    split
    exacts [T.det_keyFn .., .pure _]
  same pk r r' l l' ck ck' h h' _ :=
    Option.some.inj (eq_of_pure ((of_validate hY (may_of h)).symm.trans
      (of_validate hY (may_of h'))))
  short pk r l ck sh l' ck' h hs h' := by
    obtain ⟨k, π, A, e, hA, rfl⟩ := of_wValidate (of_validate hY (may_of h))
    have e1 : partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2) (cut pk) =
        some (k, T.E.w π) := by
      rw [e]; exact Function.partialInv_left (encPk_inj T.fits.q) (k, T.E.w π)
    have hd : digest (H (.inl (hashIn (tg C.id 0 2) (T.E.w π)))) = zf H (.inr (.kid2 π)) :=
      ((hH _).trans ((hashEqs T.fits T.E _).kid2 π)).symm
    simp only [Gives, typed, e1, eval_bind, eval_zf, eval_induced, eval_hash, PMF.pure_bind] at hs
    rw [show induced (zf H) (.inl (.expA k.seed)) = zf H (.inl (.inl (.expA k.seed))) from rfl,
      hA] at hs
    simp only [hashStr, eval_map, eval_ask, PMF.pure_map, hd] at hs
    obtain rfl := Option.some.inj (eq_of_pure ((PMF.pure_map (fun d : Digest => some (C.encPk k (List.ofFn d))) _).symm.trans hs))
    obtain ⟨l₁, o, g1, g2⟩ := hY.load (zf H) (C.encPk k (List.ofFn (zf H (.inr (.kid2 π)))))
    have e2 : partialInv (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (C.encPk k (List.ofFn (zf H (.inr (.kid2 π))))) = some (k, zf H (.inr (.kid2 π))) :=
      Function.partialInv_left (f := fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (fun a b e => by
          have := Prod.mk.inj (encPk_inj T.fits.q (a₁ := (a.1, _)) (a₂ := (b.1, _)) e)
          exact Prod.ext this.1 (List.ofFn_injective this.2)) (k, _)
    simp only [loadShort, e2, eval_bind, eval_induced, eval_hash, PMF.pure_bind] at g2
    rw [show induced (zf H) (.inl (.expA k.seed)) = zf H (.inl (.inl (.expA k.seed))) from rfl,
      hA] at g2
    obtain rfl := eq_of_pure g2
    simp only [Gives, typed, eval_map, eval_zf, g1, PMF.pure_map] at h'
    exact (Option.some.inj (Option.filter_eq_some_iff.1 (Prod.mk.inj (eq_of_pure h')).2).1).symm
  outs ck t xs l req st hb resp l' y st' hf := by
    have hx : xs.length = P.nMain := by
      obtain ⟨rnd, -, hb⟩ := may_bind hb
      obtain ⟨⟨l₁, o⟩, ho, e⟩ := may_map hb
      have := may_snd (hY.blind ..) (may_liftR ho)
      unfold wBlind at this
      split at this
      · rename_i a b _ hb
        rw [← partialInv_some hb]; exact List.length_ofFn
      · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 this
        cases may_pure h; cases e
    rcases st with _ | st
    · cases may_pure hf
    obtain ⟨⟨l₁, _ | v⟩, -, e⟩ := may_map hf <;> cases e
    refine ⟨by rw [hx]; exact List.length_ofFn, fun h => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
    exact absurd ((length_encD _).symm.trans (congrArg List.length hi)) (by simp)
  once st resp o st' h resp' o' st'' h' := by
    have : st' = none := by
      rcases st with _ | st
      · cases may_pure h; rfl
      · obtain ⟨_, -, e⟩ := may_map h; cases e; rfl
    subst this
    cases may_pure h'; rfl

/-- What a generated key is. -/
theorem of_keyGen {s l sk pk} (h : May H ((typed T.W Y T.Good).keyGen s) (l, some (sk, pk))) :
    ∃ seed a, ((C.seeding N).keyGen seed).val (zf H) = some (some (a, sk.1)) ∧
      pk = T.W.pk (sk.1.pk, sk.1.π) := by
  simp only [typed] at h
  split at h
  · cases may_pure h
  rename_i seed _
  obtain ⟨⟨l₁, _ | ⟨a, k⟩⟩, ho, h⟩ := may_bind (may_liftR h)
  · cases may_pure h
  obtain ⟨v, hv⟩ := (T.det_keyGen seed).eval_pure (zf H)
  obtain rfl := may_eq (may_snd (hY.keyGen ..) ho) hv
  obtain ⟨d, -, h⟩ := may_bind h
  cases may_pure h
  exact ⟨seed, a, (T.det_keyGen seed).val_of_eval hv, rfl⟩

omit hY in
theorem wValidate_keyGen (hL : T.Lens) {Hz seed a sk}
    (h : ((C.seeding N).keyGen seed).val Hz = some (some (a, sk))) :
    ((C.seeding N).wValidate T.W (cut (T.W.pk (sk.pk, sk.π)))).eval Hz =
      PMF.pure (some ⟨sk.kid, sk.full⟩) := by
  rw [hL.pk _ _ _ _ h, wValidate, Function.partialInv_left T.pk_inj]
  exact eval_of_val (Seeding.checkKey_keyGen T.supported T.completePk T.costPk.det h)

omit hY in
/-- Without deviation, the function of an honest key is direct evaluation. -/
theorem keyFn_honest {Hz seed a sk} (h : ((C.seeding N).keyGen seed).val Hz = some (some (a, sk)))
    (t x) : (keyFn T.W T.Good ⟨sk.kid, sk.full⟩ 1 t x).eval Hz =
      (((C.seeding N).wPrf T.W sk.kid sk.coins.k t x).eval Hz).map (Option.map encD) := by
  have f := Seeding.keyFacts T.supported h
  refine (T.keyFn_gives ..).trans (Eq.trans ?_ ((congrArg _ (T.wPrf_gives ..)).trans
    (PMF.pure_map ..)).symm)
  rw [show (C.suite N).keyOf T.Good sk.full = _ from T.determined.keyOf f.cert f.K2 f.mat]
  cases T.pointOf Hz sk.kid sk.coins.k t x with
  | none => rfl
  | some p =>
    exact congrArg (fun F : P.F => PMF.pure (some (encD (Hz (.inl (.inl (.h2 sk.kid p.1 p.2.1 F))))))) (one_mul _)

theorem evaluate_snd (k t x) : (((typed T.W Y T.Good).evaluate k t x).eval H).map Prod.snd =
    (((C.seeding N).wPrf T.W k.1.kid k.1.coins.k t x).eval (zf H)).map (Option.map encD) := by
  simp only [typed, eval_map, eval_zf, ← hY.evaluate, PMF.map_comp]; rfl

theorem consistent (hL : T.Lens) : (typed T.W Y T.Good).Consistent H := fun s _ l sk pk h t x => by
  obtain ⟨seed, a, hk, rfl⟩ := of_keyGen hY h
  rw [evaluate_snd hY, ← keyFn_honest hk]
  simp only [typed, eval_zf, eval_bind, wValidate_keyGen hL hk, PMF.pure_bind]

theorem loads (hL : T.Lens) {s l sk pk}
    (h : May H ((typed T.W Y T.Good).keyGen s) (l, some (sk, pk))) :
    ∃ l', Gives H ((typed T.W Y T.Good).validate pk (some ((typed T.W Y T.Good).ref sk)))
      (l', some ⟨sk.1.kid, sk.1.full⟩) := by
  obtain ⟨seed, a, hk, rfl⟩ := of_keyGen hY h
  obtain ⟨l', o, h1, h2⟩ := validate_eq hY (H := H) (T.W.pk (sk.1.pk, sk.1.π))
    (some ((typed T.W Y T.Good).ref sk))
  obtain rfl := eq_of_pure (h1.symm.trans (wValidate_keyGen hL hk))
  exact ⟨l', h2.trans (congrArg (fun o => PMF.pure (l', o)) (by simp [typed, Option.filter]))⟩

/-- The function of a validated key. -/
theorem fn_eq {pk r l ck} (h : May H ((typed T.W Y T.Good).validate pk r) (l, some ck)) (r' t x) :
    ((typed T.W Y T.Good).fn pk r' t x).eval H = (keyFn T.W T.Good ck 1 t x).eval (zf H) := by
  simp only [typed, eval_zf, eval_bind, of_validate hY h, PMF.pure_bind]

end Setting
end Sylvanite.Final
