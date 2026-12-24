import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceDummyCode
import Sylvanite.Proof.Impl.ReduceDummyBooks
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Math.Final.LawsKey
/-! dummy.rs computes the simulated client of `scheme`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Function ENNReal

namespace Sylvanite.Impl.Dummy
open Final Params Hash Seeding Suite Code Cost Privacy
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (wf : Ctx.WF cx C)

/-- The proof-system code refines the proof systems of `T` under every hash function. -/
structure Envs where
  nz : ∀ O, @NizkLink O (Hashing.oracle O) cx P C wf N (T.E.cl.typedFn O) (T.E.pk.typedFn O)
  encCl : ∀ O, letI := Hashing.oracle O; (nz O).encCl = T.wcl
  encPk : ∀ O, letI := Hashing.oracle O; (nz O).encPk = T.E.w
  wc : ∀ O π, letI := Hashing.oracle O; (nz O).wfCl π
  wk : ∀ O π, letI := Hashing.oracle O; (nz O).wfPk π

theorem ev {α} (O : Bytes → Block) (c : (C.seeding N).M α) :
    ((liftR c : Comp (TQ C N) (TR C N) α).subst T.β.lower).eval (R := fun _ => Block) O =
      c.eval (T.β.typedFn O) :=
  (T.eval_subst_lower O _).trans (Comp.eval_subst_of _ _ _ (fun _ => rfl) c)

theorem ev_map {α β} (O : Bytes → Block) (f : α → β) (c : (C.seeding N).M α) :
    ((f <$> liftR c : Comp (TQ C N) (TR C N) β).subst T.β.lower).eval (R := fun _ => Block) O =
      (c.eval (T.β.typedFn O)).map f := by
  rw [Comp.subst_map, Comp.eval_map, ev]

theorem eval_zl {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) {α} (c : S.M α) :
    (Z.lift c).eval H = c.eval (induced H) :=
  Comp.eval_subst_of _ H _ (fun q => Comp.eval_of_val (val_base H q)) c

theorem eval_retryN {Q α} {R : Q → Type} (H : ∀ q, R q) (c : Comp Q R (Option α)) (n) :
    (retryN c n).eval H = triesLaw (c.eval H) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [retryN, Comp.eval_bind, triesLaw]; congr 1; funext o
    cases o; exacts [by rw [← ih]; exact Comp.eval_map .., rfl]

theorem triesLaw_map {α β} (p : PMF (Option α)) (f : α → β) (n) :
    (triesLaw p n).map (Prod.map id (Option.map f)) = triesLaw (p.map (Option.map f)) n := by
  induction n with
  | zero => exact PMF.pure_map ..
  | succ n ih =>
    rw [triesLaw, triesLaw, PMF.map_bind, PMF.bind_map]; congr 1; funext o
    cases o with
    | none => simp only [← ih, PMF.map_comp, Function.comp, Option.map_none]; rfl
    | some a => exact PMF.pure_map ..

/-- A request with its session. -/
noncomputable def pack (kid : Digest) (t : Consts.Tag P) (o : (C.suite N).Request × (P.Slot → P.F)) :
    Bytes × Option (Final.Dummy P) := (T.W.req o.1, some (kid, t, o.1.ct, o.2))

noncomputable def att (O : Bytes → Block) (ck : (C.suite N).ClientKey) (_ : Bytes)
    (h : Consts.Tag P × (Fin P.e → P.F)) : PMF (Option (Bytes × Option (Final.Dummy P))) :=
  (((C.suite N).dummyAttempt ck h.1 h.2).eval (T.clFn O)).map (Option.map (pack T ck.kid h.1))

noncomputable def ver (O : Bytes → Block) (st : Option (Final.Dummy P))
    (sel : Fin P.nChk → Option (Fin P.nMain)) (resp : Bytes) : Bool :=
  st.any fun x => (partialInv T.W.resp resp).any (verdictOf (S := C.suite N)
    (fun y v => T.β.typedFn O (.inl (.inl (.hc x.1 x.2.1 x.2.2.1 y v)))) x.2.2.2 sel)

theorem inv_tag (t : Consts.Tag P) : partialInv T.W.tag t.1.1 = some t := partialInv_left T.W_ok.tag t

theorem start_none {O} {ck : (C.suite N).ClientKey} {info} {lens : List ℕ} (h : (lens.length ≠ P.nMain ∨ ∃ n ∈ lens, 65535 ≤ n) ∨
    ∀ t : Consts.Tag P, info = t.1.1 →
      C.hashes.toH (T.β.typedFn O (.inl (.inl (.ht ck.kid t)))) = none) :
    (((clientSim T.W T.Good).start ck info lens).subst T.β.lower).eval (R := fun _ => Block) O = PMF.pure (0, none) := by
  dsimp only [clientSim]
  rcases e : partialInv T.W.tag info with _ | t
  · rfl
  dsimp only
  split_ifs with c
  · rfl
  erw [ev_map, eval_zl, dummyBlind, Comp.eval_bind, Suite.eval_hash, PMF.pure_bind,
    (h.resolve_left c) t (partialInv_some e).symm]
  exact PMF.pure_map ..

theorem start_some {O} {ck : (C.suite N).ClientKey} {lens : List ℕ} (c : ¬ (lens.length ≠ P.nMain ∨ ∃ n ∈ lens, 65535 ≤ n))
    {t : Consts.Tag P} {h} (e : C.hashes.toH (T.β.typedFn O (.inl (.inl (.ht ck.kid t)))) = some h) :
    (((clientSim T.W T.Good).start ck t.1.1 lens).subst T.β.lower).eval (R := fun _ => Block) O =
      triesLaw (att T O ck t.1.1 (t, h)) P.blindTries := by
  dsimp only [clientSim]
  rw [inv_tag]
  dsimp only
  rw [if_neg c]
  erw [ev_map, eval_zl, dummyBlind, Comp.eval_bind, Suite.eval_hash, PMF.pure_bind, e]
  exact (congrArg _ ((Suite.eval_liftCl ..).trans (eval_retryN ..))).trans (triesLaw_map ..)

theorem eval_simAccept {S : Suite} (H : ∀ q, S.R q) (kid t ct z r) :
    (S.simAccept kid t ct z r).eval H =
      S.Dsel.map fun sel => verdictOf (fun y v => H (.inl (.hc kid t ct y v))) z sel r := by
  unfold simAccept verdictOf
  by_cases c1 : ∃ i, r.y i ^ S.P.l ≠ 1
  · rw [if_pos c1, show (fun sel => _) = fun _ => false from funext fun _ => decide_eq_false fun a =>
      c1.elim fun i h => h (a.1 i)]
    exact (PMF.map_const ..).symm
  rw [if_neg c1]
  push Not at c1
  simp only [c1, implies_true, true_and]
  split_ifs
  · exact (PMF.map_const ..).symm
  · simp only [Comp.eval_bind, Comp.eval_coin, Suite.eval_hash, PMF.pure_bind]; rfl

theorem finish_some (O x resp) :
    ((((clientSim T.W T.Good).finish (some x) resp).subst T.β.lower).eval (R := fun _ => Block) O).map
      (fun o => (o.1.1, o.1.2.isSome, o.2)) =
      (C.suite N).Dsel.map fun s => (0, ver T O (some x) s resp, none) := by
  obtain ⟨kid, t, ct, z⟩ := x
  dsimp only [clientSim, ver, Option.any_some]
  rcases partialInv T.W.resp resp with _ | r
  · exact (PMF.pure_map ..).trans (PMF.map_const ..).symm
  dsimp only
  erw [ev_map, eval_zl, eval_simAccept, PMF.map_comp, PMF.map_comp]
  congr 1; funext s
  simp only [Function.comp, Option.any_some]
  split <;> simp_all <;> assumption

theorem read_eval {α} (g : (C.seeding N).BT → α) (σ) (O : Bytes → Block) :
    (g <$> T.β.read (.inr (.btape σ))).eval (R := Bridge.RB Bytes Block) O =
      PMF.pure (g (C.blindTape O σ)) := by
  rw [Comp.eval_map, Comp.eval_of_val (T.β.val_read O _), PMF.pure_map]
  exact congrArg (fun x => PMF.pure (g x)) ((Consts.hashEqs T.fits T.E O).btape σ)

theorem sel_law (σ) : Sylvanite.out (unif (Bridge.RB Bytes Block))
    ((C.seeding N).sel <$> T.β.read (.inr (.btape σ))) [] = (C.suite N).Dsel := by
  classical
  have m : Sylvanite.out (unif (Bridge.RB Bytes Block))
      ((C.seeding N).sel <$> T.β.read (.inr (.btape σ))) [] =
      (Sylvanite.out (unif _) (T.β.read (.inr (.btape σ))) []).map (C.seeding N).sel := by
    simp [Sylvanite.out, PMF.map_comp, Function.comp_def]
  rw [m, out_read]
  have := uniform_update (M := fun _ : Consts.BlindId P => Strm C.B) (.inl ())
    fun b => PMF.pure (C.sel (b (.inl ())))
  simp only [Function.update_self, PMF.bind_const] at this
  exact this.symm

open Classical in
theorem again_eval {O pk o} (e : ((C.seeding N).wValidate T.W (Final.cut pk)).val (T.β.typedFn O) = some o)
    (det : ∀ st K π, ((N.cl.verify st K π).val (T.clFn O)).isSome) (info req resp) {b : Bool}
    (hb : b = true ↔ ∃ ck t r, o = some ck ∧ partialInv T.W.tag info = some t ∧
      partialInv T.W.req (Final.cut req) = some r ∧
      ∃ h, C.hashes.toH (T.β.typedFn O (.inl (.inl (.ht ck.kid t)))) = some h ∧
        (N.cl.verify ⟨ck.kid, t, h, r.ct⟩ ck.K r.π).val (T.clFn O) = some true) :
    (T.strE.again pk info req resp).eval O = PMF.pure (0, if b then some resp else none) := by
  refine (ev_map T O _ _).trans ((congrArg _ (Comp.eval_of_val ?_)).trans (PMF.pure_map ..))
  have no : ∀ {p : Prop}, (b = true → False) → some none = some (if b then some resp else none) :=
    fun h => by rw [if_neg h]
  unfold Final.again
  rcases e1 : partialInv T.W.tag info with _ | t <;> rw [e1] at hb
  · exact no (p := True) fun c => by simpa using hb.1 c
  rcases e2 : partialInv T.W.req (Final.cut req) with _ | r <;> rw [e2] at hb
  · exact no (p := True) fun c => by simpa using hb.1 c
  simp only [Comp.val_bind, e, Option.bind_some]
  rcases o with _ | ck
  · exact no (p := True) fun c => by simpa using hb.1 c
  simp only [Option.some.injEq, exists_and_left, exists_eq_left'] at hb
  simp only [val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some]
  rcases e3 : C.hashes.toH (T.β.typedFn O (.inl (.inl (.ht ck.kid t)))) with _ | h <;>
    rw [e3] at hb <;> erw [e3]
  · exact no (p := True) fun c => by simpa using hb.1 c
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (det ⟨ck.kid, t, h, r.ct⟩ ck.K r.π)
  simp only [Option.some.injEq, exists_eq_left', hv] at hb
  erw [Comp.val_map, Suite.val_liftCl, hv, Bool.eq_iff_iff.2 hb]; rfl

theorem permit_eval {O r info n} {b : Bool} (hb : b = true ↔ ∃ kid, ∃ t : Consts.Tag P, r = kref C kid ∧
    info = t.1.1 ∧ n < 65535 ∧ (C.hashes.toH (T.β.typedFn O (.inl (.inl (.ht kid t))))).isSome) :
    (((lastT T.W T.Good).permit r info n).subst T.β.lower).eval (R := fun _ => Block) O =
      PMF.pure (0, b) := by
  have inj : Injective (kref C) := fun _ _ e => encD_injective (List.cons.inj e).2
  dsimp only [lastT]
  cases b with
  | true =>
    obtain ⟨kid, t, rfl, rfl, c, v⟩ := hb.1 rfl
    rw [partialInv_left inj, inv_tag]
    dsimp only
    rw [if_neg (by omega)]
    erw [ev_map, eval_zl, Suite.eval_hash, PMF.pure_map, v]
  | false =>
    split
    swap; · rfl
    rename_i kid t e1 e2
    split_ifs with c
    · rfl
    erw [ev_map, eval_zl, Suite.eval_hash, PMF.pure_map]
    congr 2
    exact Bool.eq_false_iff.2 fun v => by
      simpa using hb.2 ⟨kid, t, (partialInv_some e1).symm, (partialInv_some e2).symm, by omega, v⟩

variable {T wf} (F : Envs T wf)

noncomputable abbrev Envs.env (O) : @Env O (Hashing.oracle O) :=
  letI := Hashing.oracle O
  { cx := cx, P := P, C := C, N := N, H := T.β.typedFn O, wf := wf, nz := F.nz O
    eqs := F.encPk O ▸ Consts.hashEqs T.fits T.E O }

theorem Envs.codec (O) : @Env.codec O (Hashing.oracle O) (F.env O) = T.W :=
  congr (congrArg _ (F.encCl O)) (F.encPk O)

theorem keys_of {O} {o : Option keygen.Key} {o'} (h : Option.Rel (@Env.KeyRep O (Hashing.oracle O) (F.env O)) o o') :
    Option.Rel (KeyOf wf N) o o' := by
  cases h with
  | none => exact .none
  | some h => exact .some (@KeyOf.of O (Hashing.oracle O) (F.env O) _ _ h)

def Dm (d : dummy.Dummy) (st : Option (Final.Dummy P)) : Prop := ∃ x, st = some x ∧ DmOf d x

theorem again_of (O) {pk o} (e : ((C.seeding N).wValidate T.W (Final.cut pk)).val (T.β.typedFn O) = some o)
    {key ck} (ho : o = some ck) (hk : @Env.KeyRep O (Hashing.oracle O) (F.env O) key ck) (info req) :
    @dummy.verified (Hasher.oracle O) cx key info req ⦃ b => ∀ resp,
      (T.strE.again pk (bs info) (bs req) resp).eval O = PMF.pure (0, if b then some resp else none) ⦄ := by
  letI := Hashing.oracle O
  refine WP.spec_mono (verified_val (F.env O) (F.wc O) hk info req) fun b hb resp =>
    again_eval T e (F.nz O).detVerCl _ _ _ (hb.trans ?_)
  rw [F.codec, ho]
  exact ⟨fun ⟨t, r, x⟩ => ⟨ck, t, r, rfl, x⟩, fun ⟨_, t, r, e, x⟩ => by cases e; exact ⟨t, r, x⟩⟩

noncomputable def clientCode : ClientCode cx T.strS T.strL T.strX T.strE T.ε where
  T := Consts.Tag P × (Fin P.e → P.F)
  Sel := Fin P.nChk → Option (Fin P.nMain)
  Key := KeyOf wf N
  Tw tw info h := info = h.1.1.1 ∧ TwOf wf tw h.2
  Dm := Dm
  Src := SrcOf P
  att := att T
  sel := (C.suite N).Dsel
  ver := ver T
  spent := none
  nOut := ⟨wf.num.nMain.symm, by have := wf.num.small; show P.nMain ≤ _; omega⟩
  out := rfl
  nameRef _ := rfl
  lastOut := lastOut T
  patch := patch T
  verdict _ _ _ _ _ := rfl
  req_id := req_id_spec T wf
  parse := Dummy.parse_spec T wf
  load O pk := by
    letI := Hashing.oracle O
    refine WP.spec_mono (load_val (F.env O) (F.wc O) (F.wk O) pk) fun o ⟨o', v, r⟩ => ⟨o', ?_, keys_of F r⟩
    rw [F.codec] at v
    exact (spec_validate none v).trans (by cases o' <;> rfl)
  vet O pk r := by
    letI := Hashing.oracle O
    refine WP.spec_mono (vet_val (F.env O) (F.wc O) (F.wk O) pk r) fun o ⟨o', v, x⟩ => ⟨_, ?_, keys_of F x⟩
    rw [F.codec] at v
    exact spec_validate (some (bs r)) v
  stored O sh r := by
    letI := Hashing.oracle O
    exact WP.spec_mono (stored_val (F.env O) sh r) fun o ⟨o', v, x⟩ => ⟨_, spec_stored (bs r) v, keys_of F x⟩
  reference key ck h := by
    letI := Hashing.oracle fun _ => 0
    exact WP.spec_mono (reference_val (F.env _) key.kid) fun r x => ⟨by rw [x.1, h.kid]; rfl, x.2⟩
  prepare O key ck info m o hk ho := by
    letI := Hashing.oracle O
    refine WP.spec_mono (prepare_val (F.env O) key info m o ho) ?_
    rw [hk.kid]
    rintro r (⟨rfl, x⟩ | ⟨c, tw, t, h, rfl, e, v, x⟩)
    · exact start_none T x
    · refine ⟨(t, h), ⟨e, x⟩, ?_, ?_⟩
      · have := (not_or.1 c).1
        simp only [List.length_map, List.length_drop, ne_eq, not_not] at this
        show m.val.length = o.val + P.nMain
        have : o.val ≤ m.val.length := ho
        omega
      · rw [e, ← wf.num.tries.1]; exact start_some T c v
  blind H key ck info tw h hk htw := by
    classical
    let σ := digestV (Array.repeat num(digestWords)#usize 0#u64)
    let g := fun tp => (Setting.onTape (T.clFn H) ck h.1 h.2 tp).map (pack T ck.kid h.1)
    refine ⟨g <$> T.β.read (.inr (.btape σ)), ?_, fun H' O' hn => ?_⟩
    · have m : Sylvanite.out (unif (Bridge.RB Bytes Block)) (g <$> T.β.read (.inr (.btape σ))) [] =
          (Sylvanite.out (unif _) (T.β.read (.inr (.btape σ))) []).map g := by
        simp [Sylvanite.out, PMF.map_comp, Function.comp_def]
      erw [m, out_read]
      have := (T.attempt_close (T.clFn H) ck h.1 h.2).map (Option.map (pack T ck.kid h.1))
      rw [PMF.map_comp] at this
      exact this
    · letI := Hashing.oracle (blend notCoins H' O')
      refine WP.spec_mono (blind_val (F.env _) hk info htw.1 htw.2) fun r x =>
        ⟨g (C.blindTape O' σ), read_eval T _ _ _, ?_⟩
      rw [F.codec] at x
      have e : Setting.onTape (T.clFn (blend notCoins H' O')) ck h.1 h.2 (C.blindTape (blend notCoins H' O') σ) =
          Setting.onTape (T.clFn H) ck h.1 h.2 (C.blindTape O' σ) := by
        rw [clFn_near T (near_blend hn O'), blindTape_blend T.fits]
      replace x := e ▸ (show Option.Rel _ r (Setting.onTape (T.clFn _) ck h.1 h.2 _) from x)
      dsimp only [g]
      generalize Setting.onTape (T.clFn H) ck h.1 h.2 (C.blindTape O' σ) = y at x ⊢
      cases x with
      | none => exact .none
      | some x => exact .some ⟨x.1, x.2.1, _, rfl, x.2.2⟩
  answer := by
    rintro O d _ ⟨x, rfl, h⟩
    letI := Hashing.oracle O
    refine WP.spec_mono (answer_val (F.env O) h) fun r ⟨rs, a, b, c⟩ => ⟨?_, c⟩
    rw [F.codec] at b
    refine (ev T O _).trans (Comp.eval_of_val ?_)
    rw [b]; erw [Comp.val_map, a]; rfl
  pick := ⟨_, sel_law T (digestV (Array.repeat num(digestWords)#usize 0#u64)), fun H O' => by
    letI := Hashing.oracle (blend notCoins H O')
    refine WP.spec_mono (sources_spec (F.env _) _) fun r x =>
      ⟨_, read_eval T _ _ _, ?_⟩
    have := congrFun (blindTape_blend T.fits H O' (digestV (Array.repeat num(digestWords)#usize 0#u64))) (.inl ())
    exact (congrArg (fun s => SrcOf P r (C.sel s)) this).mp x⟩
  accepts := by
    rintro O d _ src s resp ⟨x, rfl, h⟩ hs
    letI := Hashing.oracle O
    refine WP.spec_mono (accepts_val (F.env O) (F.wc O) (F.wk O) h hs resp) fun b e => ?_
    rw [F.codec] at e; exact e
  finish := by rintro H d _ resp ⟨x, rfl, -⟩; exact finish_some T H x resp
  finish_spent _ _ := rfl
  again O pk info req := by
    letI := Hashing.oracle O
    unfold dummy.again
    step with load_val (F.env O) (F.wc O) (F.wk O) pk as ⟨o, o', v, r⟩
    rw [F.codec] at v
    cases r with
    | none => exact (WP.spec_ok _).2 fun resp => again_eval T v (F.nz O).detVerCl _ _ _ (by simp)
    | some r => exact again_of F O v rfl r info req
  verified O key ck info req hk := by
    letI := Hashing.oracle O
    step with renew_val (F.env O) hk as ⟨k, hk'⟩
    obtain ⟨b, e, -⟩ := WP.spec_imp_exists (verified_val (F.env O) (F.wc O) hk' info req)
    refine e ▸ (WP.spec_ok _).2 fun pk r resp v => ?_
    obtain ⟨o, eo⟩ := ((T.det_wValidate (Final.cut pk)).eval_pure (H := T.β.typedFn O))
    have vo := (T.det_wValidate (Final.cut pk)).val_of_eval eo
    have : o.filter _ = some ck := congrArg Prod.snd
      ((PMF.mem_support_pure_iff _ _).1 (((spec_validate (Good := T.Good) (some r) vo).symm.trans v) ▸
        (PMF.mem_support_pure_iff _ _).2 rfl))
    obtain ⟨b', e', x⟩ := WP.spec_imp_exists (again_of F O vo (Option.filter_eq_some_iff.1 this).1 hk' info req)
    cases Result.ok_injective (e.symm.trans e')
    exact x resp
  permit O r info len := by
    letI := Hashing.oracle O
    exact WP.spec_mono (permit_val (F.env O) r info len) fun b x => permit_eval T x
  near H O h := ⟨by funext ck i t; rw [att, att, clFn_near T h],
    funext₃ fun st s r => congrArg st.any (funext fun x => congrArg (Option.any · _) (congrArg
      (verdictOf (S := C.suite N) · x.2.2.2 s) (funext₂ fun y v => hc_near T h _ _ _ y v))), validate_near T h, stored_near T h, start_near T h⟩
  parse_two := parse_two T
  quiet := quiet T

section
open Nizk Consts Suites
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  {h : C.Fits} {f : ProofFits c k}

noncomputable def Envs.of {hc lam a hk ε hf hN w b hB Good hG}
    (L : ∀ O, Nonempty (@Link O (Hashing.oracle O) _ _ _ _ _ _ _ _ _ wf h f)) :
    Envs (Setting.of h f hc (lam := lam) (a := a) hk (ε := ε) hf hN (w := w) (b := b) hB (Good := Good) hG) wf where
  nz O := letI := Hashing.oracle O; (L O).some.nz
  encCl O := letI := Hashing.oracle O; (L O).some.encCl
  encPk O := letI := Hashing.oracle O; (L O).some.encPk
  wc O := letI := Hashing.oracle O; (L O).some.wfCl
  wk O := letI := Hashing.oracle O; (L O).some.wfPk

protected noncomputable def _root_.Sylvanite.SuiteId.envs (s : SuiteId) (wf : Ctx.WF cx s.C) (e : cx.s = s.rust) : Envs s.setting wf :=
  .of fun O => @SuiteId.link O (Hashing.oracle O) s cx wf e
end

end Sylvanite.Impl.Dummy
