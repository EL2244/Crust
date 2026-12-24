import Sylvanite.Proof.Leak.Final.Shapes
import Sylvanite.Proof.Leak.AnyHash
import Sylvanite.Proof.Leak.ConstantTime
/-! Evaluation, the test of an output and the loaders of public keys. -/
open Aeneas Aeneas.Std Result sylvanite_core Function
set_option linter.unusedVariables false

namespace Sylvanite.Impl.Code
open Final Bridge Leak Seeding
set_option linter.unusedSectionVars false
variable [δ : Dict]

theorem out_of {X V α : Type} {view : X → V} {f : X → Result α} {t : X → Trace} {s : X → Sim α}
    (h : Simulates view f t s) (x y) {a} (v : view x = view y) (e : f x = ok a) :
    out (s y) (pubs (t x)) = t x := by
  obtain ⟨b, hb⟩ := h x y a v e
  rw [out, hb, value_ok]; rfl

theorem blank_fits {b : Bytes} : Fits (blank b.length) ↔ Fits b := by simp [Fits, blank]

theorem blank_slice (x : Str) : ∃ y, slice (blank x.length) = some y ∧ lenS x = lenS y := by
  obtain ⟨y, e, h⟩ := slice_of_fits (b := blank x.length) (by rw [← len_bv, blank_fits]; exact fits_bv x)
  exact ⟨y, e, by have := congrArg List.length h; rw [len_bv] at this; simpa [blank, lenS] using this.symm⟩

theorem slice_long {b : Bytes} (h : ¬ Fits b) : slice b = none := dif_neg h
theorem slice_of_bv (x : Str) : slice (bv x) = some x := by
  rw [slice, dif_pos (fits_bv x)]
  exact congrArg some ((Slice.eq_iff _ _).2 (by simp [bv, bytesV, Function.comp_def]))

theorem Val.uniq {α} {H} {p : Comp Bytes (RB Bytes Block) α} {a b} (h : Val H p a) (h' : Val H p b) : a = b := by
  simpa using congrArg PMF.support (h.symm.trans h')

theorem ok_of_andThen {α β} {x : Out α} {f : α → Out β} {r} (e : andThen x f = ok r) : ∃ a, x = ok a :=
  (bind_eq_ok e).imp fun _ h => h.1

theorem Gives.ok {α β ε : Type} {R : α → β → Prop} {x : Result (core.result.Result α ε)} {o} (h : Gives R x o) :
    ∃ r, x = ok r := h.elim (fun ⟨_, e, _⟩ => ⟨_, e⟩) fun ⟨_, _, e, _⟩ => ⟨_, e⟩

theorem Gives.and {α β ε : Type} {R : α → β → Prop} {S : α → Prop} {x : Result (core.result.Result α ε)} {o}
    (h : Gives R x o) (s : ∀ a b, x = .ok (.Ok a) → R a b → S a) : Gives (fun a b => R a b ∧ S a) x o :=
  h.imp id fun ⟨a, b, e, e', r⟩ => ⟨a, b, e, e', r, s a b e r⟩

section spec
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {L : N.Shows}
  {Good : P.PkWit → Prop} {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {O : Bytes → Block}

theorem specL_evaluate {k t x o} (h : (Leak.evaluate W k.1 t x).val (β.typedFn O) = some o) :
    Val O ((scheme W (parties L W) Good β).evaluate k t x) (o.1, o.2.map encD) :=
  val_lower (by simp only [Final.typed, Comp.val_map, val_liftR, parties, h]; rfl)

theorem specL_verify {k t x y o} (h : (Leak.verify W k.1 t x y).val (β.typedFn O) = some o) :
    Val O ((scheme W (parties L W) Good β).verify k t x y) o :=
  val_lower (by simp only [Final.typed, val_liftR, parties, h])

theorem specL_validate {pk o} (r) (h : ((C.seeding N).wValidate W (Final.cut pk)).val (β.typedFn O) = some o) :
    Val O ((scheme W (parties L W) Good β).validate pk r) ((0, []), o.filter fun k => r.all (· = kref C k.kid)) :=
  val_lower (val_up h _ _)

theorem specL_stored {sh o} (r) (h : (loadShort C N sh).val (β.typedFn O) = some o) :
    Val O ((scheme W (parties L W) Good β).stored sh r) ((0, []), o.filter fun k => r = kref C k.kid) :=
  val_lower (val_up h _ _)

theorem loadShort_val (sh) : ∃ o, (loadShort C N sh).val (β.typedFn O) = some o := by
  unfold loadShort; split
  · exact ⟨_, rfl⟩
  simp only [val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some]
  split
  · simp [kidFrom]
  · exact ⟨_, rfl⟩

theorem validateL (hv : ∀ b, (((C.seeding N).wValidate W b).val (β.typedFn O)).isSome) {pk r o}
    (h : Val O ((spec W Good β).validate pk r) (0, o)) :
    Val O ((scheme W (parties L W) Good β).validate pk r) ((0, []), o) := by
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (hv (Final.cut pk))
  obtain rfl := (Prod.mk.inj (h.uniq (spec_validate r e))).2; exact specL_validate r e

theorem storedL {sh r o} (h : Val O ((spec W Good β).stored sh r) (0, o)) :
    Val O ((scheme W (parties L W) Good β).stored sh r) ((0, []), o) := by
  obtain ⟨w, e⟩ := loadShort_val (β := β) (O := O) sh
  obtain rfl := (Prod.mk.inj (h.uniq (spec_stored r e))).2; exact specL_stored r e
end spec

theorem match_evaluate {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x y, SkT E a b → ∃ l o, Val O ((specL E β L Good).evaluate b.1 (bv x) (bv y)) (l, o) ∧
      Gives Eq ((apiCalls E.cx.s.id twice).evaluate a x y) o ∧ Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.value x.length y.length) l true ((apiTraces O E.cx.s.id twice).evaluate a x y) := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b x y ⟨h, _⟩
  obtain ⟨o, v, g⟩ := (api_meets (Good := Good) K.facts twice).evaluate a b.1 x y h
  obtain ⟨r, er⟩ := g.ok.elim fun _ => ok_of_andThen
  have hs : E.ServerRep a.key b.1.1 := by obtain ⟨-, -, -, -, -, -, hs, -⟩ := h; exact hs
  obtain ⟨d, ed, w, hw, rfl⟩ := WP.spec_imp_exists (K.core.evaluate _ _ x y hs.ek)
  rw [K.facts.hash] at hw
  have p := (Of.sylvanite_core.api.Server.evaluate.dec.sound_8 δ.d a y x δ.quiet).run er
  rw [K.api.evaluate _ _ _ h.cx, ed] at p
  have e := (val_evaluate E.codec (β.typedFn O) b.1.1 (bv x) (bv y)).symm
  rw [Comp.val_map] at e
  erw [hw] at e
  obtain rfl := (Prod.mk.inj (v.uniq (spec_evaluate e))).2
  refine ⟨w.1, _, specL_evaluate hw, g, _, rfl, ?_⟩
  obtain ⟨x', ex, lx⟩ := blank_slice x
  obtain ⟨y', ey, ly⟩ := blank_slice y
  simp only [on₂, ex, ey, Option.bind_some, Option.map_some, Option.getD_some, Result.ok_injective p]
  exact congrArg (fun t => some (true, t)) (out_of (AnyHash.evaluate (δ.pair O fun _ => 0)) (a, y, x)
    (server₀ E.cx E.P, y', x') (Prod.ext (server_shape K.facts h) (Prod.ext ly lx)) er)

theorem exported_eq {𝒪 : Bytes → Block} [Hashing 𝒪] {E : Env} {β n L c} (K : Known E β n L c) {a b} (h : SkRel E a b) :
    (Tr.seq (Of.sylvanite_core.api.Server.evaluation_key.tr a) a.evaluation_key fun ek =>
      Of.sylvanite_core.api.Evaluator.load.tr E.cx.s.id ek.deref) = exported E.cx E.P := by
  have sh := server_shape K.facts h
  have cx := h.cx
  obtain ⟨-, -, -, -, -, -, hs, -⟩ := h
  obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (K.facts.refines.putEk _ _ _ hs.ek)
  rw [← K.facts.server.evaluationKey _ cx] at ev
  have hv' := (congrArg bytesV (deref_val v)).trans hv
  obtain ⟨r, er, -⟩ := WP.spec_imp_exists (K.facts.refines.loadEk v.deref)
  obtain ⟨r', er'⟩ : ∃ r', api.Evaluator.load E.cx.s.id v.deref = ok r' := by
    rw [K.facts.evaluator.load, er]; cases r
    exacts [⟨_, via_ok ..⟩, ⟨_, via_err ..⟩]
  have p := (Of.sylvanite_core.api.Evaluator.load.dec.sound E.cx.s.id v.deref).pubs_eq er'
    (by rw [K.api.loadEk]; exact K.core.loadEk _ _ _ hv')
  have q := (good.sylvanite_core.api.Server.evaluation_key a).quiet
  have l : lenS v.deref = lenS (zeros 0#u8 (num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1))).deref := by
    rw [lenS_zeros _ (by have := E.wf.num.small; omega)]
    have k : ∀ d k, (E.C.encEk d k).length = 2 + num(digestBytes) + (E.P.e + 1) * num(fpBytes) := fun d k => by
      rw [Consts.encEk, List.length_append, List.length_append, length_encD, Params.length_encFs]; rfl
    have := (congrArg List.length hv').trans (k _ _)
    rw [bytesV, List.length_map] at this
    rw [lenS]; omega
  have h1 := out_of Api.evaluation_key.simulates a (server₀ E.cx E.P) sh ev
  have h2 := out_of Api.evaluator_load.simulates (E.cx.s.id, v.deref)
    (E.cx.s.id, (zeros 0#u8 (num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1))).deref) (congrArg (E.cx.s.id, ·) l) er'
  dsimp only at h1 h2
  rw [q] at h1; rw [p] at h2
  rw [exported, Tr.seq, ev, Tr.after_ok, h1, h2]

theorem match_verify {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x y z, SkT E a b → ∃ l v, Val O ((specL E β L Good).verify b.1 (bv x) (bv y) (bv z)) (l, v) ∧
      (apiCalls E.cx.s.id twice).verify a x y z = .ok v ∧ Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.check x.length y.length z.length) l true ((apiTraces O E.cx.s.id twice).verify a x y z) := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b x y z ⟨h, _⟩
  obtain ⟨o, v, g⟩ := (api_meets (Good := Good) K.facts twice).verify a b.1 x y z h
  obtain ⟨ek, e, hek, -⟩ := evaluator_eq K.facts h
  have er : api.Evaluator.verify ⟨E.cx, ek⟩ y x z = ok o := by
    have g : Std.bind (evaluator E.cx.s.id a) _ = _ := g
    rwa [e, Api.good, bind_ok'] at g
  obtain ⟨d, ed, w, hw, rfl⟩ := WP.spec_imp_exists (K.core.verify _ _ x y z hek)
  rw [K.facts.hash] at hw
  have p := (Of.sylvanite_core.api.Evaluator.verify.dec.sound_8 δ.d ⟨E.cx, ek⟩ y x z δ.quiet).run er
  rw [K.api.verify, ed] at p
  have e' := (val_verify E.codec (β.typedFn O) b.1.1 (bv x) (bv y) (bv z)).symm
  rw [Comp.val_map, Comp.val_map] at e'
  erw [hw] at e'
  obtain ⟨u, eu, e2⟩ := Option.map_eq_some_iff.1 e'
  have vu : Val O ((spec E.codec Good β).verify b.1 (bv x) (bv y) (bv z)) u :=
    val_lower (by simp only [Final.typed, val_liftR]; exact eu)
  obtain rfl : o = w.2 := (congrArg Prod.snd (v.uniq vu)).trans e2
  refine ⟨w.1, _, specL_verify hw, g, _, rfl, ?_⟩
  obtain ⟨x', ex, lx⟩ := blank_slice x
  obtain ⟨y', ey, ly⟩ := blank_slice y
  obtain ⟨z', ez, lz⟩ := blank_slice z
  simp only [on₂, ex, ey, ez, Option.bind_some, Option.map_some, Option.getD_some, Result.ok_injective p]
  refine congrArg (fun t => some (true, t)) ?_
  show _ = thenTr _ (evaluator E.cx.s.id a) _
  rw [thenTr, Tr.seq, e, Api.good, Tr.after_ok]
  exact congrArg₂ (· ++ ·) (exported_eq K h).symm
    (out_of (AnyHash.evaluator_verify (δ.pair O fun _ => 0)) (⟨E.cx, ek⟩, y, x, z) (⟨E.cx, ek₀ E.P⟩, y', x', z')
      (Prod.ext (evaluator_shape hek) (Prod.ext ly (Prod.ext lx lz))) er)

theorem val_parsed {O : Bytes → Block} {r : Str} {p} (ep : api.parse_ref r = ok p) {f} {u : Array U8 num(digestBytes + 1)#usize → Trace}
    (h : ∀ q, (f q).eval O = PMF.pure (u q)) :
    Val O (returned <$> parsed r f) (returned (thenTr (Of.sylvanite_core.api.parse_ref.tr r) (api.parse_ref r) u)) := by
  refine val_map _ ?_
  rw [parsed, thenTr, Tr.seq, ep, value_ok, Tr.after_ok]
  cases p with
  | Ok q => exact val_map _ (h q)
  | Err _ => rw [List.append_nil]; rfl

theorem val_traceOf {α} {O : Bytes → Block} {w : Asking (Option (α × Trace))} {a t}
    (h : w.eval O = PMF.pure (some (a, t))) : (traceOf w).eval O = PMF.pure t := val_map _ h

section
variable {𝒪 : Bytes → Block} [Hashing 𝒪] {E : Env}

theorem named_key {x : Api.Core keygen.Key} {f : Api.Ref → Out api.PublicKey} {r : Str}
    (hf : ∀ q, f q = Api.via x (Api.named E.cx q)) {a} (e : andThen (api.parse_ref r) f = ok (.Ok a)) :
    x = ok (.Ok a.key) := by
  obtain ⟨p, -, e⟩ := bind_eq_ok e
  cases p with
  | Err _ => cases Result.ok_injective e
  | Ok q =>
    dsimp only at e
    rw [hf] at e
    obtain ⟨k, ek, e⟩ := bind_eq_ok e
    cases k with
    | Err _ => cases Result.ok_injective e
    | Ok k =>
      dsimp only [Api.named] at e
      split_ifs at e <;> cases Result.ok_injective e
      exact ek

theorem ck_shape {a b} (h : CkRel E a b) (x : Expanded E.cx a.key) :
    shapePublic a = shapePublic ⟨E.cx, key₀ E.cx E.P⟩ := Prod.ext h.1 (key_shape h.2 x)
end

theorem match_validate {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ pk r, ∃ l o, Val O ((specL E β L Good).validate (bv pk) (r.map bv)) (l, o) ∧ Gives (CkT E) ((apiCalls E.cx.s.id twice).validate pk r) o ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.load (.full (bv pk) (r.map bv))) l true ((apiTraces O E.cx.s.id twice).validate pk r) := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv pk r
  obtain ⟨o, v, g⟩ := (api_meets (Good := Good) K.facts twice).validate pk r
  refine ⟨_, o, validateL (validate_isSome dv) v, g.and fun a b e h => ck_shape h (expanded_validate (b := pk) ?_), ?_⟩
  · cases r with
    | some r => exact named_key (K.facts.client.validate pk) e
    | none =>
      have e : api.PublicKey.validate_any E.cx.s.id pk = _ := e
      rw [K.facts.client.validateAny] at e
      obtain ⟨k, ek, e⟩ := bind_eq_ok e
      cases k <;> cases Result.ok_injective e
      exact ek
  · cases r with
    | none =>
      obtain ⟨a, ea⟩ := (K.total O).validateAny pk
      refine ⟨returned _, ?_, rfl⟩
      simp only [complete, Option.map_none, slice_of_bv, Option.elim_some]
      exact val_map _ (val_traceOf (seeAny_gives (fun O' => @Api.Total.validateAny O' (.oracle O') _ (K.total O') pk) (K.few.any ..) ea))
    | some r =>
      obtain ⟨p, ep, -⟩ := WP.spec_imp_exists (K.facts.common.parseRef r)
      refine ⟨returned _, ?_, rfl⟩
      simp only [complete, Option.map_some, slice_of_bv]
      exact val_parsed ep fun q => ((K.total O).validate pk q).elim fun a ea =>
        val_traceOf (seeFull_gives (fun O' => @Api.Total.validate O' (.oracle O') _ (K.total O') pk q) (K.few.full ..) ea)

theorem match_stored {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ sh r, ∃ l o, Val O ((specL E β L Good).stored (bv sh) (bv r)) (l, o) ∧ Gives (CkT E) ((apiCalls E.cx.s.id twice).stored sh r) o ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.load (.short (bv sh) (bv r))) l true ((apiTraces O E.cx.s.id twice).stored sh r) := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv sh r
  obtain ⟨o, v, g⟩ := (api_meets (Good := Good) K.facts twice).stored sh r
  refine ⟨_, o, storedL v, g.and fun a b e h =>
    ck_shape h (expanded_short (named_key (K.facts.client.fromShort sh) e)), returned _, ?_, rfl⟩
  obtain ⟨p, ep, -⟩ := WP.spec_imp_exists (K.facts.common.parseRef r)
  simp only [complete, slice_of_bv]
  exact val_parsed ep fun q => ((K.total O).fromShort sh q).elim fun a ea =>
    val_traceOf (seeShort_gives (fun O' => @Api.Total.fromShort O' (.oracle O') _ (K.total O') sh q) (K.few.short ..) ea)

theorem match_longValue {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ k x y, ¬ Fits x ∨ ¬ Fits y → ∃ l, Val O ((specL E β L Good).evaluate k x y) (l, none) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.value x.length y.length) l true [] := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv k x y h
  have s := short_codec E
  obtain ⟨l, e⟩ : ∃ l, (Leak.evaluate E.codec k.1 x y).val (β.typedFn O) = some (l, none) := by
    have e := val_evaluate E.codec (β.typedFn O) k.1 x y
    rw [wPrf_long s _ _ h, Comp.val_map] at e
    obtain ⟨⟨l, o⟩, e, e'⟩ := Option.map_eq_some_iff.1 e
    cases e'; exact ⟨l, e⟩
  refine ⟨l, specL_evaluate e, _, rfl, ?_⟩
  rcases h with h | h
  · simp only [on₂, slice_long (mt blank_fits.1 h)]; rfl
  · simp only [on₂, slice_long (mt blank_fits.1 h)]; cases slice (blank x.length) <;> rfl

theorem match_longCheck {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ k x y z, ¬ Fits x ∨ ¬ Fits y ∨ ¬ Fits z → ∃ l, Val O ((specL E β L Good).verify k x y z) (l, false) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.check x.length y.length z.length) l true [] := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv k x y z h
  have s := short_codec E
  refine ⟨(0, []), specL_verify ?_, _, rfl, ?_⟩
  · unfold Leak.verify
    rcases h with h | h | h
    · rw [not_range s.tag h]; rfl
    · rw [not_range s.input h]; cases partialInv E.codec.tag x <;> rfl
    · rw [not_range (f := encD) (fun _ => by simp) h]
      cases partialInv E.codec.tag x <;> cases partialInv E.codec.input y <;> rfl
  · rcases h with h | h | h <;> simp only [on₂, slice_long (mt blank_fits.1 h)]
    · rfl
    · cases slice (blank x.length) <;> rfl
    · cases slice (blank x.length) <;> cases slice (blank y.length) <;> rfl

theorem match_longKey {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ pk r, ¬ Fits pk ∨ (∃ x ∈ r, ¬ Fits x) → ∃ l, Val O ((specL E β L Good).validate pk r) (l, none) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.load (.full pk r)) l true [] := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv pk r h
  have R := refuses (Good := Good) (β := β) (O := O) (short_codec E) (fun _ _ _ _ _ _ => det_isSome (dp ..) _)
    (validate_isSome dv)
  refine ⟨_, validateL (validate_isSome dv) (R.validate pk r h), returned [], ?_, rfl⟩
  rcases h with h | ⟨x, rfl, h⟩
  · cases r <;> simp only [complete, slice_long h] <;> rfl
  · simp only [complete, slice_long h]; cases slice pk <;> rfl

theorem match_longShort {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ sh r, ¬ Fits sh ∨ ¬ Fits r → ∃ l, Val O ((specL E β L Good).stored sh r) (l, none) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.load (.short sh r)) l true [] := by
  let := Hashing.oracle O
  intro E β n L c K Good twice dp dv sh r h
  have R := refuses (Good := Good) (β := β) (O := O) (short_codec E) (fun _ _ _ _ _ _ => det_isSome (dp ..) _)
    (validate_isSome dv)
  refine ⟨_, storedL (R.stored sh r h), returned [], ?_, rfl⟩
  rcases h with h | h <;> simp only [complete, slice_long h]
  · rfl
  · cases slice sh <;> rfl

end Sylvanite.Impl.Code
