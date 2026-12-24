import Sylvanite.Proof.Leak.Final.Defs
import Sylvanite.Proof.Leak.AnyHash
/-! The calls of a client, and the calls that show nothing. -/
open Aeneas Aeneas.Std sylvanite_core
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Sylvanite.Impl.Code
open Final Bridge Leak Seeding Function
set_option linter.unusedSectionVars false
variable [δ : Dict]
namespace Cl

theorem lenV_zeros_of {α β : Type} (x : α) (v : alloc.vec.Vec β) {n} (h : v.val.length = n) :
    lenV (zeros x n) = lenV v := by
  subst h; simp [zeros, lenV, show v.val.length ≤ Usize.max from v.property]

theorem fits_blank {n} : Fits (blank n) ↔ n ≤ Usize.max := by simp [Fits, blank]

theorem vecs_none {l : List Bytes} : vecs l = none ↔ Usize.max < l.length ∨ ∃ x ∈ l, ¬ Fits x := by
  unfold vecs
  rcases mapM_vec l with ⟨e, h⟩ | ⟨v, e, rfl⟩
  · simp only [e, Option.bind_none, true_iff]; exact .inr h
  · have : ¬ ∃ x ∈ v.map fun v => bytesV v.val, ¬ Fits x := by
      rintro ⟨x, hx, c⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact c (by simp [Fits, bytesV])
    simp only [e, Option.bind_some, dite_eq_right_iff, reduceCtorEq, imp_false, not_le, this, or_false,
      List.length_map]

theorem vecs_blank_none {l : List Bytes} : vecs ((l.map List.length).map blank) = none ↔ vecs l = none := by
  simp [vecs_none, Fits, blank]

theorem lens_eq (v : Strs) : lens v = (bvs v).map List.length := by simp [lens, lenV, bvs, bytesV]

theorem vecs_blank (v : Strs) : ∃ w, vecs (((bvs v).map List.length).map blank) = some w ∧ lens w = lens v := by
  rcases vecs_cases (((bvs v).map List.length).map blank) with ⟨e, -⟩ | ⟨w, e, h⟩
  · rcases vecs_none.1 (vecs_blank_none.1 e) with h | ⟨x, hx, h⟩
    · have := v.property; simp [bvs] at h; omega
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact (h (by simp [Fits, bytesV])).elim
  · exact ⟨w, e, by rw [lens_eq, lens_eq, h]; simp [blank]⟩

theorem slice_blank (s : Str) : ∃ z, slice (blank s.length) = some z ∧ lenS z = lenS s := by
  obtain ⟨z, e, h⟩ := slice_of_fits (fits_blank.2 s.property : Fits (blank s.length))
  exact ⟨z, e, (len_bv z).symm.trans (by rw [h]; simp [blank, lenS])⟩

theorem slice_bv (s : Str) : slice (bv s) = some s := by
  rw [slice, dif_pos (fits_bv s)]
  exact congrArg some ((Slice.eq_iff _ _).2 (by simp [bv, bytesV, Function.comp_def]))

theorem pure_inj {α} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by simpa using congrArg PMF.support h

theorem out_eq {α : Type} {s : Sim α} {p t} (h : ∃ b, s p = .ok (b, t, [])) : out s p = t := by
  obtain ⟨b, e⟩ := h; rw [out, e, value_ok]; rfl

theorem val_firstSomeN_some {Q T α : Type} {R : Q → Type} {H : ∀ q : Q, R q} {c : T → Comp Q R (Option α)}
    {ts m a} (h : (firstSomeN c ts).val H = some (m, some a)) : ∃ t, (c t).val H = some (some a) := by
  induction ts generalizing m with
  | nil => cases h
  | cons t ts ih =>
    rw [firstSomeN, Comp.val_bind] at h
    obtain ⟨o, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases o with
    | some b => cases h; exact ⟨t, e⟩
    | none =>
      rw [Comp.val_map] at h
      obtain ⟨⟨_, _⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e; exact ih h'

section
variable {𝒪 : Bytes → Block} [Hashing 𝒪] {E : Env} {β : Bridge Bytes Block E.Z.Q E.Z.R} {L : E.N.Shows}

/-- A session keeps the tag and the inputs. -/
theorem wBlind_keeps {k t xs d m a}
    (h : (E.Z.wBlind E.codec k t xs d).val (β.typedFn hashFn) = some (m, some a)) :
    E.codec.tag a.2.tag = t ∧ E.codec.inputs a.2.inputs = xs := by
  unfold wBlind at h
  split at h
  swap; · cases h
  rename_i ht hx
  rw [← partialInv_some ht, ← partialInv_some hx]
  rw [Comp.val_map] at h
  obtain ⟨⟨m', o⟩, h', e⟩ := Option.map_eq_some_iff.1 h
  clear h; rename' h' => h
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  obtain ⟨o, rfl, rfl⟩ := Option.map_eq_some_iff.1 e'
  rw [val_blindN, Seeding.blindOn, Comp.val_bind, Suite.val_hash, Option.bind_some] at h
  split at h
  swap; · cases h
  rw [Comp.val_bind, Suite.val_forFin (v := fun i => _) fun i => by
    rw [Comp.val_map, Suite.val_hash]; rfl, Option.bind_some] at h
  split_ifs at h
  · cases h
  rw [Suite.val_liftCl] at h
  obtain ⟨t, h⟩ := val_firstSomeN_some h
  unfold Seeding.blindAttempt at h
  dsimp only at h
  split at h
  swap; · cases h
  split at h
  swap; · cases h
  rw [Comp.val_bind] at h
  obtain ⟨π, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases π
  · cases h
  · dsimp only at h; split_ifs at h <;> cases h; exact ⟨rfl, rfl⟩

theorem session_shape {st cs} (h : E.StateRep st cs) :
    shapeSession ⟨E.cx.s.id, false, st⟩ = shapeSession (session₀ E.cx E.P
      ((E.codec.tag cs.tag).length, (E.codec.inputs cs.inputs).map List.length, false)) := by
  have e1 : E.codec.tag cs.tag = bytesV st.info.val := h.info.symm
  have e2 : E.codec.inputs cs.inputs = bvs st.inputs := h.inputs.symm
  obtain ⟨w, e, hw⟩ := vecs_blank st.inputs
  have l3 : st.src.val.length = E.P.nMain + E.P.nChk := by simpa using congrArg List.length h.src
  have l5 : st.ct.val.length = 8 * E.P.ctWords := by
    refine Eq.trans ?_ ((congrArg List.length h.ct).trans (Params.Ct.length_enc cs.ct)); simp [bytesV]
  simp only [shapeSession, session₀, e1, e2]
  rw [lenV_zeros_of _ st.info (by simp [bytesV]), lenV_zeros_of _ st.src l3, lenV_zeros_of (n := E.P.nMain + E.P.nChk) _ st.blind h.blind.len,
    lenV_zeros_of _ st.ct l5]
  erw [e]; rw [Option.getD_some, hw]

omit [Hashing 𝒪] in
theorem shape_used {cx P} {s s' : api.Session} {m : Mark} (h : shapeSession s = shapeSession (session₀ cx P m))
    (e : shapeSession s' = shapeSession { s with used := true }) :
    shapeSession s' = shapeSession (session₀ cx P (m.1, m.2.1, true)) := by
  simp only [shapeSession, session₀, Prod.mk.injEq] at h e ⊢
  obtain ⟨h1, -, h⟩ := h
  obtain ⟨e1, e2, e⟩ := e
  refine ⟨e1.trans h1, e2, ?_⟩
  simp only [e, h, and_self]

omit [Hashing 𝒪] in
theorem shape_erased (s : api.Session) : shapeSession (Api.erased s) = shapeSession { s with used := true } := by
  simp [shapeSession, Api.erased, Api.each, lens, lenV]

theorem bodyL_eq {k t xs} {d : Digest} {o} (h : (Leak.blind L E.codec k t xs d).val (β.typedFn hashFn) = some o) :
    bodyL E β L k t xs (encD d) = (o.1, o.2.map (Prod.map id some)) := by
  rw [bodyL, inv_encD, Option.elim_some]; erw [h]; rfl

theorem blind_count (hL : L.Ok) {k t xs d H o} (h : (Leak.blind L E.codec k t xs d).val H = some o) :
    (E.Z.wBlind E.codec k t xs d).val H = some (o.1.1, o.2) := by
  rw [← count_blind hL, Comp.val_map, h]; rfl

theorem val_blindL (hL : L.Ok) (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (k t xs d) :
    ∃ o, (Leak.blind L E.codec k t xs d).val (β.typedFn hashFn) = some o := by
  have := val_wBlind (W := E.codec) (β := β) (O := hashFn) (fun _ _ _ _ _ _ => det_isSome (dp ..) _) k t xs d
  rw [← count_blind hL, Comp.val_map, Option.isSome_map] at this
  exact Option.isSome_iff_exists.1 this
end
end Cl
open Cl

theorem match_blindLaw {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ k x xs, ((specL E β L Good).blind k x xs).eval (R := RB Bytes Block) O =
      (specL E β L Good).seed.map (bodyL E β L k x xs) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv k x xs
  refine Eq.trans ?_ (PMF.map_comp encD _ _).symm
  show PMF.bind _ _ = PMF.bind _ _
  congr 1; funext d
  obtain ⟨o, e⟩ := val_blindL (β := β) K.ok dp k x xs d
  refine Eq.trans ?_ (congrArg PMF.pure (bodyL_eq e)).symm
  exact val_lower (p := _ <$> liftR (Leak.blind L E.codec k x xs d)) (by
    erw [Comp.val_map, val_liftR, e]; rfl)

theorem match_longBlind {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ k x xs r, slice x = none ∨ vecs xs = none → (bodyL E β L k x xs r).2 = none ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.blind x.length (xs.map List.length)) (bodyL E β L k x xs r).1 true [] := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv k x xs r h
  have s := short_codec E
  constructor
  · have : ∀ d, Leak.blind L E.codec k x xs d = pure ((0, []), none) := fun d => by
      unfold Leak.blind
      rcases h with h | h
      · rw [not_range s.tag fun c => by obtain ⟨_, e, -⟩ := slice_of_fits c; cases h.symm.trans e]
      · rw [(partialInv_none (f := E.codec.inputs)).2 ?_]
        · split <;> simp_all
        rintro ⟨a, rfl⟩
        rcases vecs_cases (E.codec.inputs a) with ⟨-, h | ⟨x, hx, h⟩⟩ | ⟨_, e, -⟩
        · have := s.main; simp [Suite.Codec.inputs] at h; erw [show E.S.P.nMain = E.P.nMain from rfl] at h; omega
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h (fits_of_le (s.input _))
        · cases h.symm.trans e
    unfold bodyL
    cases partialInv encD r
    · rfl
    · rw [Option.elim_some]; erw [this]; rfl
  · refine ⟨_, rfl, ?_⟩
    rcases h with h | h
    · rw [show slice (blank x.length) = none from dif_neg fun c => by
        obtain ⟨_, e, -⟩ := slice_of_fits (fits_blank.1 c : Fits x); cases h.symm.trans e]
    · rw [vecs_blank_none.2 h]; cases slice (blank x.length) <;> rfl

theorem match_blind {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x xs rnd, CkT E a b → bv rnd ∈ (specL E β L Good).seed.support →
    Gives (fun u v => u.1 = v.1 ∧ StT E u.2 (v.2, x.length, (bvs xs).map List.length, false))
      ((apiCalls E.cx.s.id twice).blind a x xs rnd) (bodyL E β L b (bv x) (bvs xs) (bv rnd)).2 ∧
    ∃ f, (f = true ↔ ∃ e, (apiCalls E.cx.s.id twice).blind a x xs rnd = .ok (.Err e) ∧ (apiCalls E.cx.s.id twice).invalid e) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.blind x.length ((bvs xs).map List.length))
        (bodyL E β L b (bv x) (bvs xs) (bv rnd)).1 f ((apiTraces O E.cx.s.id twice).blind a x xs rnd) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b x xs rnd ⟨hk, sh⟩ hr
  obtain ⟨g, k⟩ := (api_meets (Good := Good) K.facts twice).blind a b x xs rnd hk hr
  obtain ⟨d, hd⟩ := mem_uniformDigest.1 hr
  obtain ⟨o, eo⟩ := val_blindL (β := β) K.ok dp b (bv x) (bvs xs) d
  have ec := blind_count K.ok eo
  have l : rnd.val.length = num(digestBytes) := by simpa [bv, bytesV] using (congrArg List.length hd).symm
  rw [← hd, body_eq ec] at g k
  rw [← hd, bodyL_eq eo]
  obtain ⟨cx, key⟩ := a
  obtain ⟨rfl, hk⟩ := hk
  have same : Api.Same (.make _ rnd.val l) (toWords d) := by
    rw [Api.Same, Api.digestBytes, digestV_toWords]
    exact (congrArg bytesV (Array.make_val ..)).trans hd.symm
  have call : (apiCalls E.cx.s.id twice).blind ⟨E.cx, key⟩ x xs rnd = mapOk (fun o => (bytesV o.1.val, (⟨E.cx, key⟩ : api.PublicKey), o.2))
      (api.PublicKey.blind ⟨E.cx, key⟩ xs x (.make _ rnd.val l)) := dif_pos l
  obtain ⟨r, er⟩ : ∃ r, api.PublicKey.blind ⟨E.cx, key⟩ xs x (.make _ rnd.val l) = .ok r := by
    have : ∃ r, (apiCalls E.cx.s.id twice).blind ⟨E.cx, key⟩ x xs rnd = .ok r := by
      rcases g with ⟨_, e, -⟩ | ⟨_, _, e, -⟩ <;> exact ⟨_, e⟩
    obtain ⟨_, e⟩ := this
    obtain ⟨r, e, -⟩ := bind_eq_ok (call.symm.trans e)
    exact ⟨r, e⟩
  refine ⟨?_, o.1.1 == 0, beq_iff_eq.trans k, _, rfl, ?_⟩
  · rcases g with ⟨e, h1, h2⟩ | ⟨u, v, h1, h2, h3, h4⟩
    · exact .inl ⟨e, h1, h2⟩
    refine .inr ⟨u, v, h1, h2, h3, h4, ?_⟩
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨k1, k2⟩ := wBlind_keeps (ec.trans (congrArg (fun y => some (o.1.1, y)) ez))
    rw [call, er] at h1
    rcases r with r | r
    swap; · rw [mapOk, andThen_err] at h1; cases Result.ok_injective h1
    rw [mapOk, andThen_ok] at h1
    cases Result.ok_injective h1
    obtain ⟨-, i1, i2, st⟩ := h4
    refine ⟨sh, ?_⟩
    have := session_shape st
    rw [k1, k2, len_bv] at this
    refine Eq.trans ?_ this
    simp only [shapeSession, show r.2.id = _ from i1, show r.2.used = _ from i2]
  · obtain ⟨t', et, ht⟩ := slice_blank x
    obtain ⟨w, ew, hw⟩ := vecs_blank xs
    simp only [et, ew]
    have pb := (Leak.Of.sylvanite_core.api.PublicKey.blind.dec.sound_8 δ.d ⟨E.cx, key⟩ xs x _ δ.quiet).pubs_eq
      er (l := o.1.2) (by
        rw [K.api.blind _ _ _ _ _ same]
        refine WP.spec_mono (K.core.blind key b x xs (toWords d) hk) ?_
        rintro _ ⟨o', e, rfl⟩
        rw [digestV_toWords, K.facts.hash] at e
        cases eo.symm.trans e; rfl)
    have := AnyHash.blind (δ.pair O fun _ => 0) (⟨E.cx, key⟩, xs, x, .make _ rnd.val l)
      (⟨E.cx, key₀ E.cx E.P⟩, w, t', .repeat _ 0#u8) r (by simp only [sh, hw, ht]) er
    refine congrArg (fun z => some (_, z)) (Eq.trans ?_ (dif_pos l).symm)
    rw [← pb]; exact out_eq this

theorem match_finalize {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b r, StT E a b → ∃ l o x a' b', Val O ((specL E β L Good).finalize b.1 (bv r)) ((l, o), b') ∧
      (apiCalls E.cx.s.id twice).finalize a r = .ok (x, a') ∧ Gives Eq (.ok x) o ∧ StT E a' (b', b.2.1, b.2.2.1, true) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.finalize b.2 (bv r)) l true ((apiTraces O E.cx.s.id twice).finalize a r) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a ⟨b, m⟩ r ⟨hs, sh, ss⟩
  obtain ⟨o, x, a', v, ex, g, hs'⟩ := (api_meets (Good := Good) K.facts twice).finalize a b r hs
  obtain ⟨y, ey, e2⟩ := bind_eq_ok (show Std.bind _ _ = _ from ex)
  have ea : a' = (a.1, Api.erased a.2) := by
    rw [← K.facts.common.spends _ _ _ _ ey]; exact (Prod.mk.inj (Result.ok_injective e2)).2.symm
  have st : StT E a' (none, m.1, m.2.1, true) := by
    refine ⟨hs', ?_⟩; subst ea
    exact ⟨sh, shape_used ss (shape_erased _)⟩
  have D := Leak.Of.sylvanite_core.api.PublicKey.finalize.dec.sound_8 δ.d a.1 a.2 r δ.quiet
  have ends : ∀ l : Leak.Shown, pubs ((apiTraces O E.cx.s.id twice).finalize a r) = l.2 →
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.finalize m (bv r)) l true ((apiTraces O E.cx.s.id twice).finalize a r) := fun l e => by
    refine ⟨_, rfl, ?_⟩
    have := AnyHash.finalize (δ.pair O fun _ => 0) (a.1, a.2, r)
      (⟨E.cx, key₀ E.cx E.P⟩, session₀ E.cx E.P m, r) y (by simp only [sh, ss]) ey
    simp only [slice_bv, Option.elim_some, ← e]
    exact congrArg (fun z => some (true, z)) (out_eq this)
  have cx : a.1 = ⟨E.cx, a.1.key⟩ := by rw [← show a.1.cx = E.cx from congrArg Prod.fst sh]
  cases b with
  | none =>
    obtain rfl : o = none := congrArg (·.1.2) (pure_inj (v.symm.trans (spec_spent _)))
    refine ⟨(0, []), none, x, a', none, val_lower rfl, ex, g, st, ends _ (D.pubs_eq ey ?_)⟩
    rw [cx, K.api.finalize, if_pos (.inl hs)]; simp
  | some b =>
    obtain ⟨-, i1, i2, hb⟩ := hs
    obtain ⟨d, ed, u, eu, rfl⟩ := WP.spec_imp_exists (K.core.finalize a.2.st b r hb)
    rw [K.facts.hash] at eu
    obtain rfl : o = u.map fun y => List.ofFn fun i => encD (y i) := 
      congrArg (·.1.2) (pure_inj (v.symm.trans (spec_finalize eu)))
    refine ⟨(0, _), _, x, a', none, val_lower (val_up eu _ _), ex, g, st, ends _ (D.pubs_eq ey ?_)⟩
    rw [cx, K.api.finalize, if_neg (by simp [i1, i2]), ed]; simp

theorem match_longFinal {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b r, StT E a b → ¬ Fits r → ∃ l b', Val O ((specL E β L Good).finalize b.1 r) ((l, none), b') ∧
      StT E ((apiCalls E.cx.s.id twice).spend a) (b', b.2.1, b.2.2.1, true) ∧ Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.finalize b.2 r) l true [] := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a ⟨b, m⟩ r ⟨hs, sh, ss⟩ h
  have st : StT E ((apiCalls E.cx.s.id twice).spend a) (none, m.1, m.2.1, true) := ⟨rfl, sh, shape_used ss rfl⟩
  have ends : ∀ l, Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.finalize m r) l true [] := fun l =>
    ⟨_, rfl, by rw [show slice r = none from dif_neg h]; rfl⟩
  cases b with
  | none => exact ⟨_, none, val_lower rfl, st, ends _⟩
  | some b =>
    exact ⟨_, none, val_lower (val_up (a := none) (by rw [wFinalize, not_range (short_codec E).resp h]; rfl) _ _),
      st, ends _⟩

theorem match_seed {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ s ∈ (specL E β L Good).seed.support, Fits s := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv s h
  obtain ⟨d, rfl⟩ := mem_uniformDigest.1 h; exact fits_of_le (by simp)

theorem match_derive {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ m ∈ (specL E β L Good).master.support, ∀ l, ∃ s ∈ (specL E β L Good).seed.support,
      Val O (((apiCalls E.cx.s.id twice).scheme (specL E β L Good)).derive m l) s ∧ Val O ((specL E β L Good).derive m l) s := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv
  exact (api_refines (Good := Good) K.facts dp dv twice).derive

theorem match_names {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b, SkT E a b → (apiCalls E.cx.s.id twice).secret a = (specL E β L Good).secret b.1 ∧ (apiCalls E.cx.s.id twice).ref a = (specL E β L Good).ref b.1 := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b h
  exact (api_meets (Good := Good) K.facts twice).names a b.1 h.1

theorem match_cref {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b, CkT E a b → (apiCalls E.cx.s.id twice).cref a = (specL E β L Good).cref b := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b h
  exact (api_meets (Good := Good) K.facts twice).cref a b h.1

theorem match_shorten {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ pk r a, (apiCalls E.cx.s.id twice).validate pk r = .ok (.Ok a) →
      ∃ o, Val O ((specL E β L Good).shorten (bv pk)) o ∧ Gives Eq ((apiCalls E.cx.s.id twice).shorten pk) o := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv
  exact (api_meets (Good := Good) K.facts twice).shorten

end Sylvanite.Impl.Code
