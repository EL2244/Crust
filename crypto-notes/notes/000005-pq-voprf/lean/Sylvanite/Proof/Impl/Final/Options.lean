import Sylvanite.Proof.Impl.Final.Api
import Sylvanite.Spec.Code.Final.ApiWith
import Sylvanite.Proof.Defs.Lemmas.Eqns.Impl.Final.ApiWith
/-! The API computes the calls of `scheme` under every option, with the stated kinds of error. -/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Code
open Final Bridge Hash Seeding Api error

section
omit [Hashing 𝒪]
variable {α β : Type}

theorem bind_inv' {x : Result α} {f : α → Result β} {y} (h : Std.bind x f = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  obtain ⟨a, rfl⟩ : ∃ a, x = .ok a := by
    revert h
    refine x.cases (motive := fun x => Std.bind x f = .ok y → ∃ a, x = .ok a) ?_ ?_ ?_ <;> simp
  exact ⟨a, rfl, (bind_ok' a f).symm.trans h⟩

theorem kinds_ok {p} {r : core.result.Result α ApiError} (k : ∀ e, r = .Err e → p e) :
    kinds p (.ok r) = .ok r := by
  rw [kinds, bind_ok']
  cases r with
  | Ok => rfl
  | Err e => exact if_pos (k e rfl)

theorem kinds_inv {p} {x : Out α} {y} (h : kinds p x = .ok y) : x = .ok y := by
  obtain ⟨_ | _, rfl, c⟩ := bind_inv' h
  · exact c
  · dsimp only at c; split_ifs at c
    · exact c
    · simp at c

theorem kinds_good {p} {a : α} : kinds p (.ok (.Ok a)) = .ok (.Ok a) := bind_ok' ..

theorem Gives.kinds_eq {rel : α → β → Prop} {x : Out α} {o p} (h : Gives rel x o)
    (k : ∀ e, x = .ok (.Err e) → p e) : kinds p x = x := by
  rcases h with ⟨e, rfl, -⟩ | ⟨a, b, rfl, -⟩
  · exact kinds_ok fun _ c => k _ (c ▸ rfl)
  · exact kinds_good

theorem via_inv {x : Core α} {f : α → Api.Out β} {y} (h : via x f = .ok y) :
    (∃ e, x = .ok (.Err e) ∧ y = .Err (err e)) ∨ ∃ a, x = .ok (.Ok a) ∧ f a = .ok y := by
  obtain ⟨_ | _, rfl, c⟩ := bind_inv' h
  · exact .inr ⟨_, rfl, c⟩
  · exact .inl ⟨_, rfl, (Result.ok_injective c).symm⟩

theorem mapOk_err {f : α → β} {x : Out α} {e} (h : mapOk f x = .ok (.Err e)) : x = .ok (.Err e) := by
  obtain ⟨_ | _, rfl, c⟩ := bind_inv' h <;> cases Result.ok_injective c
  rfl

theorem longest_lt (xs : Strs) : (longest xs).val < 65535 ↔ ∀ x ∈ xs.val, x.length < 65535 := by
  unfold longest
  induction xs.val with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons, List.forall_mem_cons, ← ih]
    split_ifs with c
    · simp at c ⊢; omega
    · simp at c ⊢; omega
end

variable {E : Env} {β : Bridge Bytes Block E.Z.Q E.Z.R} {n : Sizes} (F : Facts E β n)
  {Good : E.P.PkWit → Prop}

theorem named_inv {cx r key y} (h : named cx r key = .ok y) : y = .Err .InvalidKey ∨ y = .Ok ⟨cx, key⟩ := by
  unfold named at h
  split_ifs at h <;> cases Result.ok_injective h <;> simp

theorem server_of {a : api.Server} {b} (h : SkRel E { a with check := true } b) : IsServer E.cx a := by
  obtain ⟨-, -, -, -, e, e', -⟩ := h
  refine ⟨_, _, a.check, e, ?_⟩
  rw [← e']

include F

theorem made_eq {s d} (hs : Same s d) (m) : made E.cx.s.id s m = api.Server.generate E.cx.s.id s ∨
    ∀ y, api.Server.generate E.cx.s.id s ≠ .ok y := by
  by_cases c : ∃ y, api.Server.generate E.cx.s.id s = .ok y
  swap; · exact .inr fun y h => c ⟨y, h⟩
  obtain ⟨y, c⟩ := c
  left
  cases m with
  | generate => rfl
  | fromSeed => exact F.server.fromSeed s
  | expecting =>
    rw [made, c]
    cases y with
    | Err e => exact andThen_err ..
    | Ok k =>
      have sv : IsServer E.cx k.1 := by
        rcases via_inv ((F.server.generate s d hs).symm.trans c) with ⟨_, -, h⟩ | ⟨a, -, h⟩
        · cases h
        rcases via_inv h with ⟨_, -, h⟩ | ⟨key, e, h⟩
        · cases h
        cases Result.ok_injective h
        exact ⟨_, key, true, e, rfl⟩
      obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (F.server.keyRef _ sv)
      rw [andThen_ok, e, bind_ok', F.server.fromSeedExpecting, c, bind_ok']
      exact if_pos hr

/-- If a loader parses the reference and loads the key through `named`, and its key source fails only with InvalidKey
and loads only `Loaded` keys, then checking its errors to be Deserialize and InvalidKey keeps what it gives, and the key
it gives is `Loaded`. -/
theorem ref_kinds {x : Core keygen.Key} {f : Ref → Out api.PublicKey} (r : Str)
    (hf : ∀ q, f q = via x (named E.cx q)) (k : ∀ e, x = .ok (.Err e) → e = .InvalidKey)
    {o} (h : Gives (CkRel E) (andThen (api.parse_ref r) f) o) (l : ∀ key, x = .ok (.Ok key) → Loaded E.cx key) :
    Gives (fun a b => CkRel E a b ∧ Loaded E.cx a.key)
      (andThen (kinds (· matches .Deserialize) (api.parse_ref r)) fun q =>
        kinds (· matches .InvalidKey) (f q)) o := by
  obtain ⟨p, ep, hp⟩ := WP.spec_imp_exists (F.common.parseRef r)
  rw [ep] at h ⊢
  cases p with
  | Err e =>
    rw [kinds_ok (by rintro _ ⟨⟩; rw [hp.2])]
    rw [andThen_err] at h ⊢
    rcases h with h | ⟨_, _, c, -⟩
    · exact .inl h
    · cases Result.ok_injective c
  | Ok q =>
    rw [kinds_good]
    rw [andThen_ok] at h ⊢
    rw [h.kinds_eq fun e c => ?_]
    · rcases h with h | ⟨a, b, c, e, r⟩
      · exact .inl h
      refine .inr ⟨a, b, c, e, r, ?_⟩
      rcases via_inv ((hf q).symm.trans c) with ⟨_, -, h⟩ | ⟨key, e, h⟩
      · cases h
      · rcases named_inv h with h | h <;> cases h
        exact l _ e
    · rcases via_inv ((hf q).symm.trans c) with ⟨e', x, h⟩ | ⟨key, -, h⟩
      · cases h; rw [k _ x]; rfl
      · rcases named_inv h with h | h <;> cases h
        rfl

theorem with_blind (o : Options) (tw : Bool) {a b} (t xs) {rnd} (h : CkRel E a b ∧ Loaded E.cx a.key)
    (hr : bv rnd ∈ uniformDigest.support) {γ rel y} (g : Gives (β := γ) rel ((apiCalls E.cx.s.id tw).blind a t xs rnd) y) :
    (apiWith E.cx.s.id o).blind a t xs rnd = (apiCalls E.cx.s.id tw).blind a t xs rnd := by
  obtain ⟨cx, key⟩ := a
  obtain ⟨⟨rfl, -⟩, hl⟩ := h
  obtain ⟨d, hd⟩ := mem_uniformDigest.1 hr
  obtain ⟨w, ew, hw⟩ := withDigest_eq hd
  obtain ⟨ok, eo, ho⟩ := WP.spec_imp_exists (F.client.inputsOk key xs.len (longest xs))
  show kinds _ _ = _
  rw [eo, bind_ok']
  have g1 := g
  dsimp only at g1 ⊢
  rw [ew, F.client.blind _ _ _ _ _ hw] at g1 ⊢
  cases ok with
  | true =>
    refine g1.kinds_eq fun e c => ?_
    rcases via_inv (mapOk_err c) with ⟨_, x, c⟩ | ⟨_, -, c⟩
    · cases c; rcases F.refines.errors.blind _ _ _ _ _ x with h | h <;> rw [h] <;> rfl
    · cases Result.ok_injective c
  | false =>
    rw [F.client.inputsRefused key xs t _ hl ?_, via_err, mapOk, andThen_err]
    · exact kinds_ok (by rintro _ ⟨⟩; rfl)
    · by_contra c
      push Not at c
      exact Bool.false_ne_true (ho.2 ⟨by scalar_tac, (longest_lt xs).2 c.2⟩)

theorem with_finalize (o : Options) (tw : Bool) {a b r x a'} (h : StRel E a b)
    (e : (apiCalls E.cx.s.id tw).finalize a r = .ok (x, a')) :
    (apiWith E.cx.s.id o).finalize a r = .ok (x, a') := by
  change (apiCalls E.cx.s.id false).finalize a r = _ at e
  obtain ⟨⟨r', s'⟩, er, c⟩ := bind_inv' e
  cases Result.ok_injective c
  have facts : (∀ e, r' = .Err e → e = .Verify) ∧
      ∀ bs, r' = .Ok bs → bs.val.length = a.1.cx.s.n_main.val := by
    obtain ⟨⟨cx, key⟩, id, used, st⟩ := a
    cases b with
    | none => cases Result.ok_injective ((F.common.spent _ _ _ (.inl h)).symm.trans er); simp
    | some b =>
      obtain ⟨rfl, rfl, rfl, hs⟩ := h
      rcases cases_of ((plays F).finalize st b r hs) with ⟨e, x, -⟩ | ⟨y, z, x, -, hy⟩ <;>
        obtain ⟨r'', er', hr⟩ := F.client.finalize key st r _ x <;>
        cases Result.ok_injective (er'.symm.trans er)
      · subst hr; rw [F.refines.errors.finalize _ _ _ x]; simp [err]
      · obtain ⟨bs, rfl, hb⟩ := hr
        refine ⟨nofun, ?_⟩
        rintro _ ⟨⟩
        have := congrArg List.length hy
        exact hb.length_eq.trans (((List.length_map ..).symm.trans (this.trans (List.length_ofFn ..))).trans
          E.wf.num.nMain.symm)
  show Std.bind _ _ = _
  have e1 : (if o.one ∧ a.1.cx.s.n_main.val = 1 then finalizeOne a r
      else (apiCalls E.cx.s.id false).finalize a r) = (apiCalls E.cx.s.id false).finalize a r := by
    split_ifs with c₁
    swap; · rfl
    rw [e, finalizeOne, F.common.finalizeOne _ _ _ _ _ er, bind_ok']
    cases r' with
    | Err => rfl
    | Ok bs =>
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 ((facts.2 bs rfl).trans c₁.2)
      simp [hw]
  rw [e1, e, bind_ok', kinds_ok, bind_ok']
  cases r' with
  | Ok => nofun
  | Err e' => rintro _ ⟨⟩; rw [facts.1 _ rfl]

noncomputable def with_meets (o : Options) : (apiWith E.cx.s.id o).Meets
    (spec E.codec Good β) hashFn (body E.codec β hashFn) none :=
  let m := api_meets (Good := Good) F false
  { sk := fun a b => SkRel E { a with check := true } b
    ck := fun a b => CkRel E a b ∧ Loaded E.cx a.key
    st := StRel E
    derive := fun a l h => by
      obtain ⟨s, hs, e, v⟩ := m.derive a l h
      exact ⟨s, hs, by show kinds _ _ = _; rw [e, kinds_good], v⟩
    generate := fun s hs => by
      obtain ⟨r, v, g⟩ := m.generate s hs
      refine ⟨r, v, ?_⟩
      obtain ⟨d, hd⟩ := mem_uniformDigest.1 hs
      obtain ⟨b, eb, hb⟩ := withDigest_eq hd
      dsimp only at g ⊢
      rw [eb] at g ⊢
      simp only [Bool.false_eq_true, if_false] at g
      obtain ⟨y, ey⟩ : ∃ y, api.Server.generate E.cx.s.id b = .ok y := by
        rcases g with ⟨_, c, -⟩ | ⟨_, _, c, -⟩ <;> exact (bind_inv' c).imp fun _ h => h.1
      rw [(made_eq F hb _).resolve_right fun c => c y ey]
      rw [ey] at g ⊢
      rcases via_inv ((F.server.generate b _ hb).symm.trans ey) with ⟨e, x, rfl⟩ | ⟨a, x, h⟩
      · rw [andThen_err] at g ⊢
        rw [F.refines.errors.generate _ _ x, kinds_ok (by rintro _ ⟨⟩; rfl)]
        rcases g with ⟨_, -, c⟩ | ⟨_, _, c, -⟩
        · exact .inl ⟨_, rfl, c⟩
        · cases Result.ok_injective c
      · obtain ⟨key, es⟩ : ∃ key, server.load_sk E.cx a.2.deref = .ok (.Ok key) := by
          have R := F.refines.generate (toWords d)
          rw [digestV_toWords] at R
          rcases cases_of R with ⟨e, c, -⟩ | ⟨k, ⟨a', sk⟩, c, v', -, -, hsk⟩ <;>
            cases Result.ok_injective (x.symm.trans c)
          obtain ⟨rs, es, -, hl, -⟩ := WP.spec_imp_exists (F.refines.loadSk a.2.deref)
          obtain ⟨srv, rfl, -⟩ := hl _ a' sk v' (by rw [deref_val]; exact hsk)
          exact ⟨_, es⟩
        rw [es, via_ok] at h
        cases Result.ok_injective h
        have dd : (⟨a.2.deref⟩ : alloc.vec.Vec U8).deref = a.2.deref :=
          (Slice.eq_iff _ _).2 (deref_val _)
        rw [andThen_ok, F.server.toBytes, bind_ok', F.server.load] at g ⊢
        simp only [serverOf, dd, es, via_ok, mapOk, good, andThen_ok] at g ⊢
        rcases g with ⟨_, c, -⟩ | ⟨_, z, c, e, r⟩ <;> cases Result.ok_injective c
        refine .inr ⟨(⟨E.cx, key, key.st, ⟨a.2.deref⟩, o.check⟩, bytesV a.1.val), z, ?_, e, r⟩
        cases o.check <;> simp only [F.server.skip, bind_ok', Bool.false_eq_true, if_false, if_true] <;>
          exact kinds_good
    names := fun a b h => m.names { a with check := true } b h
    blindEval := fun a b t r h => by
      obtain ⟨x, v, g⟩ := m.blindEval _ b t r h
      refine ⟨x, v, ?_⟩
      change Gives _ (mapOk _ _) _ at g
      show Gives _ (kinds _ (mapOk _ _)) _
      rw [F.server.blindEvaluate _ _ _ (SkRel.server h)] at g
      rw [F.server.blindEvaluate _ _ _ (server_of h), g.kinds_eq fun e c => ?_]
      · exact g
      rcases via_inv (mapOk_err c) with ⟨_, x, c⟩ | ⟨_, -, c⟩
      · cases c; rw [F.refines.errors.blindEvaluate _ _ _ _ x]; rfl
      · cases Result.ok_injective c
    evaluate := fun a b t x h => by
      obtain ⟨ek, e, hek, -⟩ := evaluator_eq F h
      have cx : a.cx = E.cx := (SkRel.cx h :)
      obtain ⟨-, -, -, -, -, -, hs, -⟩ := h
      show ∃ r, _ ∧ Gives _ (kinds _ (if o.exported then andThen _ _ else mapOk _ _)) r
      rw [show evaluator E.cx.s.id a = _ from e, good, andThen_ok]
      split_ifs
      · rcases cases_of ((plays F).evaluate _ _ _ t x hek) with ⟨e, c, v⟩ | ⟨y, z, c, v, rfl⟩ <;>
          obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (F.evaluator.evaluate ek x t _ c) <;> rw [er]
        · subst hr
          rw [F.refines.errors.evaluate _ _ _ _ c, mapOk, andThen_err, kinds_ok (by rintro _ ⟨⟩; rfl)]
          exact ⟨_, spec_evaluate v, .inl ⟨_, rfl, rfl⟩⟩
        · obtain ⟨w, rfl, hw⟩ := hr
          rw [mapOk, andThen_ok, kinds_good]
          exact ⟨_, spec_evaluate v, .inr ⟨_, _, rfl, rfl, hw⟩⟩
      · rcases cases_of ((plays F).evaluate _ _ _ t x hs.ek) with ⟨e, c, v⟩ | ⟨y, z, c, v, rfl⟩ <;>
          obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (F.server.evaluate a x t _ cx c) <;> rw [er]
        · subst hr
          rw [F.refines.errors.evaluate _ _ _ _ c, mapOk, andThen_err, kinds_ok (by rintro _ ⟨⟩; rfl)]
          exact ⟨_, spec_evaluate v, .inl ⟨_, rfl, rfl⟩⟩
        · obtain ⟨w, rfl, hw⟩ := hr
          rw [mapOk, andThen_ok, kinds_good]
          exact ⟨_, spec_evaluate v, .inr ⟨_, _, rfl, rfl, hw⟩⟩
    verify := fun a b t x y h => m.verify { a with check := true } b t x y h
    upkeep := fun a b h => by
      obtain ⟨ek, e, -⟩ := evaluator_eq F h
      have sv := SkRel.server h
      have sa := server_of h
      obtain ⟨seed, pk, g, hpk, el, es, -⟩ := h
      have again := F.server.publicKeyAgain _ _ _ g
      have valid := spec_of_ok (F.server.publicKeyValid _ sv) again pk rfl
      rw [F.server.checkPublicKey _ _ sv] at valid
      refine ⟨_, spec_upkeep _, ?_⟩
      show Std.bind _ _ = _
      rw [F.server.toBytes, bind_ok', F.server.load, show server.load_sk E.cx a.sk.deref = _ from el,
        via_ok, good, andThen_ok, show serverOf E.cx a.sk.deref a.key = _ from es.symm, e, good,
        andThen_ok, again, good, andThen_ok, F.server.checkPublicKey _ _ sa]
      erw [valid]
      rw [mapOk, good, andThen_ok, hpk]
    validate := fun pk r => by
      obtain ⟨x, v, g⟩ := m.validate pk r
      refine ⟨x, v, ?_⟩
      cases r with
      | some r =>
        exact ref_kinds F r (F.client.validate pk) (F.refines.errors.validate pk) g fun _ e => .inl ⟨_, e⟩
      | none =>
        change Gives _ (api.PublicKey.validate_any ..) _ at g
        show Gives _ (kinds _ (api.PublicKey.validate_any ..)) _
        rw [g.kinds_eq fun e c => ?_]
        · rcases g with g | ⟨a, b, c, e, r⟩
          · exact .inl g
          refine .inr ⟨a, b, c, e, r, ?_⟩
          rcases via_inv ((F.client.validateAny pk).symm.trans c) with ⟨_, -, h⟩ | ⟨key, e, h⟩
          · cases h
          · cases Result.ok_injective h; exact .inl ⟨_, e⟩
        · rcases via_inv ((F.client.validateAny pk).symm.trans c) with ⟨_, x, h⟩ | ⟨key, -, h⟩
          · cases h; rw [F.refines.errors.validate _ _ x]; rfl
          · cases Result.ok_injective h
    shorten := fun pk r a h => by
      obtain ⟨x, -, g⟩ := m.validate pk none
      rcases g with ⟨e, c, -⟩ | ⟨a', -, c, -⟩
      swap; · exact m.shorten pk none a' c
      exfalso
      rcases via_inv ((F.client.validateAny pk).symm.trans c) with ⟨e', x, -⟩ | ⟨_, -, h⟩
      swap; · cases Result.ok_injective h
      have k := F.refines.errors.validate _ _ x
      subst k
      cases r with
      | none => simp [apiWith, F.client.validateAny, x, kinds, err] at h
      | some r =>
        obtain ⟨p, ep, hp⟩ := WP.spec_imp_exists (F.common.parseRef r)
        cases p with
        | Ok => simp [apiWith, ep, F.client.validate, x, kinds, err] at h
        | Err => simp [apiWith, ep, kinds, hp.2] at h
    stored := fun sh r => by
      obtain ⟨x, v, g⟩ := m.stored sh r
      exact ⟨x, v, ref_kinds F r (F.client.fromShort sh) (F.refines.errors.loadShort sh) g
        fun _ e => .inr ⟨_, e⟩⟩
    cref := fun a b h => m.cref a b h.1
    blind := fun a b t xs rnd h hr => by
      have g := m.blind a b t xs rnd h.1 hr
      rw [with_blind F o false t xs h hr g.1]; exact g
    finalize := fun a b r h => by
      obtain ⟨y, x, a', v, e, g, s⟩ := m.finalize a b r h
      exact ⟨y, x, a', v, with_finalize F o false h e, g, s⟩
    spend := m.spend }

noncomputable def with_refines (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det)
    (dv : ∀ st A π, (E.N.pk.verify st A π).Det) (o : Options) :
    ((apiWith E.cx.s.id o).scheme (spec E.codec Good β)).Refines
      ((spec E.codec Good β).mapLeak noAttempt) hashFn :=
  (with_meets F o).refines (refuses (short_codec E) (fun _ _ _ _ _ _ => det_isSome (dp ..) _)
    (validate_isSome dv))

end Sylvanite.Impl.Code
