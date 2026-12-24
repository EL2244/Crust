import Sylvanite.Spec.Code.Final.ApiCalls
import Sylvanite.Proof.Impl.Final.SpecVals
import Sylvanite.Proof.Impl.Final.BlindKind
import Sylvanite.Spec.Code.ApiDefs
import Sylvanite.Proof.Impl.ProtoWire
import Sylvanite.Proof.Impl.ProtoKeys2
import Sylvanite.Proof.Impl.Shake
/-! The API computes the calls of `scheme`. -/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Code
open Final Bridge Hash Seeding Api

theorem bind_ok' {α β : Type} (a : α) (f : α → Result β) : Std.bind (.ok a) f = f a := bind_tc_ok a f
@[simp] theorem andThen_ok {α β : Type} (a : α) (f : α → Out β) : andThen (.ok (.Ok a)) f = f a :=
  bind_ok' ..
@[simp] theorem andThen_err {α β : Type} (e) (f : α → Out β) :
    andThen (.ok (.Err e)) f = .ok (.Err e) := bind_ok' ..
@[simp] theorem via_ok {α β : Type} (a : α) (f : α → Api.Out β) : via (.ok (.Ok a)) f = f a :=
  bind_ok' ..
@[simp] theorem via_err {α β : Type} (e) (f : α → Api.Out β) :
    via (.ok (.Err e)) f = .ok (.Err (err e)) := bind_ok' ..

/-- A core call that computes `c`: its result and the value of `c`. -/
theorem cases_of {Q : Type} {R : Q → Type} {α β : Type} {H : ∀ q, R q} {c : Comp Q R (Option β)}
    {rel : α → β → Prop} {x} (h : x ⦃ r => Computes H c rel r ⦄) :
    (∃ e, x = .ok (.Err e) ∧ c.val H = some none) ∨
      ∃ a b, x = .ok (.Ok a) ∧ c.val H = some (some b) ∧ rel a b := by
  obtain ⟨r, rfl, o, h1, h2⟩ := WP.spec_imp_exists h
  rcases r with a | e <;> rcases o with _ | b
  · exact h2.elim
  · exact .inr ⟨a, b, rfl, h1, h2⟩
  · exact .inl ⟨e, rfl, h1⟩
  · exact h2.elim

/-- A digest as `digestWords` machine words. -/
def toWords (d : Digest) : Words := .make _ (List.ofFn fun i => ⟨d i⟩)

theorem digestV_toWords (d : Digest) : digestV (toWords d) = d := by
  funext i
  have e : (toWords d).val = List.ofFn fun i => (⟨d i⟩ : U64) := Array.make_val ..
  rw [digestV, e, getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

theorem withDigest_eq {s : Str} {d} (h : encD d = bv s) :
    ∃ b, (∀ {α} (f : _ → Out α), withDigest s f = f b) ∧ Same b (toWords d) := by
  have l : s.val.length = num(digestBytes) := by simpa [bv, bytesV] using (congrArg List.length h).symm
  refine ⟨_, fun _ => dif_pos l, ?_⟩
  rw [Same, digestBytes, digestV_toWords]
  exact (congrArg bytesV (Array.make_val ..)).trans h.symm

/-- `derive_seed` hashes the string of SPEC 9.1. -/
def Derives : Prop := ∀ id master label, api.derive_seed id master label ⦃ r => match r with
  | .Ok seed => bytesV seed.val = encD (digest (hashFn
      ("Sylvanite-v1-DeriveKey".toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0, id.bv] ++
        Hash.bytes [BitVec.ofNat 64 master.length] ++ bytesV master.val ++ bytesV label.val)))
  | .Err _ => master.length < num(digestBytes) ⦄

/-- Everything that is known of the code and the suite. -/
structure Facts (E : Env) (β : Bridge Bytes Block E.Z.Q E.Z.R) (n : Sizes) : Prop where
  hash : E.H = β.typedFn hashFn
  refines : E.Refines
  wc : ∀ π, E.nz.wfCl π
  wk : ∀ π, E.nz.wfPk π
  lengths : Lengths E.cx n
  client : Client E.cx n
  server : Server E.cx
  evaluator : Evaluator E.cx
  common : Common
  derive : Derives
  maxPk : n.maxPk < 2 ^ 20
  maxReq : n.maxReq < 2 ^ 20

variable {E : Env} {β : Bridge Bytes Block E.Z.Q E.Z.R} {n : Sizes} (F : Facts E β n)
  {Good : E.P.PkWit → Prop}

theorem short_codec (E : Env) : Short E.codec where
  tag a := a.1.2.trans (by norm_num)
  input a := a.2.trans (by norm_num)
  resp a := by
    have := E.wf.num.small
    show (_ ++ _ : Bytes).length < _
    rw [List.length_append, Params.length_encFs]
    have e : ((a.hc.map fun d => encD d).getD []).length ≤ num(digestBytes) := by
      cases a.hc
      · exact Nat.zero_le _
      · exact (length_encD _).le
    erw [show E.S.P.nMain = E.P.nMain from rfl]; omega
  short pk d := by
    have := bodyLen_le E.wf
    simp [Consts.encPk, Consts.header, length_bodyWords]; omega
  pk a := by simp [Env.codec, Consts.codec, Consts.encPk, Consts.header]
  req a e := by
    have h := congrArg List.length e
    replace h : 8 * E.P.ctWords = 0 :=
      (Params.Ct.length_enc a.ct).symm.trans (Nat.eq_zero_of_add_eq_zero_right
        (List.length_append.symm.trans h))
    simp only [Params.ctWords, packedWords] at h
    obtain ⟨a1, -, a3, -⟩ := E.wf.num.pos
    have := E.wf.num.comp.1
    have : 0 < E.P.G * (E.P.n * E.P.N) * E.P.du := by have := NeZero.pos E.P.N; positivity
    omega
  main := by have := E.wf.num.small; omega

theorem id_bv (E : Env) : E.cx.s.id.bv = BitVec.ofNat 8 E.C.id := by
  rw [← E.wf.num.id]; exact ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm

theorem isRef_iff {r : Ref} {kid} : IsRef r E.cx.s.id kid ↔ bytesV r.val = kref E.C (digestV kid) := by
  rw [IsRef, id_bv]; rfl

def SkRel (E : Env) (a : api.Server) (b : E.S.ServerKey × Bytes) : Prop :=
  ∃ seed pk, api.Server.generate E.cx.s.id seed = good (a, pk) ∧
    bytesV pk.val = E.codec.pk (b.1.pk, b.1.π) ∧
    server.load_sk E.cx a.sk.deref = .ok (.Ok a.key) ∧ a = serverOf E.cx a.sk.deref a.key ∧
    E.ServerRep a.key b.1 ∧ bytesV a.sk.val = b.2

def CkRel (E : Env) (a : api.PublicKey) (b : E.S.ClientKey) : Prop := a.cx = E.cx ∧ E.KeyRep a.key b

def StRel (E : Env) (a : api.PublicKey × api.Session) : Option E.S.ClientState → Prop
  | none => a.2.used = true
  | some b => a.1.cx = E.cx ∧ a.2.id = E.cx.s.id ∧ a.2.used = false ∧ E.StateRep a.2.st b

theorem SkRel.server {a b} (h : SkRel E a b) : IsServer E.cx a := by
  obtain ⟨-, -, -, -, e, e', -⟩ := h
  exact ⟨_, _, true, e, e'⟩

theorem SkRel.cx {a b} (h : SkRel E a b) : a.cx = E.cx := by
  obtain ⟨-, -, -, -, -, e', -⟩ := h; rw [e']; rfl

include F

theorem plays : E.Plays (β.typedFn hashFn) fun c => c := F.hash ▸ F.refines.plays F.wc F.wk

theorem core_validate (pk : Str) :
    (∃ e, keygen.validate E.cx pk = .ok (.Err e) ∧
      (E.Z.wValidate E.codec (cut (bv pk))).val (β.typedFn hashFn) = some none) ∨
    ∃ a b, keygen.validate E.cx pk = .ok (.Ok a) ∧
      (E.Z.wValidate E.codec (cut (bv pk))).val (β.typedFn hashFn) = some (some b) ∧
      E.KeyRep a b := by
  by_cases c : (bv pk).length < 2 ^ 20
  · rw [cut, if_pos c]; exact cases_of ((plays F).validate pk)
  · rw [cut, if_neg c, wValidate_nil (short_codec E)]
    rcases cases_of ((plays F).validate pk) with ⟨e, h, -⟩ | ⟨a, -, h, -⟩
    · exact .inl ⟨e, h, rfl⟩
    · have := (F.lengths.validate pk a h).2; have := F.maxPk
      simp [bv, bytesV] at c; simp at *; omega

theorem core_load (sh : Str) :
    (∃ e, keygen.load_short E.cx sh = .ok (.Err e) ∧
      (loadShort E.C E.N (bv sh)).val (β.typedFn hashFn) = some none) ∨
    ∃ a b, keygen.load_short E.cx sh = .ok (.Ok a) ∧
      (loadShort E.C E.N (bv sh)).val (β.typedFn hashFn) = some (some b) ∧ E.KeyRep a b := by
  obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (F.refines.loadShort sh)
  rw [← F.hash]
  have inj : Injective fun k : PubKey E.C.hashes × Digest => E.C.encPk k.1 (List.ofFn k.2) :=
    fun a b h => Prod.ext (encPk_inj h).1 (List.ofFn_injective (encPk_inj h).2)
  unfold loadShort
  cases r with
  | Ok key =>
    obtain ⟨pk, d, A, hb, hA, hk⟩ := h1 key rfl
    refine .inr ⟨key, _, e, ?_, hk⟩
    rw [show bv sh = _ from hb]
    erw [partialInv_left inj (pk, d)]
    simp only [val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some]
    erw [show E.C.toA (induced E.H (.inl (.expA pk.seed))) = some A from hA]
    simp only [kidFrom, Comp.val_bind, val_extra, Option.bind_some]
    erw [E.eqs.kid0, E.eqs.kid1]; rfl
  | Err er =>
    refine .inl ⟨er, e, ?_⟩
    split
    · rfl
    rename_i pk d hp
    simp only [val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some]
    split
    · rename_i A hA
      obtain ⟨_, c⟩ := h2 pk d (partialInv_some hp).symm (Option.isSome_iff_exists.2 ⟨A, hA⟩)
      cases c
    · rfl

theorem named_gives {x : Core keygen.Key} {o : Option E.S.ClientKey} (r : Str)
    {f : Ref → Out api.PublicKey} (hf : ∀ q, f q = via x (named E.cx q))
    (h : (∃ e, x = .ok (.Err e) ∧ o = none) ∨ ∃ a b, x = .ok (.Ok a) ∧ o = some b ∧ E.KeyRep a b) :
    Gives (CkRel E) (andThen (api.parse_ref r) f) (o.filter fun k => bv r = kref E.C k.kid) := by
  obtain ⟨p, ep, hp⟩ := WP.spec_imp_exists (F.common.parseRef r)
  rw [ep]
  cases p with
  | Err e =>
    refine .inl ⟨e, andThen_err .., filter_none fun k c => hp.1 ?_⟩
    have := congrArg List.length (of_decide_eq_true c)
    replace this := this.trans (congrArg (· + 1) (length_encD k.kid))
    simpa [bv, bytesV] using this
  | Ok q =>
    rw [andThen_ok, hf]
    rcases h with ⟨e, rfl, rfl⟩ | ⟨a, b, rfl, rfl, hk⟩
    · exact .inl ⟨_, via_err .., rfl⟩
    · rw [via_ok, named, isRef_iff, show q.val = r.val from hp, hk.kid]
      split_ifs with c
      · exact .inr ⟨_, b, rfl, by simp [bv, c], rfl, hk⟩
      · exact .inl ⟨_, rfl, by simp [bv, c]⟩

theorem evaluator_eq {a b} (h : SkRel E a b) : ∃ ek, evaluator E.cx.s.id a = good ⟨E.cx, ek⟩ ∧
    E.EkRep ek b.1.kid b.1.coins.k ∧ LoadedEk E.cx ek := by
  have cx := h.cx
  obtain ⟨-, -, -, -, -, -, hs, -⟩ := h
  obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (F.refines.putEk _ _ _ hs.ek)
  obtain ⟨r, er, -, hr⟩ := WP.spec_imp_exists (F.refines.loadEk v.deref)
  obtain ⟨ek, rfl, hek⟩ := hr _ _ (by rw [deref_val]; exact hv)
  exact ⟨ek, by rw [evaluator, F.server.evaluationKey _ cx, ev, bind_ok', F.evaluator.load, er, via_ok],
    hek, .inl ⟨_, er⟩⟩

omit F in
theorem wBlind_pos {k t xs d m a}
    (h : (E.Z.wBlind E.codec k t xs d).val (β.typedFn hashFn) = some (m, some a)) : m ≠ 0 := by
  unfold wBlind at h
  split at h
  swap; · cases h
  rw [Comp.val_map] at h
  obtain ⟨⟨m', o⟩, h', e⟩ := Option.map_eq_some_iff.1 h
  clear h; rename' h' => h
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  rw [val_blindN, blindOn, Comp.val_bind, Suite.val_hash, Option.bind_some] at h
  split at h
  swap; · cases h; cases e
  rw [Comp.val_bind, Suite.val_forFin (v := fun i => _) fun i => by
    rw [Comp.val_map, Suite.val_hash]; rfl, Option.bind_some] at h
  split_ifs at h
  · cases h; cases e
  rw [Suite.val_liftCl] at h
  refine Blind.firstSomeN_pos (fun c => ?_) h
  rw [c] at h; cases h; cases e

/-- **The API computes the calls of the specification.** -/
noncomputable def api_meets (twice : Bool) : (apiCalls E.cx.s.id twice).Meets
    (spec E.codec Good β) hashFn (body E.codec β hashFn) none where
  sk := SkRel E
  ck := CkRel E
  st := StRel E
  derive m l hm := by
    obtain ⟨d, hd⟩ := mem_uniformDigest.1 hm
    refine ⟨_, mem_uniformDigest.2 ⟨_, rfl⟩, ?_, spec_derive _ _⟩
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (F.derive E.cx.s.id m l)
    have : m.length = num(digestBytes) := by simpa [bv, bytesV] using (congrArg List.length hd).symm
    cases r with
    | Err _ => dsimp only at hr; omega
    | Ok s =>
      show mapOk _ _ = _
      rw [e, mapOk, andThen_ok]
      refine congrArg (fun z => Result.ok (core.result.Result.Ok z)) (hr.trans ?_)
      unfold deriveIn
      rw [id_bv, show (bv m).length = m.length by simp [bv, bytesV]]
  generate s hs := by
    obtain ⟨d, hd⟩ := mem_uniformDigest.1 hs
    obtain ⟨b, eb, hb⟩ := withDigest_eq hd
    dsimp only
    rw [eb, F.server.fromSeed, ite_self, ← hd]
    have g := F.server.generate b _ hb
    have R := F.refines.generate (toWords d)
    rw [digestV_toWords] at R
    rcases cases_of R with ⟨e, h, v⟩ | ⟨k, ⟨a, sk⟩, h, v, -, hpk, hsk⟩
    · exact ⟨_, spec_keyGen (F.hash ▸ v), .inl ⟨_, by rw [g, h, via_err, andThen_err], rfl⟩⟩
    · obtain ⟨rs, es, -, hl, -⟩ := WP.spec_imp_exists (F.refines.loadSk k.2.deref)
      obtain ⟨srv, rfl, hsrv⟩ := hl _ a sk v (by rw [deref_val]; exact hsk)
      rw [h, via_ok, es, via_ok] at g
      have dd : (⟨k.2.deref⟩ : alloc.vec.Vec U8).deref = k.2.deref :=
        (Slice.eq_iff _ _).2 (deref_val _)
      have hpk' : bytesV k.1.val = E.codec.pk (sk.pk, sk.π) := hpk
      refine ⟨_, spec_keyGen (F.hash ▸ v), .inr ⟨(serverOf E.cx k.2.deref srv, bytesV k.1.val),
        ((sk, E.C.encSk d a (β.typedFn hashFn (.inr (.kid2 sk.π))) sk.kid),
          E.codec.pk (sk.pk, sk.π)), ?_, rfl, ⟨b, k.1, g, hpk', ?_, ?_, hsrv, ?_⟩, hpk'⟩⟩
      · rw [g, good, andThen_ok, F.server.toBytes, bind_ok', F.server.load]
        simp only [serverOf, dd, es, via_ok, mapOk, good, andThen_ok]
      · simp only [serverOf, dd, es]
      · simp only [serverOf, dd]
      · rw [← F.hash]; erw [E.eqs.kid2]
        exact (congrArg bytesV (deref_val k.2)).trans hsk
  names a b h := by
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (F.server.keyRef a h.server)
    obtain ⟨-, -, -, -, -, -, hs, hb⟩ := h
    constructor
    · show bytesOf _ _ = _
      rw [F.server.toBytes, bytesOf, value_ok]; exact hb
    · show bytesOf _ _ = _
      rw [e, bytesOf, value_ok]; exact (isRef_iff.1 hr).trans (congrArg _ hs.key.kid)
  blindEval a b t r h := by
    show ∃ o, _ ∧ Gives _ (mapOk _ _) o
    rw [F.server.blindEvaluate _ _ _ h.server]
    obtain ⟨-, -, -, -, el, -, hs, -⟩ := h
    rcases cases_of ((plays F).blindEvaluate _ _ t r hs) with ⟨e, x, v⟩ | ⟨y, z, x, v, hy⟩ <;> rw [x]
    · refine ⟨none, spec_blindEval ?_, .inl ⟨_, by rw [via_err, mapOk, andThen_err], rfl⟩⟩
      unfold cut; split_ifs
      · exact v
      · rw [wEvaluate_nil (short_codec E)]; rfl
    · refine ⟨_, spec_blindEval ?_, .inr ⟨_, z, by rw [via_ok, mapOk, good, andThen_ok], rfl, hy⟩⟩
      have := (F.lengths.request _ _ _ _ _ el x).2.1; have := F.maxReq
      rw [cut, if_pos (by simp [bv, bytesV] at *; omega)]; exact v
  evaluate a b t x h := by
    show ∃ o, _ ∧ Gives _ (mapOk _ _) o
    have cx := h.cx
    obtain ⟨-, -, -, -, -, -, hs, -⟩ := h
    rcases cases_of ((plays F).evaluate _ _ _ t x hs.ek) with ⟨e, c, v⟩ | ⟨y, z, c, v, rfl⟩ <;>
      obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (F.server.evaluate a x t _ cx c) <;> rw [er]
    · subst hr; exact ⟨_, spec_evaluate v, .inl ⟨_, andThen_err .., rfl⟩⟩
    · obtain ⟨w, rfl, hw⟩ := hr
      exact ⟨_, spec_evaluate v, .inr ⟨_, _, andThen_ok .., rfl, hw⟩⟩
  verify a b t x y h := by
    obtain ⟨ek, e, hek, hl⟩ := evaluator_eq F h
    show ∃ v, _ ∧ Std.bind _ _ = _
    rw [e, good, bind_ok']
    rcases cases_of ((plays F).evaluate _ _ _ t x hek) with ⟨e, c, v⟩ | ⟨w, z, c, v, rfl⟩ <;>
      obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (F.evaluator.verify ek x t y _ hl c) <;>
      refine ⟨_, spec_verify _ v, er.trans (congrArg _ ?_)⟩ <;> rw [Bool.eq_iff_iff, hr]
    · exact iff_of_false (by simp) fun c => by cases of_decide_eq_true c
    · exact ⟨fun ⟨_, c, e⟩ => by cases c; exact decide_eq_true (congrArg some e.symm),
        fun c => ⟨_, rfl, (Option.some.inj (of_decide_eq_true c)).symm⟩⟩
  upkeep a b h := by
    obtain ⟨ek, e, -⟩ := evaluator_eq F h
    obtain ⟨seed, pk, g, hpk, el, es, -⟩ := h
    refine ⟨_, spec_upkeep _, ?_⟩
    show Std.bind _ _ = _
    rw [F.server.toBytes, bind_ok', F.server.load, el, via_ok, good, andThen_ok, ← es, e, good,
      andThen_ok, F.server.publicKeyAgain _ _ _ g, mapOk, good, andThen_ok, hpk]
  validate pk r := by
    have h := core_validate F pk
    obtain ⟨o, v, h⟩ : ∃ o, (E.Z.wValidate E.codec (cut (bv pk))).val (β.typedFn hashFn) = some o ∧
        ((∃ e, keygen.validate E.cx pk = .ok (.Err e) ∧ o = none) ∨
          ∃ a b, keygen.validate E.cx pk = .ok (.Ok a) ∧ o = some b ∧ E.KeyRep a b) := by
      rcases h with ⟨e, x, v⟩ | ⟨a, b, x, v, k⟩
      exacts [⟨_, v, .inl ⟨e, x, rfl⟩⟩, ⟨_, v, .inr ⟨a, b, x, rfl, k⟩⟩]
    refine ⟨_, spec_validate _ v, ?_⟩
    cases r with
    | some r => exact named_gives F r (F.client.validate pk) h
    | none =>
      show Gives _ (api.PublicKey.validate_any ..) _
      rw [F.client.validateAny]
      rcases h with ⟨e, x, rfl⟩ | ⟨a, b, x, rfl, k⟩ <;> rw [x]
      · exact .inl ⟨_, via_err .., rfl⟩
      · exact .inr ⟨_, b, via_ok .., rfl, rfl, k⟩
  shorten pk r a h := by
    obtain ⟨key, x⟩ : ∃ key, keygen.validate E.cx pk = .ok (.Ok key) := by
      rcases core_validate F pk with ⟨e, x, -⟩ | ⟨key, -, x, -⟩
      swap; · exact ⟨key, x⟩
      cases r with
      | none => simp [apiCalls, F.client.validateAny, x] at h
      | some r =>
        obtain ⟨p, ep, -⟩ := WP.spec_imp_exists (F.common.parseRef r)
        cases p <;> simp [apiCalls, ep, F.client.validate, x] at h
    have l := F.lengths.validate pk key x
    obtain ⟨o, -, -, eo, -⟩ := F.refines.shortAgrees _ _ x
    obtain ⟨p, ws, hb, hA, ho⟩ := (spec_of_ok (F.refines.shorten pk) eo).1 o rfl
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
    have inj : Injective fun k : PubKey E.C.hashes × List Word => E.C.encPk k.1 k.2 :=
      fun a b h => Prod.ext (encPk_inj h).1 (encPk_inj h).2
    refine ⟨_, spec_shorten (pk := p) (π := ws) (A := A) ?_ (F.hash ▸ hA), .inr ⟨_, _, ?_, rfl, ho⟩⟩
    · have := F.maxPk
      rw [cut, if_pos (by simp [bv, bytesV] at *; omega), show bv pk = _ from hb]
      exact partialInv_left inj (p, ws)
    · show mapOk _ _ = _
      rw [F.client.shorten, if_pos l, eo, via_ok, mapOk, good, andThen_ok]
  stored sh r := by
    rcases core_load F sh with ⟨e, x, v⟩ | ⟨a, b, x, v, k⟩
    · exact ⟨_, spec_stored _ v, named_gives F r (F.client.fromShort sh) (.inl ⟨e, x, rfl⟩)⟩
    · exact ⟨_, spec_stored _ v, named_gives F r (F.client.fromShort sh) (.inr ⟨a, b, x, rfl, k⟩)⟩
  cref := by
    rintro ⟨cx, key⟩ b ⟨rfl, hk⟩
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (F.client.keyRef key)
    show bytesOf _ _ = _
    rw [e, bytesOf, value_ok]; exact (isRef_iff.1 hr).trans (congrArg _ hk.kid)
  blind := by
    rintro ⟨cx, key⟩ b t xs rnd ⟨rfl, hk⟩ hr
    obtain ⟨d, hd⟩ := mem_uniformDigest.1 hr
    obtain ⟨w, e, hw⟩ := withDigest_eq hd
    dsimp only
    rw [e, F.client.blind _ _ _ _ _ hw, ← hd]
    have p := (plays F).blind key b t xs (toWords d) hk
    rw [digestV_toWords] at p
    rcases cases_of p with ⟨er, x, v⟩ | ⟨y, z, x, v, hy⟩ <;> rw [Comp.val_map] at v <;>
      obtain ⟨⟨m, o⟩, v, eo⟩ := Option.map_eq_some_iff.1 v <;> dsimp only at eo <;> subst eo <;>
      rw [x, body_eq v]
    · rw [via_err, mapOk, andThen_err]
      refine ⟨.inl ⟨_, rfl, rfl⟩, ?_⟩
      rw [Blind.blind_kind E hk (n := (m, none)) (by rw [digestV_toWords, F.hash]; exact v) x]
      cases er <;> simp [err]
    · rw [via_ok, mapOk, good, andThen_ok]
      refine ⟨.inr ⟨_, (z.1, some z.2), rfl, rfl, hy.1, rfl, rfl, rfl, hy.2⟩,
        iff_of_false (wBlind_pos v) ?_⟩
      rintro ⟨e, c, -⟩; cases Result.ok_injective c
  finalize := by
    rintro ⟨⟨cx, key⟩, id, used, st⟩ b r h
    cases b with
    | none =>
      refine ⟨none, .Err .Verify, (⟨cx, key⟩, erased ⟨id, used, st⟩), spec_spent _, ?_, .inl ⟨_, rfl, rfl⟩, rfl⟩
      show Std.bind _ _ = _
      rw [F.common.spent _ _ _ (.inl h), bind_ok']
    | some b =>
      obtain ⟨rfl, rfl, rfl, hs⟩ := h
      rcases cases_of ((plays F).finalize st b r hs) with ⟨e, x, v⟩ | ⟨y, z, x, v, hy⟩ <;>
        obtain ⟨r', er, hr⟩ := F.client.finalize key st r _ x
      · subst hr
        exact ⟨_, .Err (err e), (⟨E.cx, key⟩, erased ⟨E.cx.s.id, false, st⟩), spec_finalize v,
          by show Std.bind _ _ = _; rw [er, bind_ok'],
          .inl ⟨_, rfl, rfl⟩, rfl⟩
      · obtain ⟨bs, rfl, hb⟩ := hr
        refine ⟨_, .Ok (bs.val.map (bytesV ·.val)), (⟨E.cx, key⟩, erased ⟨E.cx.s.id, false, st⟩), spec_finalize v,
          by show Std.bind _ _ = _; rw [er, bind_ok'],
          .inr ⟨_, _, rfl, rfl, ?_⟩, rfl⟩
        have : bs.val.map (bytesV ·.val) = (y.val.map digestV).map encD := by
          rw [List.map_map]
          generalize bs.val = u, y.val = w at hb
          induction hb with
          | nil => rfl
          | cons h _ ih => rw [List.map_cons, List.map_cons, ih]; exact congrArg (· :: _) h
        exact this.trans ((congrArg (List.map encD) hy).trans List.map_ofFn)
  spend _ _ _ := rfl

omit F in
theorem det_isSome {Q α : Type} {R : Q → Type} {c : Comp Q R α} (h : c.Det) (H) : (c.val H).isSome := by
  induction h with
  | pure => rfl
  | query q k _ ih => exact ih _

omit F in
theorem validate_isSome (dv : ∀ st A π, (E.N.pk.verify st A π).Det) (b) :
    ((E.Z.wValidate E.codec b).val (β.typedFn hashFn)).isSome := by
  unfold wValidate
  split
  swap; · rfl
  simp only [val_lift, Suite.checkKey, Comp.val_bind, Suite.val_hash, Option.bind_some]
  split
  swap; · rfl
  rw [Suite.checkKeyWith, Comp.val_bind, Suite.val_liftPk]
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (det_isSome (dv _ _ _) _)
  erw [e, Option.bind_some]
  split_ifs <;> rfl

/-- **The API refines the specification.** -/
noncomputable def api_refines (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det)
    (dv : ∀ st A π, (E.N.pk.verify st A π).Det) (twice : Bool) :
    ((apiCalls E.cx.s.id twice).scheme (spec E.codec Good β)).Refines
      ((spec E.codec Good β).mapLeak noAttempt) hashFn :=
  (api_meets F twice).refines (refuses (short_codec E) (fun _ _ _ _ _ _ => det_isSome (dp ..) _)
    (validate_isSome dv))

end Sylvanite.Impl.Code
