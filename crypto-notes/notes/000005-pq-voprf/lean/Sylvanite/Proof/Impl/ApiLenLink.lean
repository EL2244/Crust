import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Impl.ProtoAll
import Sylvanite.Proof.Math.Numbers.SizeWire
/-! The lengths of what the entry points accept and produce. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api
open Params Hash Nizk Consts

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k}
  {wf : Ctx.WF cx C}

/-- The lengths that the specification's encodings have. -/
def sizesOf (C : Consts P) (c : ClientCfg P K) (k : KeyCfg P) : Sizes where
  minPk := 2 + bodyBytes C + 8 * pkFixed k
  maxPk := 2 + bodyBytes C + 8 * pkFixed k + num(digestBytes) * k.l * k.logD
  short := 2 + bodyBytes C + num(digestBytes)
  ek := num(2 + digestBytes) + num(fpBytes) * (P.e + 1)
  minReq := ctBytes P + 8 * clFixed c
  maxReq := ctBytes P + 8 * clFixed c + num(digestBytes) * c.l * c.logN
  resp := num(fpBytes) * P.nMain + if P.nChk = 0 then 0 else num(digestBytes)

theorem ProofSize.within {a logN l ws} (s : ProofSize a logN l ws) :
    8 * a ≤ 8 * ws.length ∧ 8 * ws.length ≤ 8 * a + num(digestBytes) * l * logN := by
  obtain ⟨S, rfl, -, -, e⟩ := s
  have := Merkle.length_siblings logN (fun _ => ()) S
  rw [Merkle.length_siblings_eq] at this
  rw [Nat.mul_assoc]; omega

theorem len_lt (b : Str) : b.length < 2 ^ 64 := by
  have := b.property
  have := Usize.bounds_eq
  scalar_tac

/-- The proof in a request comes from the prover. -/
theorem proof_of_blind {S : Suite} {Z : Seeding S} {H : ∀ q, Z.R q} {ck tag xs rnd o}
    (hv : (Z.blind ck tag xs rnd).val H = some (some o)) : ∃ st K w y r,
      (Z.proveCl st K w y r).val (fun q => H (.inl (.inr (.inl q)))) = some (some o.1.π) := by
  cases eh : S.H.toH (H (.inl (.inl (.ht ck.kid tag)))) with
  | none => cases (Blind.val_blind_none _ ck tag xs _ eh).symm.trans hv
  | some hh =>
    rw [Blind.val_blind_some _ ck tag xs _ eh fun _ => rfl] at hv
    split_ifs at hv; · cases hv
    obtain ⟨t, -, ha⟩ := Seeding.mem_of_val_firstSome hv
    simp only [Seeding.blindAttempt] at ha
    split at ha; swap; · cases ha
    split at ha; swap; · cases ha
    rw [Comp.val_bind] at ha
    obtain ⟨o, e1, e2⟩ := Option.bind_eq_some_iff.1 ha
    cases o with
    | none => cases e2
    | some π =>
      dsimp only at e2
      split_ifs at e2 <;> cases e2
      exact ⟨_, _, _, _, _, e1⟩

variable (L : Link wf h f) (R : L.env.Refines)
include R

theorem len_validate {b key} (e : keygen.validate cx b = .ok (.Ok key)) :
    (sizesOf C c k).minPk ≤ b.length ∧ b.length ≤ (sizesOf C c k).maxPk := by
  obtain ⟨h1, h2⟩ := spec_of_ok (R.validate b) e
  obtain ⟨pk, π, hw, hb⟩ := h1 ⟨_, rfl⟩
  obtain ⟨ck, hv, -⟩ := (h2 pk π hw hb).ok
  have l := congrArg List.length hb
  rw [length_bytesV, Env.pkBytes, length_pk] at l
  have lb := len_lt b
  change _ = 2 + bodyBytes C + 8 * (L.nz.encPk π).length at l
  cases eA : expandA L.env.C pk.seed with
  | none => cases (L.env.val_checkKey_none eA).symm.trans hv
  | some A =>
    obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 (L.nz.detVerPk pk A π)
    have := (L.env.val_checkKey eA ev).symm.trans hv
    cases v; · cases this
    have s := ProofSize.within (pk_verify_size h f ((pk_verify_iff h f _ pk A (ws := L.nz.encPk π)
      (by change b.val.length < _ at lb; omega)).2 ⟨π, congrFun L.encPk π, ev⟩))
    simp only [sizesOf]
    change _ ≤ b.val.length ∧ b.val.length ≤ _
    omega

omit R in
theorem len_short {l : List U8} {pk d} (e : bytesV l = L.env.shortBytes pk d) :
    l.length = (sizesOf C c k).short := by
  have := congrArg List.length e
  rw [length_bytesV, Env.shortBytes, length_pk, List.length_ofFn] at this
  exact this

omit R in
theorem len_respond {kid tag ct z rs}
    (e : (L.env.Z.lift (L.env.S.respond kid tag ct z)).val L.env.H = some rs) :
    (C.encResponse L.env.N rs).length = (sizesOf C c k).resp := by
  rw [Seeding.val_lift] at e
  have := Suite.respond_hc L.env.S _ kid tag ct z rs (by rw [Comp.eval_of_val e]; simp)
  refine (length_response (C := C) _ rs).trans ?_
  refine congrArg (num(fpBytes) * P.nMain + ·) ?_
  by_cases h0 : P.nChk = 0
  · exact (if_neg fun a => this.1 a h0).trans (if_pos h0).symm
  · exact (if_pos (this.2 h0)).trans (if_neg h0).symm

omit R in
theorem len_req {l : List U8} {rq : L.env.S.Request} (e : bytesV l = L.env.reqBytes rq)
    (s : ProofSize (clFixed c) c.logN c.l (L.nz.encCl rq.π)) :
    (sizesOf C c k).minReq ≤ l.length ∧ l.length ≤ (sizesOf C c k).maxReq := by
  have a := congrArg List.length e
  rw [length_bytesV, Env.reqBytes, length_request] at a
  have := ProofSize.within s
  change l.length = ctBytes P + 8 * (L.nz.encCl rq.π).length at a
  simp only [sizesOf]; omega

theorem len_request {sk key info req r} (e : server.load_sk cx sk = .ok (.Ok key))
    (e' : server.blind_evaluate cx key info req = .ok (.Ok r)) :
    (sizesOf C c k).minReq ≤ req.length ∧ req.length ≤ (sizesOf C c k).maxReq ∧
      r.length = (sizesOf C c k).resp := by
  obtain ⟨s, hs, -⟩ := (spec_of_ok (R.loadSk sk) e).1 key rfl
  obtain ⟨h1, h2⟩ := spec_of_ok (R.blindEvaluate key s info req hs) e'
  obtain ⟨tag, rq, ht, hw, hb⟩ := h1 ⟨_, rfl⟩
  obtain ⟨rs, hv, hr⟩ := (h2 tag rq ht hw hb).ok
  rw [Env.val_evaluate] at hv
  split_ifs at hv with acc; swap; · cases hv
  obtain ⟨hh, -, ev⟩ := acc
  obtain ⟨rs', e1, e2⟩ := Option.map_eq_some_iff.1 hv
  cases e2
  have l := congrArg List.length hb
  rw [length_bytesV, Env.reqBytes, length_request] at l
  have lb := len_lt req
  have := len_req L hb (cl_verify_size h f ((cl_verify_iff h f _ _ _ (ws := L.nz.encCl rq.π)
    (by change req.val.length < _ at lb; change _ = _ + 8 * (L.nz.encCl rq.π).length at l; omega)).2
      ⟨rq.π, congrFun L.encCl _, ev⟩))
  refine ⟨this.1, this.2, ?_⟩
  exact (length_bytesV _).symm.trans ((congrArg List.length hr).trans (len_respond L e1))

theorem len_blind {key info xs rnd req st} (hk : Loaded cx key)
    (e : client.blind cx key info xs rnd = .ok (.Ok (req, st))) :
    xs.length = P.nMain ∧ (sizesOf C c k).minReq ≤ req.length ∧ req.length ≤ (sizesOf C c k).maxReq ∧
      ∀ resp o, client.finalize cx st resp = .ok (.Ok o) → o.length = P.nMain := by
  obtain ⟨ck, hk⟩ := R.keyRep hk
  obtain ⟨h1, h2⟩ := spec_of_ok (R.blind key ck info xs rnd hk) e
  obtain ⟨tag, ins, ht, hi⟩ := h1 ⟨_, rfl⟩
  obtain ⟨⟨rq, cs⟩, hv, -, hb, hs⟩ := (h2 tag ins ht hi).ok
  have size : ProofSize (clFixed c) c.logN c.l (L.nz.encCl rq.π) := by
    obtain ⟨st, key, w, y, r, e1⟩ := proof_of_blind hv
    exact cl_prove_size ((cl_prove_eq h f _ st key w y r).trans
      ((congrArg (fun o => o.join.map (C.clCodec c).words) e1).trans
        (congrArg some (congrFun L.encCl _).symm)))
  have := len_req L hb size
  refine ⟨(List.length_map _).symm.trans ((congrArg List.length hi).trans List.length_ofFn), this.1, this.2, fun resp o e' => ?_⟩
  obtain ⟨g1, g2⟩ := spec_of_ok (R.finalize st cs resp hs) e'
  obtain ⟨rs, hr⟩ := g1 ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := (g2 rs hr).ok
  exact (List.length_map _).symm.trans ((congrArg List.length hb).trans List.length_ofFn)

omit R L [Fintype K] in
theorem len_response (wf : Ctx.WF cx C) {st b o} (e : client.finalize cx st b = .ok (.Ok o)) :
    b.length = (sizesOf C c k).resp := by
  obtain ⟨n, en, hn⟩ := WP.spec_imp_exists (response_len_spec wf)
  unfold client.finalize at e
  rw [en, bind_tc_ok] at e
  split at e
  · cases Result.ok_injective e
  · simp only [sizesOf]; scalar_tac

theorem lengths_of (t : Tame cx.s) (e : sizesN cx.s = sizesOf C c k) : Lengths cx (sizesN cx.s) where
  minPk := WP.spec_mono (min_pk_spec t) fun _ h => h.1
  maxPk := max_pk_spec t
  short := short_spec t
  ek := ek_spec t
  minReq := WP.spec_mono (min_req_spec t) fun _ h => h.1
  maxReq := max_req_spec t
  resp := resp_spec t
  validate _ _ a := e ▸ len_validate L R a
  loadShort b key a := by
    obtain ⟨pk, d, A, hb, -⟩ := (spec_of_ok (R.loadShort b) a).1 key rfl
    exact e ▸ len_short L hb
  loadSk b key a := by
    obtain ⟨s, -, -, -, seed, n, d, hb, -⟩ := (spec_of_ok (R.loadSk b) a).1 key rfl
    exact (length_bytesV _).symm.trans ((congrArg List.length hb).trans (length_sk ..))
  loadEk b ek a := by
    obtain ⟨kid, s, hb⟩ := (spec_of_ok (R.loadEk b) a).1 ⟨_, rfl⟩
    exact e ▸ (length_bytesV _).symm.trans ((congrArg List.length hb).trans (length_ek ..))
  request _ _ _ _ _ a b := e ▸ len_request L R a b
  response _ _ _ a := e ▸ len_response wf a

theorem shape_of (ok : Correct cx) (e : sizesN cx.s = sizesOf C c k)
    (hs : suites.suite cx.s.id = .ok (some cx.s))
    (hm : cx.s.mode ≠ params.MODE_PLAIN ↔ cx.s.n_main.val < cx.s.slots.val) :
    Shape cx (sizesN cx.s) where
  suite := hs
  generate d pk sk a := by
    obtain ⟨key, _, _, _, _, _, v, -⟩ := ok d pk sk a
    obtain ⟨_, -, -, -, hb⟩ := Computes.ok (spec_of_ok (R.generate d) a)
    have := len_validate L R v
    rw [← e, Slice.length, deref_val] at this
    exact ⟨this.1, this.2, (length_bytesV _).symm.trans ((congrArg List.length hb).trans (length_sk ..))⟩
  skBytes := by unfold params.SK_BYTES; rfl
  shorten b o a := by
    obtain ⟨pk, ws, -, -, hb⟩ := (spec_of_ok (R.shorten b) a).1 o rfl
    exact e ▸ len_short L hb
  putEk ek b l a := by
    obtain ⟨kid, s, hr⟩ := R.ekRep l
    have hb := spec_of_ok (R.putEk ek kid s hr) a
    exact e ▸ (length_bytesV _).symm.trans ((congrArg List.length hb).trans (length_ek ..))
  blind _ _ _ _ _ _ l a := by rw [e, wf.num.nMain]; exact len_blind L R l a
  untagged ht info hi := by
    have e0 : P.e = 0 := by
      have := wf.num.tau
      have := wf.num.small.2.2.2.2.1
      scalar_tac
    have no (tag : L.env.S.H.Tag) (a : bytesV info.val = tag.1.1) : False :=
      hi (by simpa [tag.2 e0] using congrArg List.length a)
    refine ⟨fun key xs rnd o l a => ?_, fun sk key req o l a => ?_, fun ek x o l a => ?_⟩
    · obtain ⟨ck, hk⟩ := R.keyRep l
      obtain ⟨tag, _, b, -⟩ := (spec_of_ok (R.blind key ck info xs rnd hk) a).1 ⟨_, rfl⟩
      exact no tag b
    · obtain ⟨s, hs, -⟩ := (spec_of_ok (R.loadSk sk) l).1 key rfl
      obtain ⟨tag, _, b, -⟩ := (spec_of_ok (R.blindEvaluate key s info req hs) a).1 ⟨_, rfl⟩
      exact no tag b
    · obtain ⟨kid, s, hr⟩ := R.ekRep l
      obtain ⟨tag, _, b, -⟩ := (spec_of_ok (R.evaluate ek kid s info x hr) a).1 ⟨_, rfl⟩
      exact no tag b
  verifiable := ⟨hm, by
    by_cases a : cx.s.mode = params.MODE_PLAIN
    · simp only [sizesN, a, if_true]; rw [if_neg fun b => hm.2 b a]
    · simp only [sizesN, a, if_false]; rw [if_pos (hm.1 a)]⟩

omit R L in
theorem lengths_shape {s} (v : Verified s C h f)
    (hn : params_ctx.Ctx.new s ⦃ cx => cx.s = s ∧ Ctx.WF cx C ⦄) (t : Tame s)
    (e : sizesN s = sizesOf C c k) (hs : suites.suite s.id = .ok (some s))
    (hm : s.mode ≠ params.MODE_PLAIN ↔ s.n_main.val < s.slots.val)
    (a : params_ctx.Ctx.new s = .ok cx) : cx.s = s ∧ Lengths cx (sizesN s) ∧ Shape cx (sizesN s) := by
  obtain ⟨cx', a', ok, -, wf, L, R, -⟩ := v
  cases Result.ok_injective (a.symm.trans a')
  obtain rfl := (spec_of_ok hn a).1
  exact ⟨rfl, lengths_of L R t e, shape_of L R ok e hs hm⟩

end Sylvanite.Impl.Api
