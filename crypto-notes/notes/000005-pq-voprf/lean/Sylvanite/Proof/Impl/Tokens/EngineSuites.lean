import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Tokens.Engine
import Sylvanite.Proof.Impl.Final.Claims
import Sylvanite.Proof.Impl.Scheme
import Sylvanite.Proof.Math.Sample.Pool
/-! The scheme `Plain` runs the API of each suite, so the drivers' theorems apply to it. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
namespace Sylvanite.Impl.Tok.Engine
open Final hiding Bytes Gives
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Comp Code Sylvanite.Bridge Hash Impl.Scheme

omit [Hashing 𝒪] in
theorem card_bits (n) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (FinEnum.equiv (α := BitVec n)), Fintype.card_fin, FinEnum.card_bitVec]

omit [Hashing 𝒪] in
/-- Uniform bytes as the encoding of a uniform value. -/
theorem draw_eq {X : Type} [Fintype X] [Nonempty X] (n : Usize) (enc : X → Tok.Bytes) (inj : Function.Injective enc)
    (len : ∀ x, (enc x).length = n.val) (card : Fintype.card X = 2 ^ (8 * n.val)) :
    ∃ g : X → V, (∀ x, bytesV (g x).val = enc x) ∧ draw n = (PMF.uniformOfFintype X).map g := by
  let f (d : X) : Fin n.val → Byte := fun i => (enc d)[i.val]'(by simp [len])
  have e : ∀ d, List.ofFn (f d) = enc d := fun d =>
    List.ext_getElem (by simp [len]) fun _ _ _ => by simp only [f, List.getElem_ofFn]
  have b : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun a c h => inj (by rw [← e, h, e]), by simp only [Byte, card, card_bits, Fintype.card_fun, Fintype.card_fin, ← pow_mul]⟩
  refine ⟨fun x => (toVec (enc x)).getD (.new _), fun x => ?_, ?_⟩
  · dsimp only
    rw [toVec, dif_pos (by rw [len]; scalar_tac)]
    simp [bytesV, Function.comp_def]
  · rw [draw, ← Sample.uniform_map_equiv (Equiv.ofBijective f b), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun d => ?_)
    simp only [Function.comp_apply, Equiv.ofBijective_apply, e]

omit [Hashing 𝒪] in
theorem seed_eq : uniformDigest = (draw num(digestBytes)#usize).map (bytesV ·.val) := by
  obtain ⟨g, a, b⟩ := draw_eq num(digestBytes)#usize encD encD_injective length_encD (by simp only [Digest, Word, card_bits, Fintype.card_fun, Fintype.card_fin, ← pow_mul]; exact congrArg _ rfl)
  rw [b, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun d => (a d).symm)

omit [Hashing 𝒪] in
theorem slice_bv (s : Tok.Str) : slice (bytesV s.val) = some s := by
  rw [slice, dif_pos (fits_bv s)]; congr 1; ext1; simp [bytesV, Function.comp_def]

omit [Hashing 𝒪] in
theorem vecs_bv (l : Strs) : vecs (l.val.map (bytesV ·.val)) = some l := by
  have : ∀ l : List V, (l.map (bytesV ·.val)).mapM vec = some l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have : vec (bytesV a.val) = some a := by
        rw [vec, show bytesV a.val = _ from (bv_deref a).symm, slice_bv]
        exact congrArg some (by ext1; exact (Slice.from_val ..))
      rw [List.map_cons, List.mapM_cons, ih, this]; rfl
  rw [vecs, this, Option.bind_some, dif_pos (by scalar_tac)]
  congr 1; ext1; simp

omit [Hashing 𝒪] in
theorem of_gives {α β γ} {rel : β → γ → Prop} {f : α → β} {x : Code.Out α} {o} (h : Gives rel (Code.mapOk f x) o) :
    ∃ y, x = .ok y ∧ (Code.plain (some (Code.mapOk f x))).2 = (okOf y).map f ∧ ∀ a ∈ okOf y, ∃ b ∈ o, rel (f a) b := by
  obtain ⟨y, rfl⟩ : ∃ y, x = .ok y := by
    revert h
    refine x.cases (motive := fun x => Gives rel (Code.mapOk f x) o → ∃ y, x = .ok y) (fun y _ => ⟨y, rfl⟩) ?_ ?_ <;>
      simp [Gives, Code.mapOk, andThen]
  refine ⟨y, rfl, ?_⟩
  cases y <;> simp_all [Gives, Code.mapOk, Code.plain, shown, value_ok, okOf]

def NoFault (a : api.Server) : Prop :=
  ∀ req info, a.blind_evaluate req info ≠ .ok (.Err .Fault)

theorem noFault {cx a} (s : Api.Server cx) (h : Api.IsServer cx a) : NoFault a := fun req info => by
  rw [s.blindEvaluate _ _ _ h]
  generalize server.blind_evaluate _ _ _ _ = x
  refine x.cases (motive := fun x => Api.via x Api.good ≠ _) ?_ ?_ ?_
  · rintro (y | y)
    · simp [Api.good]
    · cases y <;> simp [Api.err]
  all_goals simp [Api.via]

section
variable {id : U8} {twice : Bool} {S : Scheme Bytes (RB Bytes Block) ℕ} {O body spent}

theorem with_ref {α} (ref : Tok.Str) (f : Api.Ref → Code.Out α) {x : Code.Out α} (h1 : ∀ r : Api.Ref, r.val = ref.val → x = f r)
    (h2 : ref.length ≠ num(digestBytes + 1) → x = Api.bad .InvalidKey) {γ} {rel : α → γ → Prop} {o}
    (g : Gives rel (andThen (api.parse_ref ref) f) o) :
    ∃ y, x = .ok y ∧ (Code.plain (some (andThen (api.parse_ref ref) f))).2 = okOf y ∧ ∀ a ∈ okOf y,
      andThen (api.parse_ref ref) f = .ok (.Ok a) ∧ ∃ b, rel a b := by
  by_cases l : ref.val.length = (num(digestBytes + 1)#usize).val
  · have e := parse_ref_ok (r := .make _ ref.val l) (Array.make_val ..)
    rw [h1 (.make _ ref.val l) (Array.make_val ..)]
    rw [e, andThen_ok] at g ⊢
    rcases g with ⟨_, e, -⟩ | ⟨_, _, e, -, r⟩ <;> rw [e]
    · exact ⟨_, rfl, by simp [Code.plain, shown, value_ok, okOf], by simp [okOf]⟩
    · exact ⟨_, rfl, by simp [Code.plain, shown, value_ok, okOf], by rintro _ ⟨⟩; exact ⟨rfl, _, r⟩⟩
  · obtain ⟨_, e⟩ := parse_ref_bad l
    exact ⟨_, h2 l, by simp [e, Code.plain, shown, value_ok, okOf], by simp [okOf]⟩

/-- Keys and sessions are those that the specification knows. -/
noncomputable def runsPlain (m : (apiCalls id twice).Meets S O body spent) (seed : S.seed = uniformDigest)
    (nf : ∀ a b, m.sk a b → NoFault a) (H) : Runs Impl.Scheme.plain id ((apiCalls id twice).scheme S) H where
  ck k c := k = c ∧ ∃ b, m.ck k b
  st k s t := t = (k, s) ∧ ∃ b, m.st t b
  sk a c := a = c ∧ ∃ b, m.sk a b
  ev e c := evaluator id c = .ok (.Ok e) ∧ ∃ b, m.sk c b
  validate pk ref := by
    obtain ⟨o, -, g⟩ := m.validate pk (some ref)
    obtain ⟨y, e, p, r⟩ := with_ref ref _ (plain_ok.validate id pk ref) (fun l => (plain_ok.badRef id pk ref l).1) g
    refine ⟨y, e, fun o ho => ?_⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      simp only [Calls.validateOn, on₂, slice_bv, Option.bind_some, Option.map_some]
      erw [p]
      rcases h : okOf y with _ | a
      exacts [.none, .some ⟨rfl, (r a h).2⟩]
  stored pk ref := by
    obtain ⟨o, -, g⟩ := m.stored pk ref
    obtain ⟨y, e, p, r⟩ := with_ref ref _ (plain_ok.fromShort id pk ref) (fun l => (plain_ok.badRef id pk ref l).2) g
    refine ⟨y, e, fun o ho => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    simp only [on₂, slice_bv, Option.bind_some, Option.map_some]
    erw [p]
    rcases h : okOf y with _ | a
    exacts [.none, .some ⟨rfl, (r a h).2⟩]
  blind := by
    rintro k _ xs info ⟨rfl, b, hb⟩
    refine ⟨_, plain_ok.coins.1 k, ?_⟩
    have e : (((apiCalls id twice).scheme S).blind k (bytesV info.val) (xs.val.map (bytesV ·.val))).eval H =
        (draw num(digestBytes)#usize).map fun r => (apiCalls id twice).blindOn k (bytesV info.val) (xs.val.map (bytesV ·.val)) (bytesV r.val) :=
      (eval_map ..).trans (by erw [eval_coin]; rw [seed, seed_eq]; exact PMF.map_comp ..)
    rw [e]
    conv => arg 2; rw [← PMF.map_id (draw _)]
    refine coupled_map _ fun r hr => ?_
    have hs : Code.bv r.deref ∈ S.seed.support := by
      rw [seed, seed_eq]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, (bv_deref r).symm⟩
    have l : r.deref.val.length = num(digestBytes) := by
      obtain ⟨d, hd⟩ := mem_uniformDigest.1 (seed ▸ hs)
      simpa [Code.bv, bytesV] using (congrArg List.length hd).symm
    have g := (m.blind k b info xs r.deref hb hs).1
    simp only [apiCalls, withDigest, dif_pos l] at g
    obtain ⟨y, ey, -, rl⟩ := of_gives g
    refine ⟨y, (plain_ok.blind k xs info r.deref _ (Array.make_val ..)).trans ey, ?_⟩
    simp only [Calls.blindOn, slice_bv, vecs_bv, ← bv_deref r, apiCalls, withDigest, dif_pos l, ey]
    rcases y with y | y <;> simp only [Code.mapOk, andThen_ok, andThen_err, shown, value_ok, okOf]
    · obtain ⟨c, -, hc⟩ := rl y rfl
      exact .some ⟨rfl, rfl, _, hc.2⟩
    · exact .none
  finalize := by
    rintro k s _ resp ⟨rfl, b, hb⟩
    obtain ⟨o, x, a', -, e, -⟩ := m.finalize _ b resp hb
    obtain ⟨⟨y, s'⟩, ey, ex⟩ : ∃ y, api.PublicKey.finalize k s resp = .ok y ∧ _ = Result.ok (x, a') := by
      have := val_some.2 e
      erw [val_bind] at this
      obtain ⟨y, a, c⟩ := Option.bind_eq_some_iff.1 this
      exact ⟨y, val_some.1 a, val_some.1 c⟩
    refine ⟨y, s', ey, fun o ho => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    simp only [slice_bv]
    rw [ey, bind_ok', value_ok]
    cases y <;> simp [okOf, Code.plain, shown, value_ok]
  answer := by
    rintro a _ req info ⟨rfl, b, hb⟩
    obtain ⟨o, -, g⟩ := m.blindEval a b info req hb
    obtain ⟨y, ey, p, -⟩ := of_gives g
    refine ⟨y, ey, fun c => nf a b hb req info (c ▸ ey), fun o ho => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    simp only [on₂, slice_bv, Option.bind_some, Option.map_some]
    exact p.symm
  verify := by
    rintro e c x info y ⟨he, b, hb⟩
    obtain ⟨v, -, ev⟩ := m.verify c b info x y hb
    have : api.Evaluator.verify e x info y = .ok v := by simpa [apiCalls, he] using ev
    refine ⟨v, this, fun o ho => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    simp only [slice_bv]
    erw [he, bind_ok']
    simp only [this, value_ok]; rfl

end

theorem short_plain {id twice S body spent} (m : (apiCalls id twice).Meets S hashFn body spent) :
    Shortens (R := RB Bytes Block) Impl.Scheme.plain id S.shorten hashFn := fun pk ref key e => by
  by_cases l : ref.val.length = (num(digestBytes + 1)#usize).val
  swap; · cases Result.ok_injective ((plain_ok.badRef id pk ref l).1.symm.trans e)
  replace e := (plain_ok.validate id pk ref (.make _ ref.val l) (Array.make_val ..)).symm.trans e
  generalize Array.make _ ref.val l = r at e
  obtain ⟨o, v, g⟩ := m.shorten pk (some r.to_slice) key (by
    simp only [apiCalls, parse_ref_ok (r := r) (ref := r.to_slice) (by simp), andThen_ok, e])
  obtain ⟨y, ey, p, -⟩ := of_gives g
  exact ⟨y, ey, by rw [← p, g.plain_eq]; exact v⟩

/-- `Plain` runs the API of suite `id`, shortens keys as the specification does, and every key that the games generate can be used. -/
def Served (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop :=
  ∀ twice H, ∃ ρ : Runs Impl.Scheme.plain id ((apiCalls id twice).scheme S) H,
    Shortens (R := RB Bytes Block) Impl.Scheme.plain id S.shorten hashFn ∧
    ∀ s ∈ S.seed.support, ∀ l k pk, (l, some (k, pk)) ∈ ((((apiCalls id twice).scheme S).keyGen s).eval H).support →
      ρ.sk k k ∧ ∃ e, ρ.ev e k

open Nizk Consts Suites in
theorem served_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (v : Verified s C h f) (a : Api.Refines s n) (h1 : n.maxPk < 2 ^ 20) (h2 : n.maxReq < 2 ^ 20) (Good) :
    Served s.id (spec (C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words)
      Good (bridge h (proofBytes h f))) := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  obtain ⟨cx', e', hs, a1, -, a2, a3, a4⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  rw [← L.codec_env, ← hs]
  intro twice H
  have F : Facts L.env _ n := ⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩
  let m := api_meets (Good := Good) F twice
  have nf : ∀ a b, m.sk a b → NoFault a := fun a b r => noFault F.server r.server
  refine ⟨runsPlain m rfl nf H, short_plain m, fun s hs l k pk hk => ?_⟩
  have hk := plain_some_ok ((PMF.mem_support_pure_iff _ _).1 hk)
  obtain ⟨x, hx, eg⟩ := Option.map_eq_some_iff.1 hk
  obtain rfl : bytesV x.val = s := by
    rcases slice_cases s with ⟨-, e⟩ | ⟨-, y, e, hy⟩ <;> rw [e] at hx <;> cases hx
    exact hy
  obtain ⟨o, -, ⟨_, e, -⟩ | ⟨_, b, e, -, r, -⟩⟩ := m.generate x hs <;> cases Result.ok_injective (eg.symm.trans e)
  obtain ⟨ev, ee, -⟩ := evaluator_eq F r
  exact ⟨⟨rfl, _, r⟩, _, ee, _, r⟩

open Suites in
protected theorem _root_.Sylvanite.SuiteId.served (s : SuiteId) (Good) : Served s.rust.id (spec s.codec Good s.bridge) :=
  served_of s.verified s.api (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) Good
end Sylvanite.Impl.Tok.Engine
