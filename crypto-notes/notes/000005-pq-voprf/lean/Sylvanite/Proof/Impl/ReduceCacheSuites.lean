import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceCacheTime
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Impl.ReduceStep
import Sylvanite.Proof.Math.Final.LazyNear
import Sylvanite.Proof.Leak.Bound.Oracle
import Sylvanite.Proof.Leak.Bounds.P192T.ReduceCache
import Sylvanite.Proof.Leak.Bounds.V192.ReduceCache
import Sylvanite.Proof.Leak.Bounds.V192T.ReduceCache
import Sylvanite.Proof.Leak.Bounds.B192.ReduceCache
/-! The core meets the needs of the cache layer in each suite. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Function

namespace Sylvanite.Impl.Cache
open Cost Final Nizk Consts Suites
open Seeding (induced)

section
variable {𝒪 : List Byte → Block} [Hashing 𝒪] (E : Env)

theorem load_spec (b : Slice U8) : cache.load E.cx b ⦃ r => (∀ key, r = some key → ∃ ck, E.KeyRep key ck) ∧
    ∀ pk π A, bytesV b.val = E.pkBytes pk π → E.matA pk = some A →
      ∃ key, r = some key ∧ E.KeyRep key ⟨induced E.H (.inl (.kid pk π)), ⟨pk.mat, A⟩⟩ ⦄ := by
  unfold cache.load
  apply WP.spec_bind (E.refines.shorten b)
  rintro r ⟨a1, a2⟩
  rcases r with o | _
  swap
  · simp only [WP.spec_ok]
    exact ⟨by simp, fun pk π A e eA => by obtain ⟨_, x⟩ := a2 pk _ e (by simp [eA]); cases x⟩
  obtain ⟨pk', ws, e1, e2, e3⟩ := a1 o rfl
  apply WP.spec_bind (E.refines.loadShort o.deref)
  rintro r ⟨b1, b2⟩
  rcases r with key | _
  swap
  · obtain ⟨_, x⟩ := b2 _ _ ((congrArg bytesV (Trie.dval o)).trans e3) e2; cases x
  obtain ⟨pk₂, d, A₂, f1, f2, f3⟩ := b1 key rfl
  simp only [WP.spec_ok]
  refine ⟨fun _ x => by cases x; exact ⟨_, f3⟩, fun pk π A e eA => ⟨key, rfl, ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := encPk_inj (e1.symm.trans e)
  obtain ⟨rfl, hd⟩ := encPk_inj (f1.symm.trans ((congrArg bytesV (Trie.dval o)).trans e3))
  obtain rfl := List.ofFn_injective hd
  obtain rfl := Option.some.inj (f2.symm.trans eA)
  refine (congrArg (fun x => E.KeyRep key ⟨x, _⟩) ?_).mpr f3
  refine (E.eqs.kid0 ..).trans ?_
  erw [E.eqs.kid1, E.eqs.kid2]; rfl

theorem verify_spec (wf : ∀ π, E.nz.wfCl π) {key ck} (hk : E.KeyRep key ck) (info req : Slice U8) :
    server.verify_request E.cx key info req ⦃ r =>
      acceptsOf E.codec (induced E.H) ck (bytesV info.val) (bytesV req.val) = PMF.pure r.isSome ⦄ := by
  classical
  have val : ∀ t q, (recheck ck t q).val (induced E.H) = some (decide (E.Accepts ck t q)) := by
    intro t q
    obtain ⟨x, hx⟩ : ∃ x, x = decide (E.Accepts ck t q) := ⟨_, rfl⟩
    rw [← hx]
    replace hx : x = true ↔ E.Accepts ck t q := by simp [hx]
    simp only [recheck, Comp.val_bind, Suite.val_hash, Option.bind_some, Env.Accepts] at hx ⊢
    rw [show induced E.H (.inl (.ht ck.kid t)) = E.H (.inl (.inl (.ht ck.kid t))) from rfl]
    rcases eh : E.S.H.toH (E.H (.inl (.inl (.ht ck.kid t)))) with _ | h <;> rw [eh] at hx
    · cases x <;> simp at hx; rfl
    · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (E.nz.detVerCl ⟨ck.kid, t, h, q.ct⟩ ck.K q.π)
      refine (Suite.val_liftCl ..).trans (e.trans ?_)
      simp only [Option.some.injEq, exists_eq_left'] at hx
      erw [e] at hx
      cases b <;> cases x <;> simp [e] at hx ⊢
  apply WP.spec_mono (verify_request_spec E key hk info req)
  rintro (_ | ⟨u, v⟩) ⟨h1, h2⟩ <;> unfold acceptsOf
  · split
    · rename_i t q e1 e2
      rw [Comp.eval_of_val (val t q), decide_eq_false (h2 rfl t q (partialInv_some e1).symm (wf _)
        (partialInv_some e2).symm)]; rfl
    · rfl
  · obtain ⟨t, q, e1, -, e2, a, -⟩ := h1 u v rfl
    rw [inv_tag e1, inv_req e2]
    exact (Comp.eval_of_val (val t q)).trans (congrArg _ (decide_eq_true a))
end

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F]
  [Algebra (ZMod P.q) F] {c : ClientCfg P F} {k : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

/-- From links under all hash functions that store the key matrix in one way. -/
noncomputable def Core.of (T : Setting C (proofs C.hashes c k))
    (eW : T.W = C.codec _ (C.clCodec c).words (C.pkCodec k).words) (eβ : T.β = bridge h (proofBytes h f))
    (L : ∀ O, @Link O (Hashing.oracle O) cx P C F _ _ _ c k wf h f)
    (hM : ∀ O O', (letI := Hashing.oracle O; (L O).nz.Mx) = (letI := Hashing.oracle O'; (L O').nz.Mx))
    (Sh : keygen.Key → Prop) (hS : ∀ O b key, @cache.load (Hasher.oracle O) cx b = .ok (some key) → Sh key) :
    Core T cx where
  KR key ck := Sh key ∧ ∀ O, letI := Hashing.oracle O; (L O).env.KeyRep key ck
  id := BitVec.eq_of_toNat_eq (by
    rw [← wf.num.id, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt cx.s.id.bv.isLt).symm)
  kid _ _ h := letI := Hashing.oracle 0; (h.2 0).kid
  words := WP.spec_mono (ct_words_spec wf) fun r e => by
    have := ctLen_le wf
    exact ⟨by rw [e]; simp only [ctLen, Params.ctWords, mul_assoc], e ▸ this⟩
  load O b := by
    letI := Hashing.oracle O
    have all : ∀ {key ck}, (L O).env.KeyRep key ck →
        ∀ O', letI := Hashing.oracle O'; (L O').env.KeyRep key ck := fun ⟨x1, x2, x3, x4, x5, x6⟩ O' =>
      letI := Hashing.oracle O'; ⟨x1, x2, x3, x4, x5, (congrFun (congrFun (hM O O') _) _).mp x6⟩
    obtain ⟨r, er, x⟩ := WP.spec_imp_exists (load_spec (L O).env b)
    refine (congrArg (WP.spec · _) er).mpr ((WP.spec_ok _).2 ⟨fun key e => ?_, fun pk π A e eA => ?_⟩)
    · exact (x.1 key e).imp fun _ y => ⟨hS O b key (e ▸ er), all y⟩
    · rw [eW, ← (L O).codec_env] at e
      rw [eβ] at eA ⊢
      obtain ⟨key, y1, y2⟩ := x.2 pk π A e eA
      exact ⟨key, y1, hS O b key (y1 ▸ er), all y2⟩
  verify O key ck info req x := by
    letI := Hashing.oracle O
    refine WP.spec_mono (verify_spec (L O).env (L O).wfCl (x.2 O) info req) fun r e => ?_
    rw [accepts, eW, eβ, ← (L O).codec_env]; exact e

theorem hyp {N : Proofs P C.hashes} {T : Setting C N} (hL : T.Lens) (h1 : 0 < P.ctWords)
    (h2 : P.nMain ≤ 2 ^ 10) : CacheHyp T :=
  ⟨hL, T.ctFirst, h1, fun r => by
    change (C.encResponse N r).length ≤ _
    rw [encResponse, List.length_append, Params.length_encFs]
    have : ((r.hc.map fun d => encD d).getD []).length ≤ num(digestBytes) := by
      cases r.hc; exacts [Nat.zero_le _, (Sylvanite.length_encD _).le]
    change P.nMain * num(fpBytes) + _ ≤ _; omega⟩

/-- The same numbers serve all suites. -/
def nums : Nums := ⟨2 ^ 29, 2 ^ 20, 2 ^ 26 + 2 ^ 24, 2 ^ 30 + 2 ^ 27, 2 ^ 18, 2 ^ 25, 181, 501⟩

open Leak Leak.Bound in
/-- The form of the theorems of Proof/Leak/Bounds. -/
abbrev Bd (cx O s op m w c) := @B Wt.steps _ (stepO O cx s op m w)
  (@Of.sylvanite_reduce.cache.step.tr (Hasher.oracle O) oracleTr cx s op m w) (fun _ => True) c

theorem Bd.le {O s op m w c a h l} (x : Bd cx O s op m w c) (h1 : c.s ≤ a) (h2 : c.h ≤ h) (h3 : c.b ≤ l)
    (h4 : c.a < 2 ^ 31 ∨ c.h = 0) : Le ((cacheProgram cx).code s op m w O) a h l := fun e => by
  obtain ⟨r, er⟩ : ∃ r, stepO O cx s op m w = .ok r := by
    change (Option.ofResult (stepO O cx s op m w)).isSome at e
    unfold Option.ofResult at e
    split at e
    exacts [⟨_, Result.match.isOk.1 ‹_›⟩, by cases e]
  have y := (Leak.Bound.B.within x er).2
  refine ⟨y.steps.trans h1, y.calls.trans h2, y.bytes.trans h3, fun b hb => ?_⟩
  rcases h4 with h4 | h4
  · exact (y.each b hb).trans_lt h4
  · exact absurd (y.calls.trans_eq h4) (Nat.not_le.2 (List.length_pos_of_mem hb))

theorem all_le {m : RMsg} {l} (h : ∀ b ∈ ofMsg m, b.length ≤ l) :
    Leak.Bound.All (fun v : alloc.vec.Vec U8 => v.val.length ≤ l) m.val := fun v hv => by
  simpa using h _ (List.mem_map_of_mem (f := fun v : alloc.vec.Vec U8 => bytesV v.val) hv)

theorem lt_size {m : List Bytes} {b} (h : b ∈ m) : b.length < size m :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := (·.length + 1)) h)

open Leak.Bound in
theorem steps_of {N : Proofs P C.hashes} {T : Setting C N} {K : Core T cx} {Sh : keygen.Key → Prop}
    (hK : ∀ key ck, K.KR key ck → Sh key)
    (start : ∀ O m w, All (fun v => v.val.length ≤ 16777216) m.val →
      Bd cx O .Fresh 0#u8 m w ⟨536870912, 16777216, 1048576, 83886080⟩)
    (heavy : ∀ O op key pk seen m w l, op = 5#u8 ∨ op = 4#u8 → Sh key → pk.val.length ≤ 16777216 →
      All (fun v => v.val.length ≤ 16777216) (vals seen) → m.val.length ≤ 3 →
      All (fun v => v.val.length ≤ l) m.val → Bd cx O (.Ready ⟨key, pk, seen⟩) op m w
        ⟨199 * l + 1207959552, l + 16777216, 262144, l + 33554432⟩)
    (light : ∀ O s op m w l, Light s op → m.val.length ≤ 3 → All (fun v => v.val.length ≤ l) m.val →
      Bd cx O s op m w ⟨3 * l + 501 * extra s + 181, l + 512, 0, 0⟩) : Steps K nums where
  fuel := by decide
  start O m w h := (start O m w (all_le fun b hb => by have := lt_size hb; omega)).le
    le_rfl le_rfl le_rfl (.inl (by decide))
  heavy O h op m w := fun ⟨_, _, _, hh⟩ ho h3 hs =>
    (heavy O op h.key h.pk h.seen m w (min (size (ofMsg m)) (2 ^ 30)) ho (hK _ _ hh.key)
      (by have := hh.pub ▸ hh.len; simpa [Layer.str] using this) hh.small (len_msg rfl ▸ h3)
      (all_le fun b hb => le_min (lt_size hb).le (hs b hb).le)).le
      (by simp only [nums]; omega) le_rfl (by simp only [nums]; omega) (.inl (by dsimp only; omega))
  light O s op m w hl h3 := (light O s op m w _ hl (len_msg rfl ▸ h3) (all_le fun b hb => (lt_size hb).le)).le
    (by simp only [nums]; omega) le_rfl le_rfl (.inr rfl)

protected theorem _root_.Sylvanite.SuiteId.cacheHyp (s : SuiteId) : CacheHyp s.setting :=
  hyp s.setting_lens (by cases s <;> decide +kernel) (by cases s <;> decide)

open Leak Leak.Bound Leak.Bounds.P192T in
theorem code_P192T {cx} (e : params_ctx.Ctx.new suites.P192T = .ok cx) :
    ∃ K : Core SuiteId.P192T.setting cx, Steps K nums := by
  obtain ⟨es, wf⟩ := of_spec SuiteId.P192T.new e
  have hc := fun O => (@ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) _ e).1
  refine ⟨.of (h := P192T_fits) (f := P192T_proofFits) _ rfl rfl (fun O => letI := Hashing.oracle O
      nizkLink wf _ _ (es ▸ SuiteId.P192T.clAgrees) SuiteId.P192T.clSize.1 SuiteId.P192T.clSize.2
        (keyVerifyOk wf _ _ (es ▸ SuiteId.P192T.pkAgrees) SuiteId.P192T.pkLinkOk) (keyProveOk wf _ _ (es ▸ SuiteId.P192T.pkAgrees) SuiteId.P192T.pkLinkOk))
      (fun _ _ => rfl) (fun key => @cache_load.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some key))
      fun O b key x => (@cache_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (hc O) _ x).1,
    steps_of (fun _ _ h => h.1) (fun O m w => @cache_start Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx m w 0 (hc O)) ?_ ?_⟩
  · rintro O _ key pk seen m w l (rfl | rfl)
    exacts [@cache_eval Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O),
      @cache_upkeep Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O)]
  · have up : ∀ {O s op m w l}, Bd cx O s op m w ⟨3 * l + 181, l + 512, 0, 0⟩ →
        Bd cx O s op m w ⟨3 * l + 501 * extra s + 181, l + 512, 0, 0⟩ := fun x a y =>
      ⟨trivial, @W.le Wt.steps _ _ _ (x a y).2 ⟨by dsimp only; omega, le_rfl, le_rfl, le_rfl⟩⟩
    rintro O s op m w l (⟨rfl, h, rfl⟩ | rfl | rfl | x) h1 h2
    · exact up (@cache_check Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    · exact up (@cache_echo Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    · exact up (@cache_end Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    cases s with
    | Fresh | Ready => exact x.elim
    | Waiting h k => obtain rfl := x; exact @cache_waiting Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h k m w l (hc O) h1 h2
    | Checking h => obtain rfl := x; exact up (@cache_checking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    | Dead => exact up (@cache_dead Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx op m w l (hc O) h1 h2)

open Leak Leak.Bound Leak.Bounds.V192 in
theorem code_V192 {cx} (e : params_ctx.Ctx.new suites.V192 = .ok cx) :
    ∃ K : Core SuiteId.V192.setting cx, Steps K nums := by
  obtain ⟨es, wf⟩ := of_spec SuiteId.V192.new e
  have hc := fun O => (@ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) _ e).1
  refine ⟨.of (h := V192_fits) (f := V192_proofFits) _ rfl rfl (fun O => letI := Hashing.oracle O
      nizkLink wf _ _ (es ▸ SuiteId.V192.clAgrees) SuiteId.V192.clSize.1 SuiteId.V192.clSize.2
        (keyVerifyOk wf _ _ (es ▸ SuiteId.V192.pkAgrees) SuiteId.V192.pkLinkOk) (keyProveOk wf _ _ (es ▸ SuiteId.V192.pkAgrees) SuiteId.V192.pkLinkOk))
      (fun _ _ => rfl) (fun key => @cache_load.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some key))
      fun O b key x => (@cache_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (hc O) _ x).1,
    steps_of (fun _ _ h => h.1) (fun O m w => @cache_start Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx m w 0 (hc O)) ?_ ?_⟩
  · rintro O _ key pk seen m w l (rfl | rfl)
    exacts [@cache_eval Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O),
      @cache_upkeep Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O)]
  · have up : ∀ {O s op m w l}, Bd cx O s op m w ⟨3 * l + 181, l + 512, 0, 0⟩ →
        Bd cx O s op m w ⟨3 * l + 501 * extra s + 181, l + 512, 0, 0⟩ := fun x a y =>
      ⟨trivial, @W.le Wt.steps _ _ _ (x a y).2 ⟨by dsimp only; omega, le_rfl, le_rfl, le_rfl⟩⟩
    rintro O s op m w l (⟨rfl, h, rfl⟩ | rfl | rfl | x) h1 h2
    · exact up (@cache_check Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    · exact up (@cache_echo Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    · exact up (@cache_end Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    cases s with
    | Fresh | Ready => exact x.elim
    | Waiting h k => obtain rfl := x; exact @cache_waiting Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h k m w l (hc O) h1 h2
    | Checking h => obtain rfl := x; exact up (@cache_checking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    | Dead => exact up (@cache_dead Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx op m w l (hc O) h1 h2)

open Leak Leak.Bound Leak.Bounds.V192T in
theorem code_V192T {cx} (e : params_ctx.Ctx.new suites.V192T = .ok cx) :
    ∃ K : Core SuiteId.V192T.setting cx, Steps K nums := by
  obtain ⟨es, wf⟩ := of_spec SuiteId.V192T.new e
  have hc := fun O => (@ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) _ e).1
  refine ⟨.of (h := V192T_fits) (f := V192T_proofFits) _ rfl rfl (fun O => letI := Hashing.oracle O
      nizkLink wf _ _ (es ▸ SuiteId.V192T.clAgrees) SuiteId.V192T.clSize.1 SuiteId.V192T.clSize.2
        (keyVerifyOk wf _ _ (es ▸ SuiteId.V192T.pkAgrees) SuiteId.V192T.pkLinkOk) (keyProveOk wf _ _ (es ▸ SuiteId.V192T.pkAgrees) SuiteId.V192T.pkLinkOk))
      (fun _ _ => rfl) (fun key => @cache_load.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some key))
      fun O b key x => (@cache_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (hc O) _ x).1,
    steps_of (fun _ _ h => h.1) (fun O m w => @cache_start Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx m w 0 (hc O)) ?_ ?_⟩
  · rintro O _ key pk seen m w l (rfl | rfl)
    exacts [@cache_eval Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O),
      @cache_upkeep Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O)]
  · have up : ∀ {O s op m w l}, Bd cx O s op m w ⟨3 * l + 181, l + 512, 0, 0⟩ →
        Bd cx O s op m w ⟨3 * l + 501 * extra s + 181, l + 512, 0, 0⟩ := fun x a y =>
      ⟨trivial, @W.le Wt.steps _ _ _ (x a y).2 ⟨by dsimp only; omega, le_rfl, le_rfl, le_rfl⟩⟩
    rintro O s op m w l (⟨rfl, h, rfl⟩ | rfl | rfl | x) h1 h2
    · exact up (@cache_check Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    · exact up (@cache_echo Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    · exact up (@cache_end Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    cases s with
    | Fresh | Ready => exact x.elim
    | Waiting h k => obtain rfl := x; exact @cache_waiting Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h k m w l (hc O) h1 h2
    | Checking h => obtain rfl := x; exact up (@cache_checking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    | Dead => exact up (@cache_dead Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx op m w l (hc O) h1 h2)

open Leak Leak.Bound Leak.Bounds.B192 in
theorem code_B192 {cx} (e : params_ctx.Ctx.new suites.B192 = .ok cx) :
    ∃ K : Core SuiteId.B192.setting cx, Steps K nums := by
  obtain ⟨es, wf⟩ := of_spec SuiteId.B192.new e
  have hc := fun O => (@ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) _ e).1
  refine ⟨.of (h := B192_fits) (f := B192_proofFits) _ rfl rfl (fun O => letI := Hashing.oracle O
      nizkLink wf _ _ (es ▸ SuiteId.B192.clAgrees) SuiteId.B192.clSize.1 SuiteId.B192.clSize.2
        (keyVerifyOk wf _ _ (es ▸ SuiteId.B192.pkAgrees) SuiteId.B192.pkLinkOk) (keyProveOk wf _ _ (es ▸ SuiteId.B192.pkAgrees) SuiteId.B192.pkLinkOk))
      (fun _ _ => rfl) (fun key => @cache_load.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some key))
      fun O b key x => (@cache_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (hc O) _ x).1,
    steps_of (fun _ _ h => h.1) (fun O m w => @cache_start Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx m w 0 (hc O)) ?_ ?_⟩
  · rintro O _ key pk seen m w l (rfl | rfl)
    exacts [@cache_eval Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O),
      @cache_upkeep Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key pk seen m w l (hc O)]
  · have up : ∀ {O s op m w l}, Bd cx O s op m w ⟨3 * l + 181, l + 512, 0, 0⟩ →
        Bd cx O s op m w ⟨3 * l + 501 * extra s + 181, l + 512, 0, 0⟩ := fun x a y =>
      ⟨trivial, @W.le Wt.steps _ _ _ (x a y).2 ⟨by dsimp only; omega, le_rfl, le_rfl, le_rfl⟩⟩
    rintro O s op m w l (⟨rfl, h, rfl⟩ | rfl | rfl | x) h1 h2
    · exact up (@cache_check Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    · exact up (@cache_echo Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    · exact up (@cache_end Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx s m w l (hc O) h1 h2)
    cases s with
    | Fresh | Ready => exact x.elim
    | Waiting h k => obtain rfl := x; exact @cache_waiting Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h k m w l (hc O) h1 h2
    | Checking h => obtain rfl := x; exact up (@cache_checking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx h m w l (hc O) h1 h2)
    | Dead => exact up (@cache_dead Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx op m w l (hc O) h1 h2)

end Sylvanite.Impl.Cache
