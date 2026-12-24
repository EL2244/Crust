import Sylvanite.Proof.Math.Tokens.SuiteKind
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Tokens.Visit
import Sylvanite.Spec.Tokens.Trial
import Sylvanite.Proof.Impl.Tokens.Shipped
import Sylvanite.Proof.Impl.Tokens.KindsApi
import Sylvanite.Proof.Impl.Final.LiveSuites
/-! The bound on failed visits for the three token types, those of the verifiable suites. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core MeasureTheory
namespace Sylvanite.Impl.Tok.Visit
open Final hiding Bytes
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Visit Sylvanite.Tok.Served Code Served Engine Sylvanite.Comp Sylvanite.Bridge
  Impl.Scheme

section
variable {𝒪 : Bytes → Block} [Hashing 𝒪]

private theorem inv_bind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  obtain ⟨a, b, e⟩ := Option.bind_eq_some_iff.1 ((val_bind x f).symm.trans (val_some.2 h))
  exact ⟨a, val_some.1 b, val_some.1 e⟩

/-- Generated keys keep the lengths of the type. -/
def Keeps (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) (k : Kind) : Prop :=
  ∀ twice H, ∀ s ∈ S.seed.support, ∀ l sk b, (l, some (sk, b)) ∈ ((((apiCalls id twice).scheme S).keyGen s).eval H).support →
    (toVec b).isSome ∧ ∀ pk, Tok.Visit.Sized plain plain sk pk id k

open Nizk Consts Suites in
theorem keeps_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s}
    (v : Verified s C h f) (a : Api.Refines s (Api.sizesN s)) (h1 : (Api.sizesN s).maxPk < 2 ^ 20)
    (h2 : (Api.sizesN s).maxReq < 2 ^ 20) (h3 : (Api.sizesN s).short ≤ (Api.sizesN s).maxPk) (Good) :
    Keeps s.id (spec (C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words)
      Good (bridge h (proofBytes h f))) (plainKind s) := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  obtain ⟨cx', e', hs, a1, sh, a2, a3, a4⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  rw [← L.codec_env]
  unfold plainKind
  generalize Api.sizesN s = n at *
  subst hs
  intro twice H s hs l sk b hk
  have F : Facts L.env _ n := ⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩
  let m := api_meets (Good := Good) F twice
  have hk := plain_some_ok ((PMF.mem_support_pure_iff _ _).1 hk)
  obtain ⟨x, hx, eg⟩ := Option.map_eq_some_iff.1 hk
  obtain rfl : bytesV x.val = s := by
    rcases slice_cases s with ⟨-, e⟩ | ⟨-, y, e, hy⟩ <;> rw [e] at hx <;> cases hx
    exact hy
  have fit : (toVec b).isSome := by
    have eg := eg
    simp only [apiCalls, withDigest] at eg
    split at eg
    swap; · cases Result.ok_injective eg
    obtain ⟨y | y, -, eg⟩ := inv_bind eg
    swap; · cases Result.ok_injective eg
    obtain ⟨_, -, eg⟩ := inv_bind eg
    obtain ⟨u | u, -, eg⟩ := inv_bind eg <;> cases Result.ok_injective eg
    rw [toVec_bytes]; rfl
  obtain ⟨o, -, ⟨_, e, -⟩ | ⟨_, b, e, -, r, -⟩⟩ := m.generate x hs <;> cases Result.ok_injective (eg.symm.trans e)
  refine ⟨fit, fun pk => ⟨fun ref y ey => ?_, fun q info y v => ?_⟩⟩
  · obtain ⟨key, x⟩ : ∃ key, keygen.validate cx pk.deref = .ok (.Ok key) := by
      rcases core_validate F pk.deref with ⟨e, x, -⟩ | ⟨key, -, x, -⟩
      swap; · exact ⟨key, x⟩
      by_cases l : ref.val.length = (num(digestBytes + 1)#usize).val
      · rw [plain_ok.validate _ _ ref (.make _ ref.val l) (Array.make_val ..), a2.validate, show keygen.validate cx _ = _ from x] at ey
        simp [Api.via] at ey
      · cases Result.ok_injective ((plain_ok.badRef _ _ ref l).1.symm.trans ey)
    have l := a1.validate _ key x
    obtain ⟨o, -, -, eo, -⟩ := R.shortAgrees _ _ x
    refine ⟨by simpa [alloc.vec.Vec.deref] using l.2, o, ?_, (sh.shorten _ _ eo).trans_le h3⟩
    rw [plain_ok.shorten, a2.shorten, if_pos l,
      show keygen.shorten cx _ = _ from eo, via_ok]; rfl
  · replace v := (a3.blindEvaluate sk q info r.server).symm.trans v
    obtain ⟨t, key, ch, e1, e2⟩ := r.server
    obtain ⟨u | u, eu, v⟩ := inv_bind v <;> cases Result.ok_injective v
    exact a1.request t key info q _ e1 (by obtain rfl : sk = _ := e2; exact eu)
end

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} {D : Data C (proofs C.hashes c p)} {id : U8} {k : Kind}

theorem coupled_both {α β} {r : α → β → Prop} {p p'} (c : Coupled r p p') {b} (h : b ∈ p'.support) :
    ∃ a ∈ p.support, r a b := by
  obtain ⟨j, rfl, rfl, g⟩ := c
  obtain ⟨x, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨x, m, rfl⟩, g x m⟩

/-- The chooser of the honest game: it repeats KeyGen to learn the reference. -/
noncomputable def chooser (D : Data C (proofs C.hashes c p)) (k : Kind) (scene : Bytes → Scene) (s _pk : Bytes) :
    Comp Bytes (RB Bytes Block) (Bytes × List Bytes) :=
  D.lazySpec.keyGen s >>= fun o => o.2.elim (Pure.pure ([], [])) fun x =>
    ((scene (D.spec.ref x.1)).ext, ·) <$> Comp.coin ((scene (D.spec.ref x.1)).inputs k (D.spec.ref x.1))

theorem small (a f : ℕ) (ha : 200 ≤ a) (hf : f ≤ 100) : (1 / 2 ^ a + 1 / 2 ^ (f + 1) + (2 ^ 41 + 128 : ℕ) * (2 ^ num(digestBits))⁻¹ +
    ((2 ^ 43 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 : ℝ≥0∞) + 1 / 2 ^ 200 ≤ 1 / 2 ^ f := by
  have p : ∀ n : ℕ, f + 4 ≤ n → (1 / 2 ^ n : ℝ≥0∞) ≤ 1 / 2 ^ (f + 4) := fun n h =>
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) h) _
  have q : ∀ (x : ℕ) (n : ℕ), x * 2 ^ 200 ≤ 2 ^ n → ((x : ℝ≥0∞) / 2 ^ n) ≤ 1 / 2 ^ (f + 4) := fun x n h =>
    le_trans (by
      rw [ENNReal.div_le_iff (by simp) (by simp), div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast h) (p 200 (by omega))
  have h1 := p a (by omega)
  have h2 := q (2 ^ 41 + 128) num(digestBits) (by decide +kernel)
  have h3 := q ((2 ^ 43) ^ 2) num(digestBits - 6) (by decide +kernel)
  have h4 := p 231 (by omega)
  rw [div_eq_mul_inv] at h2
  rw [Nat.cast_pow] at h3
  have two : ∀ n : ℕ, (1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) : ℝ≥0∞) = 1 / 2 ^ n := fun n => by
    rw [pow_succ, ENNReal.div_add_div_same, one_add_one_eq_two]
    simpa using ENNReal.mul_div_mul_right 1 (2 ^ n) (c := 2) (by simp) (by simp)
  have h5 : (1 / 2 ^ 200 : ℝ≥0∞) ≤ 1 / 2 ^ (f + 2) := ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by omega)) _
  calc _ ≤ (1 : ℝ≥0∞) / 2 ^ (f + 4) + 1 / 2 ^ (f + 1) + 1 / 2 ^ (f + 4) + 1 / 2 ^ (f + 4) + 1 / 2 ^ (f + 4) + 1 / 2 ^ (f + 2) := by
        gcongr
    _ = (1 / 2 ^ (f + 4) + 1 / 2 ^ (f + 4)) + (1 / 2 ^ (f + 4) + 1 / 2 ^ (f + 4)) + 1 / 2 ^ (f + 2) + 1 / 2 ^ (f + 1) := by ring
    _ = _ := by rw [two (f + 3), two (f + 2), two (f + 1), two f]

theorem clash_le {k : Kind} (h : k ∈ kinds) : clash k ≤ 1 / 2 ^ 200 := by
  have up := (kinds_bounds k h).2.2.1
  rw [clash, ENNReal.div_le_iff (by simp) (by simp), div_eq_mul_inv, one_mul, mul_comm _ (2 ^ 256 : ℝ≥0∞), ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have : k.outputs * k.outputs * 2 ^ 200 ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul up up)).trans (by decide +kernel)
  exact_mod_cast this

/-- What the proof uses of a suite. -/
structure Fit (D : Data C (proofs C.hashes c p)) (id : U8) (k : Kind) : Prop where
  lz : ∀ O s, (D.lazySpec.keyGen s).eval O = (D.spec.keyGen s).eval O
  ho : ∀ O h, @Holds O h id D.spec
  ke : ∀ O h, @Keeps O h id D.spec k
  rf : CodeRefines id D.spec
  co : ∀ O, D.spec.Verifies O
  mt : Tok.Matches k D.spec
  cd : k.value % 256 = id.val

/-- Under each hash function, visits fail only if an honest run of the API fails or two inputs clash. -/
theorem trial_le (fit : Fit D id k) (twice) {how : Restart} {scene} (hl : how.last = [])
    (ag : ∀ O ref, Entry.WF ⟨k.value, ref, 0, 1⟩ → letI := Hashing.oracle O; Visit.Agree (scene ref) k ref) (O) :
    (letI := Hashing.oracle O; trial D id k twice how scene false) ≤
      ((code id twice D.spec O).honest (Final.Allowed k.outputs k.tagged) (chooser D k scene)).eval O false + clash k := by
  obtain ⟨lz, ho, ke, rf, co, mt, cd⟩ := fit
  let _ := Hashing.oracle O
  obtain ⟨τ⟩ := rf twice O
  obtain ⟨σ, g⟩ := ho O _ twice O
  simp only [trial, Scheme.honest, eval_bind, eval_coin]
  refine bind_le_add fun s hs => bind_le_add ?_
  rintro ⟨l, _ | ⟨sk, b⟩⟩ hk
  · exact le_add_right (le_false (by simp))
  obtain ⟨g1, ek, g2, g3⟩ := g s l sk b hk
  obtain ⟨fit, sz⟩ := ke O _ twice O s hs l sk b hk
  obtain ⟨pk, hp⟩ := Option.isSome_iff_exists.1 fit
  have pb : Cl.vV pk = b := by
    rw [toVec] at hp; split at hp <;> cases hp
    simp [bytesV, Function.comp_def]
  obtain ⟨st, h0, op⟩ := open_empty (scene (((apiCalls id twice).scheme D.spec).ref sk)).later hl
  simp only [Option.elim, hp, g2, h0]
  rw [chooser, eval_bind, eval_bind, lz]
  erw [PMF.bind_bind]
  refine le_bind_add fun o ho => ?_
  obtain ⟨u, hu', hu⟩ := coupled_both (τ.keyGen s hs) (b := Prod.map noAttempt _root_.id o) (by
    rw [show ((D.spec.mapLeak noAttempt).keyGen s).eval O = _ from eval_map ..]
    exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)
  obtain rfl : u = (l, some (sk, b)) := by
    exact ((PMF.mem_support_pure_iff _ _).1 hu').trans ((PMF.mem_support_pure_iff _ _).1 hk).symm
  obtain ⟨l', o⟩ := o
  obtain ⟨-, hu⟩ := hu
  obtain ⟨⟨b', _⟩, rfl, r, rfl⟩ : ∃ y, o = some y ∧ τ.sk sk y.1 ∧ b = y.2 := by
    cases hu; exact ⟨_, rfl, ‹_›⟩
  have rf : ((apiCalls id twice).scheme D.spec).ref sk = D.spec.ref b' := (τ.names _ _ r).2
  have vf : Tests ((apiCalls id twice).scheme D.spec) O sk := fun t x y => by
    refine (congrArg (PMF.map _) (τ.verify _ _ t x y r)).trans (Eq.trans ?_ (congrArg (PMF.map _) (τ.evaluate _ _ t x r)).symm)
    simp only [eval_map, PMF.map_comp]
    exact co O b' t x y
  have a := ag O _ (mt.entry b' 0 1 (by simp) (by simp))
  rw [← rf] at a
  have kv : (scene (((apiCalls id twice).scheme D.spec).ref sk)).cfg.kind.value.val = k.value := congrArg Kind.value a.client.2
  refine (visit_le σ σ a g1 g3 vf (sz pk)
    (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, kv]; exact cd)) op).trans (add_le_add ?_ le_rfl)
  simp only [Option.elim, eval_map, eval_coin, PMF.bind_map, ← rf, pb]
  refine bind_le_bind fun xs hx => ?_
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  refine le_of_eq (congrArg (fun c => Comp.eval O c false) (if_pos ?_).symm)
  have tg : (scene (((apiCalls id twice).scheme D.spec).ref sk)).site.kind.tagged = k.tagged := congrArg Kind.tagged a.site.2.1
  refine ⟨?_, fun t => by simp [Scene.ext, tg, t], by simp, ?_⟩
  · cases t : k.tagged
    · simp [Scene.ext, tg, t]
    · obtain ⟨_, e, w⟩ := WP.spec_imp_exists (Cl.config_ok_spec _)
      obtain ⟨y, y1, -, y3⟩ := a.cell
      have := ((w (Result.ok_injective (e.symm.trans a.client.1))).cells.2 _
        (List.mem_map_of_mem (f := Cl.cellV) (List.mem_of_getElem? y1))).2
      replace this := (if_pos ((congrArg Kind.tagged a.client.2).trans t)).mp this
      exact ((congrArg List.length y3).symm.trans_le this.length.2).trans_lt (by norm_num)
  · simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    simp only [Token.input, List.length_append, length_be, length_sha256, List.length_take]; omega

theorem chooser_cost (cost : ∀ s, (D.lazySpec.keyGen s).QBound (2 ^ 41)) (scene s pk) : (chooser D k scene s pk).QBound (2 ^ 41) :=
  (cost s).bind (m := 0) fun o => by
    rcases o with ⟨_, _ | x⟩
    · exact .pure ..
    · exact (Cost.coin ..).map _

theorem visits {ε ε'} (fit : Fit D id k) (cost : ∀ s, (D.lazySpec.keyGen s).QBound (2 ^ 41))
    (live : ∀ twice A, (∀ s pk, (A s pk).QBound (2 ^ 41)) →
      ∫⁻ O, ((code id twice D.spec O).honest (Final.Allowed k.outputs k.tagged) A).eval O false ∂randomFn (RB Bytes Block) ≤ ε')
    (sum : ε' + 1 / 2 ^ 200 ≤ ε) : Visits D id k ε := by
  intro twice how scene hl ag
  have lv := live twice (chooser D k scene) (chooser_cost cost scene)
  let _ : ∀ q, MeasurableSpace (RB Bytes Block q) := fun _ => ⊤
  have : IsProbabilityMeasure (randomFn (RB Bytes Block)) := inferInstanceAs (IsProbabilityMeasure (fnLaw (unif _)))
  refine le_trans ?_ ((add_le_add lv (clash_le fit.mt.kind)).trans sum)
  conv_rhs => rw [← mul_one (clash k), ← measure_univ (μ := randomFn (RB Bytes Block)), ← lintegral_const,
    ← lintegral_add_right _ measurable_const]
  exact lintegral_mono (trial_le fit twice hl ag)

set_option maxRecDepth 8000
open Suites

protected theorem _root_.Sylvanite.SuiteId.kind_eq (s : SuiteId) (hv : s.verifiable) : s.P.nMain = s.kind.outputs ∧ s.tagged = s.kind.tagged := by
  cases s <;> first | exact absurd hv (by decide) | exact ⟨rfl, rfl⟩

protected theorem _root_.Sylvanite.SuiteId.visitFit (s : SuiteId) (hv : s.verifiable) (m : Tok.Matches s.kind s.D.spec) : Fit s.D s.rust.id s.kind :=
  .mk (fun O s' => ((s.clientLaws.reads' O).keyGen s').trans ((s.clientLaws.reads O).keyGen s').symm)
    (fun O h => by exact @SuiteId.holds O h s hv s.D.Good)
    (fun O h => (show plainKind s.rust = s.kind by cases s <;> first | exact absurd hv (by decide) | decide +kernel) ▸ @keeps_of O h _ _ _ _ _ _ _ _ _ _ _ (@SuiteId.verified O h s) (@SuiteId.api O h s)
      (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) s.D.Good)
    ((s.codeRefines hv) _) (fun O => s.setting.scheme_verifies O) m
    (by cases s <;> first | exact absurd hv (by decide) | decide +kernel)

/-- The two terms of `trial_le` sum to the bound. -/
protected theorem _root_.Sylvanite.SuiteId.visitTerms (s : SuiteId) (hv : s.verifiable) : ∃ ε', ε' + 1 / 2 ^ 200 ≤ 1 / 2 ^ (s.blindBits - 1) ∧
    ∀ twice A, (∀ s' pk, (A s' pk).QBound (2 ^ 41)) → ∫⁻ O, ((code s.rust.id twice s.D.spec O).honest
      (Final.Allowed s.kind.outputs s.kind.tagged) A).eval O false ∂randomFn (RB Bytes Block) ≤ ε' :=
  ⟨_, by
      have := small s.runBits (s.blindBits - 1) (by cases s <;> decide) (by cases s <;> decide)
      rwa [show s.blindBits - 1 + 1 = s.blindBits by cases s <;> rfl] at this,
    fun tw _ h => (s.kind_eq hv).1 ▸ (s.kind_eq hv).2 ▸ s.api_honest hv tw h (T := 2 ^ 43) (by norm_num)⟩

protected theorem _root_.Sylvanite.SuiteId.visits (s : SuiteId) (hv : s.verifiable) (m : Tok.Matches s.kind s.D.spec) : Visits s.D s.rust.id s.kind (1 / 2 ^ (s.blindBits - 1)) :=
  have ⟨_, sum, live⟩ := s.visitTerms hv
  visits (s.visitFit hv m) (s.lazy_costs _).keyGen live sum

end Sylvanite.Impl.Tok.Visit
