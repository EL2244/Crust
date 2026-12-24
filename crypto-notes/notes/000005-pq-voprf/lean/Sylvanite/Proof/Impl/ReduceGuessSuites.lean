import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceGuessSim
import Sylvanite.Proof.Impl.Final.Suites
import Sylvanite.Proof.Impl.Api
/-! The hypotheses on the API and the servers hold in each suite. -/
open Aeneas Aeneas.Std sylvanite_core Function

namespace Sylvanite.Impl.Guess
open Final Bridge Code Cost Hash Nizk Consts Suites Scheme Seeding

/-- What `omu_le_guess` needs of a scheme. -/
def Prepared (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop :=
  Nonempty (Ground id S.fresh) ∧ TidyServers S.fresh

theorem tidy_of {q : Srv} {r} (h : (Reply.of q r).outs = none) (h1 : ∀ x ∈ (Reply.of q r).leak, x = 0)
    (h2 : (Reply.of q r).leak.length ≤ 1) (h3 : ∀ x ∈ (Reply.of q r).a, x.length ≤ 2 ^ 24)
    (h4 : ∀ x ∈ (Reply.of q r).b, x.length ≤ 2 ^ 24) : Tidy q r := by
  refine ⟨fun x hx => by rw [h1 x hx]; norm_num, clip_eq (by simp [Reply.enc, h]) ?_⟩
  generalize Reply.of q r = y at *
  obtain ⟨l, a, b, o, k⟩ := y
  cases h
  simp only [Reply.enc, Option.getD_none, List.forall_mem_cons, List.length_map]
  refine ⟨h2.trans (by norm_num), by simp, ?_, ?_, by simp⟩
  · cases a; exacts [by simp, h3 _ rfl]
  · cases b; exacts [by simp, h4 _ rfl]

theorem mem_map_eval {α γ} {c : Comp Bytes (RB Bytes Block) α} {f : α → γ} {H o}
    (h : o ∈ ((f <$> c).eval H).support) : ∃ a ∈ (c.eval H).support, f a = o := by
  rwa [Comp.eval_map, PMF.mem_support_map_iff] at h

theorem of_pure {α} {a b : α} (h : a ∈ (PMF.pure b).support) : a = b := by simpa using h

def Neat (S : Scheme Bytes (RB Bytes Block) ℕ) (H : Bytes → Block) (k : S.SK × Bytes) : Prop :=
  k.2.length ≤ 2 ^ 24 ∧ (S.ref k.1).length ≤ 2 ^ 24 ∧ (S.secret k.1).length ≤ 2 ^ 24 ∧
    Val H (S.upkeep k.1) (0, some k.2)

theorem tidy {S : Scheme Bytes (RB Bytes Block) ℕ} (hS : S.Fresh)
    (gen : ∀ H, ∀ s ∈ S.seed.support, ∃ o, Val H (S.keyGen s) (0, o) ∧ ∀ k ∈ o, Neat S H k)
    (ev : ∀ H b t r, ∀ y ∈ ((S.blindEval b t r).eval H).support, y.1 = 0 ∧ ∀ z ∈ y.2, z.length ≤ 2 ^ 24)
    (vf : ∀ H b t x y, ∀ z ∈ ((S.verify b t x y).eval H).support, z.1 = 0) :
    TidyServers S := fun H => by
  refine ⟨fun t => ∀ k, some k ∈ t.keys → Neat S H k, by simp, fun g t ht o ho => ?_⟩
  have onk : ∀ {γ} {i} {d : γ} {c o}, o ∈ ((S.onKey t i d c).eval H).support → o.2 = t ∧
      (o.1 = d ∨ ∃ k, Neat S H k ∧ o.1 ∈ ((c k.1 k.2).eval H).support) := by
    intro γ i d c o ho
    unfold onKey at ho
    split at ho
    · obtain ⟨x, hx, rfl⟩ := mem_map_eval ho
      exact ⟨rfl, .inr ⟨_, ht _ (List.mem_of_getElem? ‹_›), hx⟩⟩
    · cases of_pure ho; exact ⟨rfl, .inl rfl⟩
  obtain ⟨r, s⟩ := o
  cases g <;> simp only [servers] at ho
  case key src =>
    rw [Comp.eval_bind] at ho
    obtain ⟨⟨seed, s'⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    have e : s'.keys = t.keys ∧ ∀ x ∈ seed, x ∈ S.seed.support := by
      rcases src with _ | ⟨j, l⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := mem_map_eval h1
        exact ⟨rfl, by rintro _ ⟨⟩; rwa [Comp.eval_coin] at hx⟩
      · simp only [newSeed, hS _ _] at h1
        split at h1
        · cases of_pure h1; exact ⟨rfl, nofun⟩
        · obtain ⟨_, -, h1⟩ := (PMF.mem_support_bind_iff _ _ _).1 h1
          obtain ⟨x, hx, h1⟩ := (PMF.mem_support_bind_iff _ _ _).1 h1
          cases of_pure h1
          exact ⟨rfl, by rintro _ ⟨⟩; exact hx⟩
    rcases seed with _ | seed
    · cases of_pure h2
      exact ⟨fun _ => tidy_of rfl (by simp [Reply.of]) (by simp [Reply.of]) (by simp [Reply.of])
        (by simp [Reply.of]), fun k hk => ht k (by simpa [e.1] using hk)⟩
    · obtain ⟨k, v, hk⟩ := gen H seed (e.2 _ rfl)
      dsimp only at h2
      rw [Comp.eval_bind, v, PMF.pure_bind] at h2
      cases of_pure h2
      refine ⟨fun _ => tidy_of rfl (by simp [Reply.of]) (by simp [Reply.of]) ?_ ?_, fun x hx => ?_⟩
      · rcases k with _ | k; exacts [by simp [Reply.of], by rintro _ ⟨⟩; exact (hk k rfl).1]
      · rcases k with _ | k; exacts [by simp [Reply.of], by rintro _ ⟨⟩; exact (hk k rfl).2.1]
      · rcases List.mem_append.1 hx with h | h
        exacts [ht x (e.1 ▸ h), hk x (List.mem_singleton.1 h).symm]
  case start =>
    rw [Comp.eval_bind] at ho
    obtain ⟨x, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    cases of_pure h2
    exact ⟨by simp [Keyed], (onk h1).1 ▸ ht⟩
  case finish =>
    refine ⟨by simp [Keyed], ?_⟩
    split at ho
    · obtain ⟨x, -, ⟨⟩⟩ := mem_map_eval ho; exact ht
    · cases of_pure ho; exact ht
  case value => exact ⟨by simp [Keyed], (onk ho).1 ▸ ht⟩
  case session => exact ⟨by simp [Keyed], (onk ho).1 ▸ ht⟩
  all_goals
    obtain ⟨rfl, rfl | ⟨k, hk, hx⟩⟩ := onk ho <;> refine ⟨fun _ => ?_, ht⟩
    · exact tidy_of rfl (by simp [Reply.of]) (by simp [Reply.of]) (by simp [Reply.of]) (by simp [Reply.of])
  · cases of_pure hx
    exact tidy_of rfl (by simp [Reply.of]) (by simp [Reply.of]) (by rintro _ ⟨⟩; exact hk.2.2.1)
      (by simp [Reply.of])
  · obtain ⟨y, hy, rfl⟩ := mem_map_eval hx
    rw [hk.2.2.2] at hy
    cases of_pure hy
    exact tidy_of rfl (by simp [Reply.of]) le_rfl (by rintro _ ⟨⟩; exact hk.1) (by simp [Reply.of])
  · obtain ⟨y, hy, rfl⟩ := mem_map_eval hx
    have := ev _ _ _ _ y hy
    exact tidy_of rfl (by simp [Reply.of, this.1]) le_rfl this.2 (by simp [Reply.of])
  · obtain ⟨y, hy, rfl⟩ := mem_map_eval hx
    exact tidy_of rfl (by simp [Reply.of, vf _ _ _ _ _ y hy]) le_rfl (by simp [Reply.of]) (by simp [Reply.of])

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec}
  {Good : P.PkWit → Prop} {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R}

theorem spec_ev (resp : ∀ a, (W.resp a).length ≤ 2 ^ 24) (H b t r) :
    ∀ y ∈ (((spec W Good β).blindEval b t r).eval H).support, y.1 = 0 ∧ ∀ z ∈ y.2, z.length ≤ 2 ^ 24 := by
  intro y hy
  simp only [spec, scheme, Scheme.lower, Final.typed, attempts, wEvaluate] at hy
  split at hy
  · simp only [liftR, Comp.subst_map, Functor.map_map] at hy
    obtain ⟨_ | z, -, rfl⟩ := mem_map_eval hy
    exacts [⟨rfl, nofun⟩, ⟨rfl, by rintro _ ⟨⟩; exact resp z⟩]
  · cases of_pure hy; exact ⟨rfl, nofun⟩

theorem spec_vf (H b t x y) : ∀ z ∈ (((spec W Good β).verify b t x y).eval H).support, z.1 = 0 := by
  intro z hz
  simp only [spec, scheme, Scheme.lower, Final.typed, attempts, liftR, Comp.subst_map] at hz
  obtain ⟨z, -, rfl⟩ := mem_map_eval hz
  rfl

/-- What the code shows about the specification under one function. -/
def Shown (id : U8) (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
    (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {𝒪} [Hashing 𝒪] : Prop :=
  Nonempty (Own id (spec W Good β).fresh) ∧ Keeps id ∧ (∀ a, (W.resp a).length ≤ 2 ^ 24) ∧
    ∀ d, ∃ o, Val hashFn ((spec W Good β).keyGen (encD d)) (0, o) ∧
      ∀ x ∈ o, Neat (spec W Good β).fresh hashFn x

theorem prepared_of_shown {id} (F : ∀ O, @Shown _ _ _ id W Good β O (Hashing.oracle O))
    (T : ∀ O, @Api.Total O (Hashing.oracle O) id) : Prepared id (spec W Good β) := by
  refine ⟨⟨⟨fun O => (F O).1.some, fresh_fresh _, T, fun O => (F O).2.1, rfl, fun O s b pk e => ?_⟩⟩,
    tidy (fresh_fresh _) (fun O s hs => ?_) (spec_ev (F fun _ => 0).2.2.1) spec_vf⟩
  · have hs : ∃ d, encD d = s := by
      by_contra c
      have : Val O ((spec W Good β).keyGen s) (0, none) := by
        simp only [spec, scheme, Scheme.lower, Final.typed, partialInv_none.2 c]; rfl
      cases of_pure ((this.symm.trans e) ▸ (by simp : (0, none) ∈ (PMF.pure (0, none)).support))
    obtain ⟨d, rfl⟩ := hs
    obtain ⟨o, v, ho⟩ := (F O).2.2.2 d
    cases of_pure ((Eq.trans v.symm e) ▸ (by simp : (0, o) ∈ (PMF.pure (0, o)).support))
    exact (ho _ rfl).2.2.2
  · obtain ⟨d, rfl⟩ := mem_uniformDigest.1 hs
    exact (F O).2.2.2 d

theorem shown_of {𝒪 : List Byte → Block} [Hashing 𝒪] {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (v : Verified s C h f) (a : Api.Refines s n) (h1 : n.maxPk < 2 ^ 20) (h2 : n.maxReq < 2 ^ 20) (Good) :
    Shown s.id (C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words) Good
      (bridge h (proofBytes h f)) := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  obtain ⟨cx', e', hs, a1, sh, a2, a3, a4⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  rw [← L.codec_env, ← hs]
  have F : Facts L.env _ n :=
    ⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩
  refine ⟨⟨.fresh (api_meets F false)⟩, fun sk s e => ?_, fun a => ?_, fun d => ?_⟩
  · rw [a3.load] at e
    obtain ⟨key | x, e', -⟩ := WP.spec_imp_exists (F.refines.loadSk sk.deref) <;> erw [e'] at e
    · rw [via_ok] at e; cases Api.good_inj e; rw [a3.toBytes]; exact congrArg _ (Api.slice_deref sk)
    · rw [via_err] at e; exact (Api.bad_ne e).elim
  · have := L.env.wf.num.small
    show (_ ++ _ : Bytes).length ≤ _
    rw [List.length_append, Params.length_encFs]
    have e : ((a.hc.map fun d => encD d).getD []).length ≤ num(digestBytes) := by
      cases a.hc
      · exact Nat.zero_le _
      · exact (length_encD _).le
    erw [show L.env.S.P.nMain = L.env.P.nMain from rfl]; omega
  · have R := F.refines.generate (toWords d)
    rw [digestV_toWords] at R
    rcases cases_of R with ⟨e, h, v⟩ | ⟨x, ⟨a, sk⟩, h, v, -, hpk, hsk⟩
    · exact ⟨_, spec_keyGen (F.hash ▸ v), fun _ x => by cases x⟩
    · refine ⟨_, spec_keyGen (F.hash ▸ v), ?_⟩
      rintro _ ⟨⟩
      have l := (sh.generate _ x.1 x.2 h).2.1
      have hpk' : bytesV x.1.val = L.env.codec.pk (sk.pk, sk.π) := hpk
      have := fun d => Sylvanite.length_encD d
      refine ⟨?_, ?_, ?_, val_lower rfl⟩
      · dsimp only
        erw [← hpk']; simp only [bytesV, List.length_map]; scalar_tac
      · show (kref _ _).length ≤ _
        erw [kref, List.length_cons, this]; norm_num
      · show (Consts.encSk ..).length ≤ _
        simp only [Consts.encSk, Consts.header, List.length_append, List.length_cons]
        erw [this]; norm_num

protected theorem _root_.Sylvanite.SuiteId.prepared (s : SuiteId) (Good) : Prepared s.rust.id (spec s.codec Good s.bridge) :=
  prepared_of_shown (fun O => letI := Hashing.oracle O; shown_of s.verified s.api
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) Good) fun O => letI := Hashing.oracle O; s.api_noPanic

end Sylvanite.Impl.Guess
