import Sylvanite.Spec.Suite
import Sylvanite.Spec.Lemmas.Math.Final.Kdf
import Sylvanite.Proof.Math.Final.KdfOracle
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Final.TransferVia
/-! Derived seeds are as good as fresh ones. -/
open ENNReal
namespace Sylvanite.Final
open Model Bridge Privacy
open Sylvanite.Comp hiding pure

namespace Scheme
section
variable {Q : Type} {R : Q → Type} {Leak α : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- Adversaries that ask for seeds only. -/
abbrev SeedAdv (M : Model Q R) := M.Adv (Option (ℕ × Bytes)) fun _ => Option Bytes

noncomputable def seeds (A : SeedAdv M α) : PMF α := M.run (Prod.fst <$> serve S.newSeed A {})

/-- Requests for derived seeds. -/
def wDerived (src : Option (ℕ × Bytes)) : ℕ := if src.isSome then 1 else 0

/-- The rest of a call of `key`. -/
def withSeed (seed : Option Bytes) (s : S.Servers) :
    Comp Q R ((List Leak × Option (Bytes × Bytes)) × S.Servers) := do
  let some seed := seed | pure (([], none), { s with keys := s.keys ++ [none] })
  let (l, k) ← S.keyGen seed
  pure (([l], k.map fun k => (k.2, S.ref k.1)), { s with keys := s.keys ++ [k] })

/-- The servers, with seeds from the game. -/
noncomputable def viaSeed : ∀ q : Srv, S.Servers → SeedAdv M (q.Ans Leak × S.Servers)
  | .key src, s => call (RG := fun _ => Option Bytes) src >>= fun o => alone (hon (S.withSeed o s))
  | q, s => alone (hon (S.servers q s))

def reseat (t s : S.Servers) : S.Servers := { s with labels := t.labels, masters := t.masters }

theorem onKey_reseat {β} (t s : S.Servers) (i d) (c : S.SK → Bytes → Comp Q R β) :
    S.onKey (S.reseat t s) i d c = Prod.map id (S.reseat t) <$> S.onKey s i d c := by
  unfold onKey reseat; dsimp only; split
  · simp
  · rfl

theorem servers_reseat (t s : S.Servers) (q : Srv) (h : q.wKey = 0) :
    S.servers q (S.reseat t s) = Prod.map id (S.reseat t) <$> S.servers q s := by
  cases q with
  | key => cases h
  | start i t' xs => simp only [servers, onKey_reseat]; simp [reseat]; rfl
  | finish j r =>
    simp only [servers, reseat]; split
    · simp; rfl
    · rfl
  | _ => simp only [servers, onKey_reseat]

theorem withSeed_reseat (t s : S.Servers) (o) :
    S.withSeed o (S.reseat t s) = Prod.map id (S.reseat t) <$> S.withSeed o s := by
  cases o
  · rfl
  · simp [withSeed, reseat]; rfl

theorem newSeed_reseat (t s : S.Servers) (src) :
    S.newSeed src (S.reseat t s) = Prod.map id (S.reseat · s) <$> S.newSeed src t := by
  rcases src with _ | ⟨j, l⟩
  · simp [newSeed]
  · by_cases h : (j, l) ∈ t.labels
    · simp only [newSeed, reseat, h]; rfl
    · simp [newSeed, reseat, h]; rfl

theorem real_eq_seeds (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.real A = S.seeds (Prod.fst <$> wrap S.viaSeed A {}) := by
  rw [real, seeds, serve_map, serve_wrap, serve_eq_drive]
  refine close_zero ?_
  simp only [Functor.map_map, run_map']
  refine Lift.close (Φ := fun a b => a.1 = b.1) (run_lift_of fun t => ?_) fun _ _ h => h
  refine Lift.mono (drive_lift (s' := ({}, {}))
    (fun s (x : S.Servers × S.Servers) => s = S.reseat x.2 x.1) ?_ A rfl t) (fun _ _ h => h.1) le_rfl
  clear t
  rintro q _ ⟨s, t⟩ m rfl
  have key : ∀ (c : Comp Q R (q.Ans Leak × S.Servers × S.Servers)),
      Lift (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = S.reseat o'.1.2.2 o'.1.2.1 ∧ o.2 = o'.2) 0
      ((hon ((fun o => (o.1, S.reseat o.2.2 o.2.1)) <$> c) : M.Prog _).run M.step m)
      ((hon c : M.Prog _).run M.step m) := fun c => by
    rw [hon_map, run_map]
    exact Lift.map_left (Lift.refl _ fun _ _ => ⟨rfl, rfl, rfl⟩)
  by_cases hq : q.wKey = 0
  · convert key ((fun o => (o.1, o.2, t)) <$> S.servers q s) using 3
    · rw [servers_reseat _ _ _ _ hq, Functor.map_map]; rfl
    · cases q <;> cases hq
      all_goals simp [through, viaSeed]
  · obtain ⟨src, rfl⟩ : ∃ src, q = .key src := by cases q <;> first | exact ⟨_, rfl⟩ | exact (hq rfl).elim
    convert key (S.newSeed src t >>= fun o => (fun r => (r.1, r.2, o.2)) <$> S.withSeed o.1 s) using 3
    · show S.newSeed src _ >>= (fun o => S.withSeed o.1 o.2) = _
      simp [newSeed_reseat, withSeed_reseat]; rfl
    · simp [through, viaSeed]

theorem fresh_viaSeed : S.fresh.viaSeed (M := M) = S.viaSeed := by
  have k : ∀ {β} (s : S.Servers) i (d : β) c, S.fresh.onKey s i d c = S.onKey s i d c := by
    intro β s i d c
    unfold onKey
    rcases e : (show List (Option (S.SK × Bytes)) from s.keys)[i]? with _ | _ | _ <;>
      erw [e] <;> rfl
  have r : S.fresh.request = S.request := by
    funext sk pk t xs
    exact congrArg _ (funext fun ⟨_, o⟩ => by cases o <;> rfl)
  have z : S.fresh.session = S.session := by
    funext sk pk t xs
    unfold session; rw [r]
    refine congrArg _ (funext fun x => ?_)
    rcases x with ⟨_, _ | ⟨_, _⟩⟩
    · rfl
    · refine congrArg (S.blindEval sk t _ >>= ·) (funext fun x => ?_)
      rcases x with ⟨_, _ | _⟩ <;> rfl
  funext q s
  cases q <;> simp only [viaSeed, servers, r, z] <;> try first | rfl | (erw [k]; rfl)
  rename_i j _
  rcases e : (show List (Option S.St) from s.sessions)[j]? with _ | _ | _ <;> erw [e] <;> rfl

theorem calls_viaSeed {A : M.Adv Srv (Srv.Ans Leak) α} {u} (h : Calls A Srv.wKey u) :
    Calls (Prod.fst <$> wrap S.viaSeed A {}) wDerived u := by
  refine (Calls.wrap (fun q s => ?_) h _).map _
  cases q <;> first | exact Calls.alone .. | skip
  exact ((Calls.call _ _).bind fun _ => Calls.alone ..).mono (by unfold wDerived; split <;> simp [Srv.wKey])

/-- The calls of the servers other than `derive`, and the clients' `validate`, `blind` and `finalize`, ask no
query that `w` weighs. -/
structure Quiet (w : Q → ℕ) : Prop where
  keyGen : ∀ s, (S.keyGen s).Cost w 0
  upkeep : ∀ k, (S.upkeep k).Cost w 0
  blindEval : ∀ k t r, (S.blindEval k t r).Cost w 0
  evaluate : ∀ k t x, (S.evaluate k t x).Cost w 0
  verify : ∀ k t x y, (S.verify k t x y).Cost w 0
  validate : ∀ pk r, (S.validate pk r).Cost w 0
  blind : ∀ k t xs, (S.blind k t xs).Cost w 0
  finalize : ∀ st r, (S.finalize st r).Cost w 0

variable {S} in
theorem Quiet.servers {w : Q → ℕ} (h : S.Quiet w) (q : Srv) (hq : q.wKey = 0) (s) :
    (S.servers q s).Cost w 0 := by
  have b : ∀ {β γ} {c : Comp Q R β} {f : β → Comp Q R γ}, c.Cost w 0 → (∀ a, (f a).Cost w 0) →
    (c >>= f).Cost w 0 := fun h hf => Cost.bind h hf
  have k : ∀ {β} i (d : β) c, (∀ a b, (c a b).Cost w 0) → (S.onKey s i d c).Cost w 0 := by
    intro β i d c hc; unfold onKey; split
    exacts [(hc ..).map _, .pure ..]
  have r : ∀ sk pk t xs, (S.request sk pk t xs).Cost w 0 := fun _ _ _ _ =>
    b (h.validate ..) fun ⟨_, o⟩ => by cases o; exacts [.pure .., (h.blind ..).map _]
  cases q <;> cases hq
  all_goals simp only [Scheme.servers]
  · exact k _ _ _ fun _ _ => .pure ..
  · exact k _ _ _ fun _ _ => (h.upkeep _).map _
  · exact k _ _ _ fun _ _ => (h.blindEval ..).map _
  · exact k _ _ _ fun _ _ => (h.evaluate ..).map _
  · exact k _ _ _ fun _ _ => (h.verify ..).map _
  · refine k _ _ _ fun _ _ => Cost.map (b (r ..) fun x => ?_) _
    rcases x with ⟨_, _ | ⟨_, _⟩⟩
    · exact .pure ..
    refine b (h.blindEval ..) fun x => ?_
    rcases x with ⟨_, _ | _⟩
    exacts [.pure .., b (h.finalize ..) fun _ => .pure ..]
  · exact b (k _ _ _ fun _ _ => r ..) fun _ => .pure ..
  · split
    exacts [(h.finalize ..).map _, .pure ..]

variable {S} in
theorem Quiet.viaSeed {w : Q → ℕ} {v : M.E → ℕ} (h : S.Quiet w) {A : M.Adv Srv (Srv.Ans Leak) α} {n}
    (hA : A.Cost (Sum.elim (Sum.elim v w) fun _ => 0) n) :
    (Prod.fst <$> wrap S.viaSeed A {}).Cost (Sum.elim (Sum.elim v w) fun _ => 0) n := by
  have up : ∀ {β} {c : Comp Q R β}, c.Cost w 0 → (alone (hon c) : SeedAdv M β).Cost
      (Sum.elim (Sum.elim v w) fun _ => 0) 0 := fun hc =>
    Cost.liftL (Cost.liftR (R := M.RE) hc)
  rw [wrap_eq]
  refine Cost.map (Cost.sim ?_ hA _) _
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · cases q <;> first | exact up (h.servers _ rfl _) | skip
    refine Cost.bind (n := 0) (m := 0) (Cost.ask ..) fun o => up ?_
    cases o
    exacts [.pure .., Cost.bind (m := 0) (h.keyGen _) fun _ => .pure ..]

theorem seeds_down {Q₀ R₀} {M : Model Q₀ R₀} (ι : ∀ q, Comp Q₀ R₀ (R q)) (B : SeedAdv (M.via ι) α) :
    (S.lower ι).seeds (downA ι B) = S.seeds B := by
  rw [seeds, seeds, ← run_down, down_map, down_serve]
  simp only [lower_newSeed]
end

section
variable {Q A Leak α : Type} [DecidableEq Q] [Fintype A] [Nonempty A] (S : Scheme Q (RB Q A) Leak)

noncomputable def toKdf : ∀ q : (Empty ⊕ Q) ⊕ Option (ℕ × Bytes), Comp (Q ⊕ ℕ × Bytes)
    (Kdf.KR Q A Bytes Bytes) (SumR (SumR Empty.elim (RB Q A)) (fun _ => Option Bytes) q)
  | .inl (.inl e) => e.elim
  | .inl (.inr b) => ask (R := Kdf.KR Q A Bytes Bytes) (.inl b)
  | .inr none => some <$> coin S.seed
  | .inr (some jl) => ask (R := Kdf.KR Q A Bytes Bytes) (.inr jl)

theorem seeds_eq (B : SeedAdv (rom Q (RB Q A)) α) : S.seeds B =
    ((B.subst S.toKdf).run (Kdf.oracle S.master S.derive) (([], []), [])).map Prod.fst := by
  rw [seeds, run_map', run_def, serve_eq_drive]
  refine ((congrArg _ (PMF.pure_bind ..)).trans ?_)
  erw [run_drive, PMF.map_comp, PMF.map_comp, run_subst]
  refine run_fst_eq (fun (s : S.Servers × _) t => t = ((s.1.labels, s.1.masters), s.2)) ?_ B rfl
  rintro ((e | b) | _ | ⟨j, l⟩) ⟨s, L⟩ _ rfl
  · exact e.elim
  · erw [run_ask]
    exact Lift.of_map (ro (unif (RB Q A)) b L) _ _ fun _ _ => ⟨rfl, rfl⟩
  · simp only [toKdf, exec, newSeed, hon_map, hon_coin, run_map, run_coin, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl⟩
  · erw [run_ask]
    simp only [exec, newSeed, Kdf.oracle, run_hon]
    split_ifs
    · simp only [pure_def, run_pure, PMF.pure_map]; exact Lift.pure ⟨rfl, rfl⟩
    · simp only [run_bind, run_coin, PMF.bind_map, PMF.map_bind, Function.comp_def, pure_def,
        run_pure, PMF.pure_map]
      refine Lift.bind_same _ fun a _ => ?_
      exact Lift.bind_same ((S.derive a.1 l).run (ro (unif (RB Q A))) L) fun o _ =>
        Lift.pure ⟨rfl, rfl⟩

/-- `n` bounds the hash queries of weight `w`, which counts those that `derive` may ask. -/
theorem seeds_close {din : Bytes → Bytes → Q} {f : A → Bytes} {ε : ℝ≥0∞} {w : Q → ℕ}
    (hd : S.derive = fun m l => f <$> ask (R := RB Q A) (din m l))
    (hs : S.seed = (PMF.uniformOfFintype A).map f) (hμ : ∀ m, S.master m ≤ ε)
    (hw : ∀ m l, 1 ≤ w (din m l))
    (inj : ∀ m ∈ S.master.support, ∀ m' ∈ S.master.support, ∀ l l',
      din m l = din m' l' → m = m' ∧ l = l')
    {B : SeedAdv (rom Q (RB Q A)) α} {n u : ℕ}
    (hn : B.Cost (Sum.elim (Sum.elim (fun _ => 0) w) fun _ => 0) n) (hu : Calls B wDerived u) :
    Close (((n + u) * u : ℕ) * ε) (S.seeds B) (S.fresh.seeds B) := by
  rw [seeds_eq, seeds_eq, hd]
  show Close _ _ (((B.subst S.toKdf).run (Kdf.oracle S.master fun _ _ => coin S.seed) _).map _)
  rw [hs]
  refine Kdf.close hμ hw inj f (Cost.subst ?_ hn) (Cost.subst ?_ hu) <;>
    rintro ((e | b) | _ | jl) <;>
    first | exact e.elim | exact Cost.ask .. | exact (Cost.coin ..).map _
end
end Scheme

/-! ### Sylvanite -/

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {Leak : Type}
  (Y : Parties C N Leak)

/-- Strings whose fifth byte is that of the KDF's prefix. -/
def wKdf (b : Bytes) : ℕ := if kindOf b = 0x61 then 1 else 0

theorem deriveIn_eq : ∃ r : ℕ → Bytes, ∀ m l, deriveIn C m l =
    Fips202.bytesOfLane 0x74696e61766c7953 ++ (r m.length ++ (m ++ l)) := by
  have e : "Sylvanite-v1-DeriveKey".toList.map (BitVec.ofNat 8 ·.toNat) = Fips202.bytesOfLane
      0x74696e61766c7953 ++ [101, 45, 118, 49, 45, 68, 101, 114, 105, 118, 101, 75, 101, 121] := by
    decide +kernel
  have k : ∀ a b c d e f : Bytes, a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ c ++ d ++ (e ++ f)) := by
    simp
  exact ⟨fun n => _ ++ _ ++ Hash.bytes [BitVec.ofNat 64 n], fun m l =>
    (congrArg (· ++ _ ++ _ ++ m ++ l) e).trans (k ..)⟩

theorem kindOf_deriveIn (m l) : kindOf (deriveIn C m l) = 0x61 := by
  obtain ⟨r, e⟩ := deriveIn_eq (C := C)
  rw [e, kindOf, Hash.wordAt_zero]
  decide +kernel

theorem deriveIn_inj {m m' l l' : Bytes} (h : m.length = m'.length)
    (e : deriveIn C m l = deriveIn C m' l') : m = m' ∧ l = l' := by
  obtain ⟨r, e'⟩ := deriveIn_eq (C := C)
  rw [e', e', h] at e
  exact List.append_inj (List.append_cancel_left (List.append_cancel_left e)) h

theorem unif_digest : (PMF.uniformOfFintype Block).map Hash.digest = PMF.uniformOfFintype Digest := by
  rw [← Sample.uniform_map_fst (α := Digest) (β := Fin num(17 - digestWords) → Word), ← Sample.uniform_map_equiv
    ((Equiv.funUnique Unit Block).symm.trans (blockSplit num(digestWords) num(17 - digestWords) rfl)), PMF.map_comp]
  rfl

namespace Setting

theorem wKdf_enc (h : T.KdfApart) (x) : wKdf (T.β.enc x) = 0 := by
  refine if_neg ?_
  rcases x with ⟨(q | q | q) | q, i⟩
  · have := Consts.kindOf_hEnc (w := T.E.w) N T.fits ⟨q, i⟩
    intro e; erw [e] at this; simp at this
  · exact h ⟨q, i⟩
  · have := (T.E.kpk ⟨q, i⟩).1
    intro e; erw [e] at this; simp at this
  · have := Consts.kindOf_xEnc (w := T.E.w) N T.fits ⟨q, i⟩
    intro e; erw [e] at this; simp at this

theorem cost_read (h : T.KdfApart) (q) : (T.β.read q).Cost wKdf 0 := by
  refine Cost.map ?_ _
  induction (Finset.univ.toList : List (T.β.I q)) with
  | nil => exact .pure ..
  | cons i is ih => exact Cost.query' (fun _ => ih.map _) (by rw [T.wKdf_enc h])

/-- String queries count one; typed queries count nothing. -/
abbrev wStr {G : Type} : (Empty ⊕ TQ C N) ⊕ G → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) fun _ => 0

theorem seeds_close (h : T.KdfApart) {α} {B : Scheme.SeedAdv T.model α} {n u}
    (hn : B.Cost wStr n) (hu : Calls B Scheme.wDerived u) :
    Close (((n + u) * u : ℕ) / 2 ^ num(digestBits)) ((typed T.W Y T.Good).seeds B)
      ((typed T.W Y T.Good).fresh.seeds B) := by
  rw [← Scheme.seeds_down, ← Scheme.seeds_down, div_eq_mul_inv]
  have hl : ∀ m ∈ uniformDigest.support, m.length = num(digestBytes) := fun m hm => by
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm; simp
  refine Scheme.seeds_close _ (din := deriveIn C) (f := fun r => encD (Hash.digest r)) (w := wKdf)
    rfl ?_ (fun m => ?_) (fun m l => by simp [wKdf, kindOf_deriveIn])
    (fun m hm m' hm' l l' => deriveIn_inj ((hl m hm).trans (hl m' hm').symm)) ?_ hu.downA
  · show uniformDigest = _
    rw [uniformDigest, ← unif_digest, PMF.map_comp]; rfl
  · rw [← PMF.toOuterMeasure_apply_singleton]
    refine (Pr_map _ encD (· = m)).le.trans ((Hidden.pr_unif_unique fun a b h h' =>
      encD_injective (h.trans h'.symm)).trans_eq ?_)
    rw [Nizk.KeyCfg.card_digest]
  · refine Cost.subst ?_ hn
    rintro ((e | b | q) | q)
    · exact e.elim
    · exact (Cost.ask ..).mono (by show wKdf b ≤ 1; unfold wKdf; split <;> decide)
    · refine Cost.liftL ?_
      rw [down, subst_ask]
      exact Cost.liftR (R := Empty.elim) (T.cost_read h q)
    · exact Cost.ask ..

theorem wStr_le {G α} {RG : G → Type} {A : T.model.Adv G RG α} {n} (h : Model.Hashes A n) :
    A.Cost wStr n := Cost.mono_weight (by
    rintro ((e | b | q) | q)
    exacts [e.elim, le_rfl, Nat.zero_le _, le_rfl]) h

theorem quiet : (typed T.W Y T.Good).Quiet (Sum.elim (fun _ => 1) fun _ => 0) := by
  have r : ∀ {α} (c : (C.seeding N).M α), (liftR c : Comp (TQ C N) (TR C N) α).Cost
    (Sum.elim (fun _ => 1) fun _ => 0) 0 := fun c => Cost.liftR (Cost.zero c)
  refine ⟨fun s => ?_, fun _ => (r _).map _, fun _ _ _ => r _, fun _ _ _ => (r _).map _,
    fun _ _ _ _ => r _, fun _ _ => (r _).map _,
    fun _ _ _ => Cost.bind (n := 0) (m := 0) (.coin ..) fun _ => (r _).map _, fun st _ => ?_⟩
  · simp only [typed]; split
    exacts [.pure .., r _]
  · cases st
    exacts [.pure .., (r _).map _]

theorem kdfCore (h : T.KdfApart) :
    (typed T.W Y T.Good).KdfCore T.model fun qH u => ((qH + u) * u : ℕ) / 2 ^ num(digestBits) := by
  intro α A qH u hH hu
  rw [Scheme.real_eq_seeds, Scheme.real_eq_seeds, Scheme.fresh_viaSeed]
  refine T.seeds_close Y h ((T.quiet Y).viaSeed (M := T.model) (v := fun _ => 0) (T.wStr_le hH))
    (Scheme.calls_viaSeed _ hu)

theorem of_kdfApart {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
    {k : Nizk.KeyCfg P} (h f hc lam a hk ε hf hN w b hB Good hG) :
    (@Setting.of P C K _ _ _ c k h f hc lam a hk ε hf hN w b hB Good hG).KdfApart := fun x => by
  obtain ⟨j, i, hj, hi, e⟩ := (C.clCodec c).toWire.enc_tag x
  have := kindOf_eq h.id (by omega) hi (e.trans (C.tag_dom 0x40 j i))
  intro e'
  erw [e'] at this; omega

end Setting
end Sylvanite.Final

namespace Sylvanite.Suites
open Final
protected theorem _root_.Sylvanite.SuiteId.kdfApart (s : SuiteId) : s.setting.KdfApart := by apply Setting.of_kdfApart
end Sylvanite.Suites
