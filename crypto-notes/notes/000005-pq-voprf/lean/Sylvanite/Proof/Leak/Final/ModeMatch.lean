import Sylvanite.Proof.Leak.Final.Api
import Sylvanite.Spec.Traced.Final.ModeComplete
import Meta.Simulate
import Meta.Instrument
import Sylvanite.Proof.Impl.Final.Options
/-! The calls of Spec/Traced/Final/Mode.lean and their traces match the specification. -/
open Aeneas Aeneas.Std sylvanite_core
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Sylvanite.Leak.Keys
variable (p : PairF) {s s' : api.Server} (hs : shapeServer { s with check := true } = shapeServer s')
include hs

theorem owns {pk r v} (pk') (er : s.key_ref = .ok r) (ev : @api.PublicKey.validate p.left s.cx.s.id pk r = .ok v) :
    F Eq (@api.Server.owns p.left s pk) (@Of.sylvanite_core.api.Server.owns.tr p.left p.d s pk)
      (@Of.sylvanite_core.api.Server.owns.given
        (Sim.given v (@Of.sylvanite_core.api.PublicKey.validate.tr p.left p.d s.cx.s.id pk r)) p.right p.d' p.sd s' pk') := by
  refine bindK er (F.call (key_ref { s with check := true } s' hs)) fun b _ => F.bindLift (F.public_slice ?_)
  refine bindK (R := Eq) ev (F.call (F.given _ fun a e => Result.ok_injective (e.symm.trans ev))) ?_
  rintro _ rfl
  cases v <;> exact F.arm _ (leaf rfl)

theorem check_public_key {pk r v} (pk') (er : s.key_ref = .ok r)
    (ev : @api.PublicKey.validate p.left s.cx.s.id pk r = .ok v) :
    F Top (@api.Server.check_public_key p.left s pk) (@Of.sylvanite_core.api.Server.check_public_key.tr p.left p.d s pk)
      (@Of.sylvanite_core.api.Server.check_public_key.given
        (Sim.given v (@Of.sylvanite_core.api.PublicKey.validate.tr p.left p.d s.cx.s.id pk r)) p.right p.d' p.sd s' pk') := by
  refine F.bind (F.call (owns p hs pk' er ev)) ?_
  rintro b _ rfl
  cases b <;> exact F.arm _ (leaf trivial)

omit hs in
theorem expecting (hs : shapeServer s = shapeServer s') {pk r v} (pk') (er : s.key_ref = .ok r)
    (es : api.same_bytes r.to_slice r.to_slice = .ok true)
    (ev : @api.PublicKey.validate p.left s.cx.s.id pk.deref r = .ok v)
    (el : @api.Server.releases p.left s pk.deref = .ok true) :
    F Top (@api.expecting p.left s pk r) (@Of.sylvanite_core.api.expecting.tr p.left p.d s pk r)
      (@Of.sylvanite_core.api.expecting.given
        (Sim.given v (@Of.sylvanite_core.api.PublicKey.validate.tr p.left p.d s.cx.s.id pk.deref r)) p.right p.d' p.sd s' pk' r) := by
  refine bindK er (F.call (key_ref s s' hs)) fun b _ => F.bindLift (F.bindLift ?_)
  refine bindK es (F.call (same_bytes _ _ _ _ (lenS.rel (by simp [lenS])) (lenS.rel rfl))) ?_
  rintro _ rfl
  simp only [if_true]
  refine F.arm _ (bindK el (F.call (releases p hs _ er ev)) ?_)
  rintro _ rfl
  simp only [if_true]
  exact F.arm _ (leaf trivial)

end Sylvanite.Leak.Keys

namespace Sylvanite.Impl.Code
open Final Bridge Leak Seeding Function LeakCode Api Ky

set_option linter.unusedSectionVars false
variable [δ : Dict]

section
variable {α β : Type}
theorem Gives.eq_of {ε} {x : Result (core.result.Result α ε)} {o o'} (h : Gives Eq x o) (h' : Gives Eq x o') :
    o = o' := by
  rcases h with ⟨_, e, rfl⟩ | ⟨_, _, e, rfl, rfl⟩ <;> rcases h' with ⟨_, e', rfl⟩ | ⟨_, _, e', rfl, rfl⟩ <;>
    cases Result.ok_injective (e.symm.trans e') <;> rfl

theorem refKinds_inv {p q} {x : Out α} {f : α → Out β} {y}
    (h : andThen (kinds p x) (fun a => kinds q (f a)) = .ok y) : andThen x f = .ok y := by
  obtain ⟨z, e, c⟩ := bind_inv' h
  rw [kinds_inv e]
  cases z with
  | Ok a => rw [andThen_ok]; exact kinds_inv c
  | Err _ => rw [andThen_err]; exact c

theorem then_ok {x : Out α} {a} (e : x = .ok (.Ok a)) (t u) : thenTr t x u = t ++ u a := seq_ok e ..
theorem then_err {x : Out α} {a} (e : x = .ok (.Err a)) (t u) : thenTr t x u = t :=
  (seq_ok e ..).trans (List.append_nil _)
end

theorem longest_lens {v w : Strs} (h : lens w = lens v) : w.len = v.len ∧ longest w = longest v := by
  have l : w.val.length = v.val.length := by simpa [lens] using congrArg List.length h
  refine ⟨by scalar_tac, ?_⟩
  unfold longest
  replace h : w.val.map lenV = v.val.map lenV := h
  clear l
  generalize w.val = a at h
  generalize v.val = b at h
  induction a generalizing b with
  | nil => cases b; rfl; cases h
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have e : x.len = y.len := by simp only [lenV] at h1; scalar_tac
      have e' : x.length = y.length := h1
      rw [List.foldr_cons, List.foldr_cons, ih _ h2, e, e']

variable {O : Bytes → Block}

theorem generate_mode : letI := Hashing.oracle O
    ∀ {E : Env} {β n} (F : Facts E β n) (m : Mode) s y, (apiMode E.cx.s.id m).generate s = .ok y →
      ∃ x, (apiCalls E.cx.s.id m.twice).generate s = .ok x ∧ match x with
        | .Ok k => y = .Ok ({ k.1 with check := m.check && k.1.check }, k.2)
        | .Err e => y = .Err e := by
  letI := Hashing.oracle O
  intro E β n F m s y h
  replace h := kinds_inv h
  dsimp only [withDigest] at h ⊢
  split_ifs at h ⊢ with c₁ c₂ c₃ c₂
  all_goals first
    | exact ⟨_, rfl, (Result.ok_injective h).symm⟩
    | skip
  all_goals
    simp only [Mode.options, *, if_true, if_false, made, Bool.false_eq_true] at h
    obtain ⟨k | e, e1, h⟩ := bind_inv' h
    swap; · exact ⟨_, by rw [e1, andThen_err], (Result.ok_injective h).symm⟩
    obtain ⟨sk, e2, h⟩ := bind_inv' h
    obtain ⟨srv | e, e3, h⟩ := bind_inv' h
    swap; · exact ⟨_, by rw [e1, andThen_ok, e2, bind_ok', e3, mapOk, andThen_err], (Result.ok_injective h).symm⟩
    refine ⟨_, by rw [e1, andThen_ok, e2, bind_ok', e3, mapOk, andThen_ok], ?_⟩
    simp only [F.server.skip, bind_ok'] at h
    cases Result.ok_injective h
    simp_all [Mode.options]

def SkM {𝒪} [Hashing 𝒪] (E : Env) (m : Mode) (a : api.Server) (b : (E.S.ServerKey × Bytes) × Bytes) : Prop :=
  SkT E { a with check := true } b ∧ a.check = m.check


theorem mode_generate : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ s, bv s ∈ (specL E β L Good).seed.support → ∃ l o, Val O ((specL E β L Good).keyGen (bv s)) (l, o) ∧
      Gives (fun a b => SkM E m a.1 b ∧ a.2 = b.2) ((apiMode E.cx.s.id m).generate s) o ∧ Ends (completeIn E.cx E.P n.minReq n.maxReq c m) O .keyGen l true ((modeTraces (.oracle O) δ.d E.cx.s.id m).generate s) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  intro s hs
  obtain ⟨l, o, v, g, ⟨f, hf, e⟩, z⟩ := match_generate' K Good m.twice dp dv s hs
  obtain ⟨_, -, g'⟩ := (with_meets (Good := Good) F m.options).generate s hs
  obtain ⟨y, ey⟩ := g'.ok
  obtain ⟨x, ex, hx⟩ := generate_mode F m s y ey
  obtain rfl := Cl.pure_inj hf
  replace e := (Prod.mk.inj (Option.some.inj e)).2
  refine ⟨l, o, v, ?_, _, rfl, congrArg (fun t => some (true, t)) ?_⟩
  · rcases g with ⟨_, c, rfl⟩ | ⟨a, b, c, rfl, h1, h2⟩ <;> cases Result.ok_injective (ex.symm.trans c)
    · exact .inl ⟨_, hx ▸ ey, rfl⟩
    · have ck : a.1.check = true := congrArg (·.2.2.2.2.2.2) (server_shape F h1.1)
      refine .inr ⟨_, _, ey.trans (congrArg _ hx), rfl, ⟨?_, by simp [ck]⟩, h2⟩
      have : ({ a.1 with check := true } : api.Server) = a.1 := by rw [← ck]
      exact this ▸ h1
  · rw [e]
    rcases g with ⟨_, c, rfl⟩ | ⟨a, b, c, rfl, -⟩
    · rw [if_pos (.inl (z.2 rfl)), List.append_nil]; exact (then_err c ..).symm
    · refine Eq.trans ?_ (then_ok c ..).symm
      simp only [z, reduceCtorEq, false_or]; rfl

theorem mode_blindEval : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x r, SkM E m a b → ∃ l o, Val O ((specL E β L Good).blindEval b.1 (bv x) (bv r)) (l, o) ∧
      Gives Eq ((apiMode E.cx.s.id m).blindEval a x r) o ∧ Ends (completeIn E.cx E.P n.minReq n.maxReq c m) O (.request b.2 (bv x) (bv r)) l true ((modeTraces (.oracle O) δ.d E.cx.s.id m).blindEval a x r) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  intro a b x r ⟨h, hc⟩
  obtain ⟨o, v, g⟩ := (with_meets (Good := Good) F m.options).blindEval a b.1 x r h.1
  refine ⟨_, o, val_blindEval v, g, ?_⟩
  have sh : shapeServer a = shapeServer { server₀ E.cx E.P with check := m.check } := by
    have := server_shape F h.1
    simp only [shapeServer, Prod.mk.injEq] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, hc⟩
  have cx : a.cx = E.cx := h.1.cx
  have sv' := h.1.server
  have sv := server_of h.1
  obtain ⟨⟨seed, pk, eg, hpk, el, ea, hs, -⟩, h2⟩ := h
  obtain ⟨lo, elo, hlo⟩ := WP.spec_imp_exists F.lengths.minReq
  obtain ⟨hi, ehi, hhi⟩ := WP.spec_imp_exists F.lengths.maxReq
  have ek : slice b.2 = some pk.deref := by rw [h2, ← hpk, ← deref_val pk]; exact Cl.slice_bv _
  simp only [Ends, completeIn, ek, Cl.slice_bv]
  rw [show (modeTraces (.oracle O) δ.d E.cx.s.id m).blindEval a x r =
    Of.sylvanite_core.api.Server.blind_evaluate.tr δ.d a r x from rfl]
  split
  · rename_i rng
    obtain ⟨e, he⟩ := F.common.same
    have sm := (he seed _).2 rfl
    have kg := (generated_server F.server eg _ sm).2
    obtain ⟨w, ew, -⟩ := WP.spec_imp_exists (verify_request_spec E _ hs.key x r)
    have lpk : pk.deref.length < 2 ^ 20 := by
      have c := spec_of_ok (F.server.publicKeyValid _ sv') (F.server.publicKeyAgain _ _ _ eg) pk rfl
      rw [F.server.checkPublicKey _ _ sv'] at c
      obtain ⟨k | _, e, c⟩ := Leak.bind_eq_ok (m := keygen.validate E.cx pk.deref) c
      · exact (F.lengths.validate _ _ e).2.trans_lt F.maxPk
      · cases Result.ok_injective c
    have W := seeRequest_gives E F.refines K.all kg el (K.few.request O _ x r lpk rng.1 rng.2) ew
    refine ⟨_, val_map _ W, congrArg (fun t => some (true, t)) ?_⟩
    obtain ⟨y, ey, k⟩ := (marked K).blindEvaluate a r x lo hi sv elo ehi
    rw [hlo, hhi, if_pos rng, show (if a.check then [[0]] else [] : List (List ℕ)) = if m.check then [[0]] else [] by
      simp only [hc]] at k
    have j := AnyHash.blind_evaluate (pair O) a _ r x x _ sh rfl
      (Leak.F.given (b := w) _ fun z ez => by
        obtain rfl : z = w := Result.ok_injective (ez.symm.trans (cx ▸ ew))
        rcases z with _ | z
        · trivial
        · exact ⟨lenV.rel rfl, lenV.rel rfl⟩)
    rw [cx] at j
    generalize (if m.check then [[0]] else [] : List (List ℕ)) = p at k ⊢
    split at k
    · exact run₀ j ey k
    · exact (run j ey _ (k.trans (List.append_nil _))).1
  · rename_i rng
    refine ⟨_, rfl, congrArg (fun t => some (true, t)) ?_⟩
    unfold Of.sylvanite_core.api.Server.blind_evaluate.tr
    simp only [server₀, cx, seq_ok elo, seq_ok ehi]
    split
    · rfl
    · rename_i c
      have : hi < r.len := by
        have a : ¬ r.length < lo.val := fun h => c (by simpa [UScalar.lt_equiv] using h)
        simp only [UScalar.lt_equiv, Slice.len_val]; omega
      rw [if_pos this, if_pos this]

theorem mode_evaluate : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x y, SkM E m a b → ∃ l o, Val O ((specL E β L Good).evaluate b.1 (bv x) (bv y)) (l, o) ∧
      Gives Eq ((apiMode E.cx.s.id m).evaluate a x y) o ∧ Ends (completeIn E.cx E.P n.minReq n.maxReq c m) O (.value x.length y.length) l true ((modeTraces (.oracle O) δ.d E.cx.s.id m).evaluate a x y) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  intro a b x y ⟨h, hc⟩
  obtain ⟨l, o, v, g, e⟩ := match_evaluate K Good m.twice dp dv _ b x y h
  obtain ⟨o₁, v₁, g₁⟩ := (api_meets (Good := Good) F m.twice).evaluate _ b.1 x y h.1
  obtain ⟨o₂, v₂, g₂⟩ := (with_meets (Good := Good) F m.options).evaluate a b.1 x y h.1
  obtain rfl := (Prod.mk.inj (val_unique v₁ v₂)).2
  obtain rfl := g.eq_of g₁
  refine ⟨l, o, v, g₂, ?_⟩
  cases ex : m.exported
  · simp only [Ends, completeIn, modeTraces, ex]; exact e
  obtain ⟨ek, ev, hek, -⟩ := evaluator_eq F h.1
  obtain ⟨⟨r, er⟩, k⟩ := (marked K).evaluator ek b.1.1 y x hek
  have hs : E.ServerRep a.key b.1.1 := by obtain ⟨-, -, -, -, -, -, hs, -⟩ := h.1; exact hs
  obtain ⟨d, -, w, hw, -⟩ := WP.spec_imp_exists (K.core.evaluate _ _ x y hs.ek)
  rw [said, hw] at k
  rw [F.hash] at hw
  obtain rfl := (Prod.mk.inj (val_unique v (specL_evaluate hw))).1
  obtain ⟨x', ex', lx⟩ := blank_slice x
  obtain ⟨y', ey', ly⟩ := blank_slice y
  simp only [Ends, completeIn, modeTraces, ex, if_true]
  refine ⟨_, rfl, ?_⟩
  simp only [on₂, ex', ey', Option.bind_some, Option.map_some, Option.getD_some]
  refine congrArg (fun t => some (true, t)) (Eq.trans ?_ (then_ok (x := evaluator E.cx.s.id a) ev ..).symm)
  exact congrArg₂ (· ++ ·) (Ky.exported_eq K h.1).symm
    (sims (AnyHash.evaluator_evaluate (pair O)) (⟨E.cx, ek⟩, y, x) (⟨E.cx, ek₀ E.P⟩, y', x')
      (Prod.ext (evaluator_shape hek) (Prod.ext ly lx)) er k)

theorem mode_blind : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x xs rnd, (CkT E a b ∧ Loaded E.cx a.key) → bv rnd ∈ (specL E β L Good).seed.support →
    Gives (fun u v => u.1 = v.1 ∧ StT E u.2 (v.2, x.length, (bvs xs).map List.length, false))
      ((apiMode E.cx.s.id m).blind a x xs rnd) (bodyL E β L b (bv x) (bvs xs) (bv rnd)).2 ∧
    ∃ f, (f = true ↔ ∃ e, (apiMode E.cx.s.id m).blind a x xs rnd = .ok (.Err e) ∧ (apiMode E.cx.s.id m).invalid e) ∧
      Ends (completeIn E.cx E.P n.minReq n.maxReq c m) O (.blind x.length ((bvs xs).map List.length))
        (bodyL E β L b (bv x) (bvs xs) (bv rnd)).1 f ((modeTraces (.oracle O) δ.d E.cx.s.id m).blind a x xs rnd) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  intro a b x xs rnd h hr
  obtain ⟨g, f, k, _, hf, e⟩ := match_blind K Good m.twice dp dv a b x xs rnd h.1 hr
  have eq₀ := with_blind F m.options m.twice x xs ⟨h.1.1, h.2⟩ hr g
  have eq : (apiMode E.cx.s.id m).blind a x xs rnd = (apiCalls E.cx.s.id m.twice).blind a x xs rnd := by
    dsimp only [apiMode]
    split
    · exact eq₀
    · refine g.kinds_eq fun e c => ?_
      obtain ⟨z, ez, c'⟩ := bind_inv' (eq₀.trans c)
      cases z with
      | Ok => cases Result.ok_injective c'
      | Err =>
        dsimp only at c'
        split_ifs at c' with p
        · cases Result.ok_injective c'; exact p
        · simp at c'
  rw [eq]
  refine ⟨g, f, k, ?_⟩
  cases gd : m.guard
  · simp only [Ends, completeIn, modeTraces, gd]; exact ⟨_, hf, e⟩
  simp only [Ends, completeIn, modeTraces, gd, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  refine ⟨_, rfl, ?_⟩
  obtain rfl := Cl.pure_inj hf
  obtain ⟨t', et, -⟩ := Cl.slice_blank x
  obtain ⟨w, ew, hw⟩ := Cl.vecs_blank xs
  simp only [et, ew] at e ⊢
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨cx, key⟩ := a
  obtain rfl : cx = E.cx := h.1.1.1
  rw [e1, e2, (longest_lens hw).1, (longest_lens hw).2]; rfl

theorem mode_finalize : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b r, StT E a b → ∃ l o x a' b', Val O ((specL E β L Good).finalize b.1 (bv r)) ((l, o), b') ∧
      (apiMode E.cx.s.id m).finalize a r = .ok (x, a') ∧ Gives Eq (.ok x) o ∧ StT E a' (b', b.2.1, b.2.2.1, true) ∧
      Ends (completeIn E.cx E.P n.minReq n.maxReq c m) O (.finalize b.2 (bv r)) l true ((modeTraces (.oracle O) δ.d E.cx.s.id m).finalize a r) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  intro a ⟨b, mr⟩ r h
  obtain ⟨l, o, x, a', b', v, ex, g, st, e⟩ := match_finalize K Good m.twice dp dv a _ r h
  refine ⟨l, o, x, a', b', v, with_finalize F m.options m.twice h.1 ex, g, st, ?_⟩
  obtain ⟨hs, sh, ss⟩ := h
  obtain ⟨⟨cx, key⟩, s⟩ := a
  obtain rfl : cx = E.cx := congrArg Prod.fst sh
  by_cases c₁ : m.one ∧ E.cx.s.n_main.val = 1
  swap; · simp only [Ends, completeIn, modeTraces, if_neg c₁]; exact e
  simp only [Ends, completeIn, modeTraces, if_pos c₁]
  refine ⟨_, rfl, ?_⟩
  simp only [Cl.slice_bv, Option.elim_some]
  refine congrArg (fun t => some (true, t)) ?_
  have k : Declassifies (api.PublicKey.finalize_one ⟨E.cx, key⟩ s r)
      (Of.sylvanite_core.api.PublicKey.finalize_one.tr δ.d ⟨E.cx, key⟩ s r) l.2 := by
    cases b with
    | none =>
      have v' : Val O ((specL E β L Good).finalize none (bv r)) (((0, []), none), none) := val_lower rfl
      obtain rfl := (Prod.mk.inj (Prod.mk.inj (val_unique v v')).1).1
      exact ((marked K).spent key s r (.inl hs)).2
    | some b =>
      obtain ⟨id, used, st⟩ := s
      obtain ⟨-, rfl, rfl, hb⟩ := hs
      obtain ⟨d, -, u, eu, -⟩ := WP.spec_imp_exists (K.core.finalize st b r hb)
      have k := ((marked K).finalize key st b r hb).2
      rw [eu] at k
      rw [F.hash] at eu
      have v' : Val O ((specL E β L Good).finalize (some b) (bv r)) (((0, _), _), none) := val_lower (val_up eu _ _)
      obtain rfl := (Prod.mk.inj (Prod.mk.inj (val_unique v v')).1).1
      exact k
  obtain ⟨⟨y, ey⟩, k⟩ := k
  exact sims (AnyHash.finalize_one (pair O)) (⟨E.cx, key⟩, s, r) (⟨E.cx, key₀ E.cx E.P⟩, session₀ E.cx E.P mr, r)
    (by simp only [sh, ss]) ey k

theorem mode_upkeep : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good : E.P.PkWit → Prop) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b, SkM E m a b → ∃ l pk, Val O ((specL E β L Good).upkeep b.1) (l, some pk) ∧ (apiMode E.cx.s.id m).upkeep a = .ok (.Ok pk) ∧
      Ends (completeIn E.cx E.P n.minReq n.maxReq c m) O (.upkeep b.2 ((specL E β L Good).ref b.1)) l true ((modeTraces (.oracle O) δ.d E.cx.s.id m).upkeep a) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  intro a b ⟨h, hc⟩
  have M := marked K
  obtain ⟨l₀, pk₀, v₀, u₀, f₀, hf₀, e₀⟩ := match_upkeep K Good m.twice dp dv _ b h
  obtain ⟨pk₁, v₁, u₁⟩ := (with_meets (Good := Good) F m.options).upkeep a b.1 h.1
  obtain rfl := Option.some.inj (Prod.mk.inj (val_unique v₁ (spec_upkeep _))).2
  have sh := server_shape F h.1
  have cx : a.cx = E.cx := h.1.cx
  have sv := h.1.server
  have sa := server_of h.1
  obtain ⟨ek, ev, -⟩ := evaluator_eq F h.1
  have ⟨seed, pk, eg, hpk, el, ea, hs, hsk⟩ := h.1
  obtain ⟨e, he⟩ := F.common.same
  have sm := (he seed _).2 rfl
  have kg := (generated_server F.server eg _ sm).2
  obtain ⟨_ | ⟨i, k⟩, hk, R⟩ := spec_of_ok (F.refines.generate _) kg
  · exact R.elim
  have same : k.pk = b.1.1.pk := (encPk_inj (R.2.1.symm.trans hpk)).1
  obtain ⟨l, hl⟩ := val_loadSk E.H k
  have ll : loading E k = l := by rw [loading, hl]; rfl
  obtain ⟨w, -, ⟨gl, o⟩, ho, -⟩ := WP.spec_imp_exists (K.core.generate (e seed))
  have sd : (b.1.2.drop 2).take num(digestBytes) = encD (digestV (e seed)) := by
    rw [← hsk, R.2.2]
    simp [Env.skBytes, Consts.encSk, Consts.header, List.take_left' (length_encD _)]
  have vu : (Leak.upkeep L b.1.1 b.1.2).val (β.typedFn O) = some (gl.1, l ++ gl.2 ++ loadEk E.P) := by
    rw [show β.typedFn O = E.H from F.hash.symm, Leak.upkeep, show loadSk b.1.1 = loadSk k by unfold loadSk; rw [same]]
    erw [Comp.val_bind, hl, Option.bind_some, sd, inv_encD, Comp.val_bind, ho]; rfl
  obtain ⟨rfl, e'⟩ := Prod.mk.inj (val_unique v₀ (val_upkeep (Y := parties L E.codec) vu))
  cases e'
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (F.server.keyRef _ sv)
  have es : seedIn a = seed.to_slice := by
    have : ((bytesV a.sk.val).drop 2).take num(digestBytes) = bv seed.to_slice := by
      rw [show bytesV a.sk.val = b.1.2 from hsk, sd]
      exact (show bytesV seed.val = _ from sm).symm.trans (by simp [bv])
    rw [seedIn, this, Cl.slice_bv]; rfl
  have l48 : seed.to_slice.val.length = num(digestBytes) := by simp
  have mk48 : (Std.Array.make num(digestBytes)#usize seed.to_slice.val l48 : Array U8 num(digestBytes)#usize) = seed :=
    Std.Array.ext _ _ (by simp)
  have fe : api.Server.from_seed_expecting E.cx.s.id seed r = good ({ a with check := true }, pk) := by
    rw [F.server.fromSeedExpecting, eg, good, bind_ok']; exact if_pos hr
  refine ⟨_, _, v₀, ?_, ?_⟩
  · show andThen ((apiWith E.cx.s.id m.options).upkeep a) _ = _
    rw [u₁, andThen_ok, show a.key_ref = _ from er, bind_ok', es, withDigest, dif_pos l48, mk48, fe, good, andThen_ok,
      if_pos hpk]
  have e1 : slice b.2 = some pk.deref := by rw [h.2, ← hpk, ← deref_val pk]; exact Cl.slice_bv _
  have e2 : slice ((specL E β L Good).ref b.1) = some r.to_slice := by
    rw [show (specL E β L Good).ref b.1 = bv r.to_slice from
      ((isRef_iff.1 hr).trans (congrArg _ hs.key.kid)).symm.trans (by simp [bv])]
    exact Cl.slice_bv _
  have e3 : api.parse_ref r.to_slice = .ok (.Ok r) := by
    obtain ⟨q | _, eq, hq⟩ := WP.spec_imp_exists (F.common.parseRef r.to_slice)
    · rw [eq, to_slice_inj (a := q) (b := r) ((Slice.eq_iff _ _).2 (by simpa using hq))]
    · simp at hq
  obtain ⟨v, vv⟩ := (K.total O).validate pk.deref r
  have W := seeFull_gives (fun O' => @Api.Total.validate O' (.oracle O') _ (K.total O') pk.deref r) (K.few.full O _ _) vv
  simp only [complete, e1, e2, e3, Option.bind_some, value_ok] at hf₀
  obtain rfl := val_unique hf₀ (val_map _ W)
  replace e₀ := (Prod.mk.inj (Option.some.inj e₀)).2
  simp only [Ends, completeIn, e1, e2, e3, Option.bind_some, value_ok]
  refine ⟨_, val_map _ W, congrArg (fun t => some (true, t)) ?_⟩
  have pl := (M.load a.sk.deref _ i k hk (by rw [deref_val]; exact R.2.2)).2
  obtain ⟨-, r2, r3⟩ := reload_eq F h.1 (gl.2 ++ loadEk E.P) (pl.trans ll)
  have pe := F.server.publicKeyAgain _ _ _ eg
  have rk : rekeyed E.cx.s.id a = .ok (.Ok pk) := by
    rw [rekeyed, F.server.toBytes, bind_ok', show api.Server.load _ a.sk.deref = _ from r2, good, andThen_ok, ev, good,
      andThen_ok, pe]; rfl
  have ck := spec_of_ok (F.server.publicKeyValid _ sv) pe pk rfl
  have ck' : a.check_public_key pk.deref = .ok (.Ok ()) := ck
  have j1 := run₀ (Keys.check_public_key (pair O) sh pk.deref er (cx ▸ vv)) ck'
    (M.checkPublicKey a pk.deref r sa hr).2
  have j2 := run₀ (Keys.key_ref _ _ sh) er ((silent δ.quiet).keyRef _)
  have m1 := (M.generate seed _ sm).2
  rw [said, ho, thenLoad, hk] at m1
  have j3 := sims (AnyHash.generate (pair O)) (E.cx.s.id, seed) (E.cx.s.id, .repeat _ 0#u8) rfl eg m1
  have rel : api.Server.releases { a with check := true } pk.deref = .ok true := by
    have := ck
    unfold api.Server.check_public_key at this
    obtain ⟨x, ex, c⟩ := Leak.bind_eq_ok this
    cases x
    · cases Result.ok_injective c
    · unfold api.Server.releases; simpa [sylvanite_ct.public_slice] using ex
  have ex : api.expecting { a with check := true } pk r = good ({ a with check := true }, pk) := by
    rw [F.server.expecting { a with check := true } _ _ cx]; exact if_pos ⟨hr, ck⟩
  obtain ⟨g, eg', -, m2⟩ := M.expecting seed r
  cases Result.ok_injective (eg'.symm.trans eg)
  have t : Of.sylvanite_core.api.Server.from_seed_expecting.tr δ.d E.cx.s.id seed r =
      Tr.call (Of.sylvanite_core.api.Server.generate.tr δ.d E.cx.s.id seed) ++
        Tr.arm 0 (Tr.call (Of.sylvanite_core.api.expecting.tr δ.d { a with check := true } pk r)) := seq_ok eg ..
  have pc : ∀ t, pubs (Tr.call t) = pubs t := fun t => by simp [Tr.call, pubs]
  rw [t, pubs_append, pc, show ∀ t, pubs (Tr.arm 0 t) = pubs t from fun _ => rfl, pc] at m2
  dsimp only at m2
  rw [if_pos hr] at m2
  have j4 := run₀ (Keys.expecting (pair O) sh (⟨pk.deref⟩ : alloc.vec.Vec U8) er (by simp [LeakCode.same_bytes_eq])
    (cx ▸ vv) rel) ex (List.append_cancel_left m2)
  simp only [cx] at j1 j4
  show _ = thenTr _ (rekeyed E.cx.s.id a) _
  rw [then_ok rk, then_ok ck', seq_ok (show a.key_ref = _ from er)]
  simp only [es, dif_pos l48, mk48, t, Option.elim_some, again, List.append_assoc, r3, List.length_append,
    Nat.add_sub_cancel, List.take_left'] at e₀ ⊢
  have k0 : (apiTraces O E.cx.s.id m.twice).upkeep { a with check := true } =
      (tracesOn (.oracle O) δ.d E.cx.s.id m.twice).upkeep a := by
    simp only [tracesOn, Of.sylvanite_core.api.Server.to_bytes.tr, api.Server.to_bytes]
  have k2 : Of.sylvanite_core.api.Server.key_ref.tr { a with check := true } =
      Of.sylvanite_core.api.Server.key_ref.tr a := by simp only [Of.sylvanite_core.api.Server.key_ref.tr]
  rw [← k0, ← e₀, ← k2, ← j2]
  have pd : pk.deref.val = pk.val := deref_val pk
  simp only [entry, checking, ll, List.nil_append, List.append_assoc, Option.join_some, Option.elim_some,
    List.cons_append] at j1 j3 j4
  simp only [pd, List.cons_append, List.nil_append]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) rfl
    (congrArg₂ (· ++ ·) (congrArg Tr.call ?_) (congrArg (Tr.arm 0) (congrArg Tr.call ?_)))))
  · exact j1
  · exact j3
  · simp only [cx]; exact j4

noncomputable def mode_matches : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (m : Mode)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    (apiMode E.cx.s.id m).Matches (modeTraces (.oracle O) δ.d E.cx.s.id m) (specL E β L Good)
      (completeIn E.cx E.P n.minReq n.maxReq c m) O (bodyL E β L) := by
  letI := Hashing.oracle O
  intro E β n L c K Good m dp dv
  have F := K.facts
  let W := with_meets (Good := Good) F m.options
  have key : ∀ {x x' : Out api.PublicKey} {o o'}, (∀ y, x' = .ok y → x = .ok y) → Gives (CkT E) x o →
      Gives W.ck x' o' → Gives (fun a b => CkT E a b ∧ Loaded E.cx a.key) x' o := fun inv g g' => by
    obtain ⟨y, ey⟩ := g'.ok
    rw [← (inv y ey).trans ey.symm] at g' ⊢
    refine g.and fun a b e _ => ?_
    rcases g' with ⟨_, c, -⟩ | ⟨_, _, c, -, r⟩ <;> cases Result.ok_injective (e.symm.trans c)
    exact r.2
  exact {
    sk := SkM E m, ck := fun a b => CkT E a b ∧ Loaded E.cx a.key, st := StT E
    seed := match_seed K Good m.twice dp dv
    derive := (with_refines (Good := Good) F dp dv m.options).derive
    names := fun a b h => W.names a b.1 h.1.1
    cref := fun a b h => match_cref K Good m.twice dp dv a b h.1
    shorten := W.shorten
    generate := mode_generate K Good m dp dv
    upkeep := mode_upkeep K Good m dp dv
    blindEval := mode_blindEval K Good m dp dv
    longEval := fun a b x r h hn => by
      obtain ⟨l, v, -⟩ := match_longEval K Good m.twice dp dv _ b x r h.1 hn
      refine ⟨l, v, returned [], ?_, rfl⟩
      have : slice x = none ∨ slice r = none := hn.imp (dif_neg ·) (dif_neg ·)
      simp only [completeIn]
      split
      · simp_all
      · rfl
    evaluate := mode_evaluate K Good m dp dv
    verify := fun a b x y z h => match_verify K Good m.twice dp dv { a with check := true } b x y z h.1
    validate := fun pk r => by
      obtain ⟨l, o, v, g, e⟩ := match_validate K Good m.twice dp dv pk r
      obtain ⟨_, -, g'⟩ := W.validate pk r
      refine ⟨l, o, v, key (fun y => ?_) g g', e⟩
      cases r
      exacts [kinds_inv, refKinds_inv]
    stored := fun sh r => by
      obtain ⟨l, o, v, g, e⟩ := match_stored K Good m.twice dp dv sh r
      obtain ⟨_, -, g'⟩ := W.stored sh r
      exact ⟨l, o, v, key (fun y => refKinds_inv) g g', e⟩
    longValue := fun k x y h => by
      obtain ⟨l, v, e⟩ := match_longValue K Good m.twice dp dv k x y h
      refine ⟨l, v, ?_⟩
      cases ex : m.exported <;> simp only [Ends, completeIn, ex]
      · exact e
      refine ⟨_, rfl, ?_⟩
      rcases h with h | h
      · simp only [on₂, slice_long (mt blank_fits.1 h)]; rfl
      · simp only [on₂, slice_long (mt blank_fits.1 h)]; cases slice (blank x.length) <;> rfl
    longCheck := match_longCheck K Good m.twice dp dv
    longKey := match_longKey K Good m.twice dp dv
    longShort := match_longShort K Good m.twice dp dv
    blindLaw := match_blindLaw K Good m.twice dp dv
    blind := mode_blind K Good m dp dv
    finalize := mode_finalize K Good m dp dv
    longBlind := fun k x xs r h => by
      refine ⟨(match_longBlind K Good m.twice dp dv k x xs r h).1, ?_⟩
      cases gd : m.guard
      · simp only [Ends, completeIn, gd]; exact (match_longBlind K Good m.twice dp dv k x xs r h).2
      simp only [Ends, completeIn, gd, Bool.not_true, Bool.false_eq_true, if_false]
      refine ⟨_, rfl, ?_⟩
      rcases h with h | h
      · rw [show slice (blank x.length) = none from dif_neg fun c => by
          obtain ⟨_, e, -⟩ := slice_of_fits (Cl.fits_blank.1 c : Fits x); cases h.symm.trans e]
      · rw [Cl.vecs_blank_none.2 h]; cases slice (blank x.length) <;> rfl
    longFinal := fun a b r h hn => by
      obtain ⟨l, b', v, s, e⟩ := match_longFinal K Good m.twice dp dv a b r h hn
      refine ⟨l, b', v, s, ?_⟩
      by_cases c₁ : m.one ∧ E.cx.s.n_main.val = 1
      · simp only [Ends, completeIn, if_pos c₁]
        exact ⟨_, rfl, by rw [show slice r = none from dif_neg hn]; rfl⟩
      · simp only [Ends, completeIn, if_neg c₁]; exact e }

end Sylvanite.Impl.Code
