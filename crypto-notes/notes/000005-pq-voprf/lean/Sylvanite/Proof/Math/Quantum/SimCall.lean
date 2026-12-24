import Sylvanite.Proof.Math.Quantum.SimStep
/-! The server calls of a slim adversary, one by one. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α β : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey}
  {mk : Comp (Q₂ C N) (R₂ C N) (Made C N)} {K₁ : Type} [LinearOrder K₁] {κ : (M.on (inD T u E M)).D ↪ K₁} {n : ℕ}
  {O : Bytes → Block} {Z : Outs (C.suite N) u} {b : Book} {cs : List ℕ} {f : Fn}

variable {ks : List (Made C N)} {l : Live E u} {ψ : KetL T E κ n} {σ : Thinned u E}
  {F : ∀ q, (C.seeding N).R q} (hF : ∀ q, (ρ q).val O = some (F q))

theorem runW_pure (a : α) : runW O Z b cs (pure a) ψ f = PMF.pure (((a, ψ), f), tape T Z) := rfl

theorem runW_strs (c : Comp Bytes (RB Bytes Block) α) :
    runW O Z b cs (strsL T E κ n c) ψ f = (c.eval O).map fun a => (((a, ψ), f), tape T Z) := by
  induction c with
  | pure a => rw [eval_pure, PMF.pure_map]; rfl
  | sample p k ih =>
    refine (runW_bind (coin p) _ ψ).trans ?_
    unfold runW
    erw [runI_coin, PMF.bind_map, eval_sample, PMF.map_bind]
    exact congrArg _ (funext ih)
  | query q k ih =>
    refine (runW_bind (askL T E κ n (.inr (.inl q))) _ ψ).trans ?_
    erw [runW, runI_hash, PMF.pure_bind]
    exact ih _

theorem eval_of_val {c : Comp Bytes (RB Bytes Block) α} {a} (h : c.val O = some a) :
    c.eval O = PMF.pure a := by
  induction c with
  | pure a => cases h; rfl
  | sample => cases h
  | query q k ih => exact ih _ h

theorem hash_tag {K G} {s : Kept (N := N) u} (ht : NoTag s) (kid t y) :
    hashM (M := M) T E K G s ρ (.ht kid t) y = pure y := by
  show pure (Log.overlay _ _ _) = _
  rw [HcOnly.overlay ht _ (fun _ _ _ _ _ e => by cases e), only, update_self]

include hF

theorem runF_callT (ht : NoTag l.1) (kid t) :
    runF ρ Pt hT d O Z ks ((callT kid t).subst toF) l ψ =
      PMF.pure (some (F (.inl (.inl (.ht kid t))), l), ψ, ()) := by
  erw [subst_ask, runF_call]
  simp only [stepM, readM, map_def, bind_assoc']
  erw [runP_strs (hF _), hash_tag ht]
  exact PMF.pure_map ..

theorem fine_callT {K G ctx} {s : Kept (N := N) u} (ht : NoTag s) (kid t)
    {k : _ → FProg C N u M α} {Φ}
    (h : FineM O Z b cs ((k (F (.inl (.inl (.ht kid t))))).simE (stepM T E K G ρ Pt hT ctx) s) f Φ) :
    FineM O Z b cs (((callT kid t).subst toF >>= k).simE (stepM T E K G ρ Pt hT ctx) s) f Φ := by
  erw [Comp.simE_bind, subst_ask, Comp.simE_ask]
  simp only [stepM, readM, map_def, bind_assoc']
  refine fine_strs (hF _) ?_
  erw [hash_tag ht]
  exact h

theorem runF_value (j t x) : runF ρ Pt hT d O Z ks (fcall (.inr (.inr (.value j t x)))) l ψ =
    PMF.pure (some (((C.suite N).H.toH (F (.inl (.inl (.ht (sks u d ks j).kid t))))).map
      fun _ => Z (j, t, x), l), ψ, ()) := by
  rw [runF_call]
  simp only [stepM, server, QPrf.call, sim_bind, sim_ask, worldM, map_def, bind_assoc']
  erw [runP_strs (hF _)]
  simp only [pure_bind', QPrf.keysOf]
  cases (C.suite N).H.toH (F (.inl (.inl (.ht (sks u d ks j).kid t))))
  · exact PMF.pure_map ..
  · exact (congrArg (PMF.map _) (runP_call ..)).trans (PMF.pure_map ..)

theorem runF_long {j t ct w h}
    (hh : (C.suite N).H.toH (F (.inl (.inl (.ht (sks u d ks j).kid t)))) = some h)
    (hw : ¬ w.Short (sks u d ks j).full h ct) :
    runF ρ Pt hT d O Z ks (fcall (.inr (.inr (.eval j t ct w)))) l ψ =
      PMF.pure (some (none, l), ψ, ()) := by
  rw [runF_call]
  simp only [stepM, server, QPrf.call, sim_bind, sim_ask, worldM, map_def, bind_assoc']
  erw [runP_strs (hF _)]
  simp only [pure_bind', QPrf.keysOf, hh, hw, not_false_eq_true, if_true]
  exact PMF.pure_map ..

variable (hl : σ.live = some l) (hb : Books (T := T) σ.ks b σ.cs l.1.st f) (ht : NoTag l.1)
  (hk : ∀ j : Fin u, (key? σ.ks j).isSome) (hPt : ∀ p, Pt.grp p = (p.1, p.2.1))
include hl hb ht

omit hF in
theorem goalS_upkeep (i) : GoalS ρ Pt hT d mk O Z b f l ψ σ (.inr (.upkeep i)) := by
  unfold GoalS
  rw [run_srv]
  erw [Scheme.idealCallO, simStep_L]
  simp only [callL, frontF, transC, Thinned.run, hl, Option.elim]
  refine Lift.map_right (Lift.map_right (.pure ?_))
  rintro _ ⟨⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, hb, ht⟩

omit hb hl in
theorem fine_srv {q : PQ (C.suite N) u} (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {g m Φ}
    (h : Tix (fun g => F (.inl (.inl (.ht ((QPrf.keysOf (sks u d ks)).kid g.1) g.2)))) g
      (server (QPrf.keysOf (sks u d ks)) q l.1.st) m Φ)
    (hm : m = 0 ∨ paid f (encG T g) + m ≤ b.cnt g.1 (T.W.tag g.2) * P.nMain) :
    FineM O Z b cs (runM (M := M) T E ρ Pt hT d ks (fcall (.inr (.inr q))) l.1) f fun o f' =>
      ∀ r, o = some r → NoTag r.2 ∧ (∃ m', Φ (r.1, r.2.st) m') ∧
        ∀ g', paid f' g' ≤ paid f g' + if g' = encG T g then m else 0 := by
  erw [runM, Comp.simE_ask]
  refine .map ((fine_world hF hPt h hm ht).mono ?_)
  rintro o f' ⟨h₀, m', h₁, h₂⟩ _ ⟨⟩
  exact ⟨h₀, ⟨m', h₁⟩, fun g => (Nat.le_add_right ..).trans (h₂ g)⟩

include hPt in
theorem goalS_corrupt (i) : GoalS ρ Pt hT d mk O Z b f l ψ σ (.inr (.corrupt i)) := by
  have hk := hb.keys
  have sub : ∀ j ∈ b.corrupt, j ∈ (T.sch.note b (.corrupt i) none).corrupt := fun j hj => by
    simp only [Scheme.note]; split_ifs <;> simp [hj]
  have same : (T.sch.note b (.corrupt i) none).keys = b.keys ∧
      (T.sch.note b (.corrupt i) none).cnt = b.cnt ∧
      (T.sch.note b (.corrupt i) none).seen = b.seen := by
    simp only [Scheme.note]; split_ifs <;> simp
  unfold GoalS
  rw [run_srv]
  erw [Scheme.idealCallO, simStep_L]
  simp only [callL, frontF, transC]
  rw [runW_map]
  refine Lift.map_right (Lift.map_right (Lift.map_right ?_))
  cases hp : pos u σ.ks i with
  | none =>
    simp only [Thinned.run, hl, Option.elim]
    refine .pure ?_
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨hb.cor, fun j hj => sub j (hb.sub j hj),
      same.1 ▸ hk, same.2.1 ▸ hb.paid, same.2.2 ▸ hb.seen⟩, ht⟩
  | some j =>
    obtain ⟨rfl, -⟩ := pos_some hp
    refine ((lift_run (fun j hj => sub j (hb.sub j hj)) hl none
      (Φ := fun o f' => NoTag o.2 ∧ (o.2.st.cor = j :: l.1.st.cor ∧ o.2.st.seen = l.1.st.seen) ∧
        ∀ g, paid f' g ≤ paid f g) ?_).mono ?_ le_rfl)
    · simp only [Option.elim, subst_map, map_def]
      erw [runM, subst_bind, Comp.simE_bind, subst_ask]
      refine .bind ((fine_srv hF ht hPt (g := (j, T.W_ok.someTag.some))
        (tix_corrupt _ _ _) (.inl rfl)).mono ?_)
      rintro (_ | r) f' h
      · exact nofun
      · rintro _ ⟨⟩
        obtain ⟨h₀, ⟨m, h₁⟩, h₂⟩ := h r rfl
        exact ⟨h₀, h₁, fun g => by have := h₂ g; simp only [ite_self] at this; omega⟩
    · rintro o ⟨⟨x, f'⟩, L⟩ h r e
      obtain ⟨rfl, rfl, e₀, ⟨e₁, e₂⟩, e₃⟩ := h r e
      refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun k hk' hm => ?_, fun k hk' => ?_, same.1 ▸ hk,
        fun g => (e₃ g).trans (same.2.1 ▸ hb.paid g), ?_⟩, e₀⟩
      · rcases List.mem_cons.1 (e₁ ▸ hk') with rfl | h
        · simp
        · exact List.mem_append_right _ (hb.cor k h hm)
      · rcases List.mem_append.1 hk' with h | h
        · obtain rfl : k = j.1 := by simpa using h
          show _ ∈ (if j.1 < b.keys then _ else _ : Book).corrupt
          rw [if_pos (j.2.trans_le hk)]; simp
        · exact sub k (hb.sub k h)
      · intro k t ct h
        exact (congrArg (fun l => (List.lookup ((k, t), ct) l).isSome = true) e₂).mpr
          (hb.seen k t ct (same.2.2 ▸ h))

theorem goalS_value (i t x) : GoalS ρ Pt hT d mk O Z b f l ψ σ (.inr (.value i t x)) := by
  have hb' : ∀ v, Books (T := T) σ.ks { b with given := v } σ.cs l.1.st f :=
    fun _ => ⟨hb.cor, hb.sub, hb.keys, hb.paid, hb.seen⟩
  unfold GoalS
  rw [run_srv]
  erw [Scheme.idealCallO, run_bind, simStep_L, PMF.bind_map]
  simp only [callL, frontF, transC]
  refine Lift.map_right ?_
  cases hp : pos u σ.ks i with
  | none =>
    erw [runW_pure, PMF.pure_bind]
    exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, hl, rfl, rfl, hb' _, ht⟩)
  | some j =>
    obtain ⟨rfl, hj⟩ := pos_some hp
    cases hx' : partialInv T.W.tag t with
    | none =>
      erw [runW_pure, PMF.pure_bind]
      exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, hl, rfl, rfl, hb' _, ht⟩)
    | some t' =>
      obtain rfl := partialInv_some hx'
      by_cases hx : 65535 ≤ x.length
      · have : partialInv T.W.input x = none := by
          cases e : partialInv T.W.input x with
          | none => rfl
          | some v => cases partialInv_some e; exact absurd hx (not_le.2 v.2)
        simp only [Option.elim, this, hx, if_true]
        erw [runW_pure, PMF.pure_bind]
        exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, hl, rfl, rfl, hb' _, ht⟩)
      · obtain ⟨x', rfl⟩ : ∃ v, T.W.input v = x := ⟨⟨x, not_le.1 hx⟩, rfl⟩
        simp only [Option.elim, partialInv_left T.W_ok.input, hx, if_false, subst_map]
        erw [runF_map, subst_ask, runF_value hF, runW_map, runW_strs, eval_of_val (hF _), PMF.pure_map,
          PMF.pure_map, PMF.pure_map, PMF.pure_bind]
        cases hh : (C.suite N).H.toH (F (.inl (.inl (.ht (sks u d σ.ks j).kid t')))) with
        | none =>
          erw [hh]
          exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, hl, rfl, rfl, hb' _, ht⟩)
        | some h =>
          have e : (Scheme.readFn (M' := rom Bytes (RB Bytes Block)) (enc T (j, t', x'))).run
              (fixFn T.sch O) (tape T Z) = PMF.pure (encD (Z (j, t', x')), tape T Z) := by
            simp [Scheme.readFn, Model.call, fixFn, ro_of_some _ (tape_get T Z _)]
          erw [hh]
          simp only [Function.comp, Option.isSome_some, Bool.not_true, Bool.false_eq_true, if_false,
            run_map]
          erw [e, PMF.pure_map]
          exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, hl, rfl, rfl, hb' _, ht⟩)

omit hF hl hb ht in
theorem books_eval {s₀ : St (C.suite N) u} (hb : Books (T := T) ks b cs s₀ f) {j : Fin u} {t}
    {ct : (C.suite N).P.Ct} {s : St (C.suite N) u} {f' m}
    (hn : m = 0 ∨ s₀.seen.lookup ((j, t), ct) = none ∧ m = P.nMain)
    (h₁ : s.cor = s₀.cor) (h₂ : (s.seen.lookup ((j, t), ct)).isSome)
    (h₃ : ∀ x, (s₀.seen.lookup x).isSome → (s.seen.lookup x).isSome)
    (h₄ : ∀ g, paid f' g ≤ paid f g + if g = encG T (j, t) then m else 0) :
    Books (T := T) ks (b.answer (j, T.W.tag t, Params.Ct.enc (P := P) ct)) cs s f' := by
  have le := b.answer_le (j, T.W.tag t, Params.Ct.enc (P := P) ct)
  refine ⟨fun k hk => hb.cor k (h₁ ▸ hk), fun k hk => le.1 ▸ hb.sub k hk, ?_, fun g => ?_,
    fun k t' ct' h => ?_⟩
  · have := hb.keys; unfold Book.answer; split_ifs <;> exact this
  · have := hb.paid g
    have := Nat.mul_le_mul_right P.nMain (le.2.2 g.1 g.2)
    have := h₄ g
    rcases hn with rfl | ⟨hn, rfl⟩
    · simp only [ite_self] at this; omega
    split_ifs at this with e
    · subst e
      have ns := mt (hb.seen j t ct) (by simp [hn])
      simp only [Book.answer, ns, if_false, encG, if_true, add_mul, one_mul] at *
      omega
    · omega
  · have : (k.1, T.W.tag t', Params.Ct.enc (P := P) ct') = (j.1, T.W.tag t, Params.Ct.enc (P := P) ct) ∨
        (k.1, T.W.tag t', Params.Ct.enc (P := P) ct') ∈ b.seen := by
      unfold Book.answer at h; split_ifs at h; exacts [.inr h, List.mem_cons.1 h]
    rcases this with e | e
    · simp only [Prod.mk.injEq] at e
      obtain rfl := Fin.ext e.1
      obtain rfl := T.W_ok.tag e.2.1
      obtain rfl := Params.Ct.enc_injective e.2.2
      exact h₂
    · exact h₃ _ (hb.seen _ _ _ e)

include hPt in
theorem lift_evalS {j : Fin u} {t} {ct : (C.suite N).P.Ct} {w h}
    (hh : (C.suite N).H.toH (F (.inl (.inl (.ht (sks u d σ.ks j).kid t)))) = some h)
    (hw : w.Short (sks u d σ.ks j).full h ct) :
    Lift (SameL Z σ fun o f' => o.1.isSome ∧ NoTag o.2 ∧ Books (T := T) σ.ks
      (b.answer (j, T.W.tag t, Params.Ct.enc (P := P) ct)) σ.cs o.2.st f') 0
      (runF ρ Pt hT d O Z σ.ks (fcall (.inr (.inr (.eval j t ct w)))) l ψ)
      (runW O Z (b.answer (j, T.W.tag t, Params.Ct.enc (P := P) ct)) σ.cs
        (σ.run T E ρ Pt hT d κ n none (fcall (.inr (.inr (.eval j t ct w))))) ψ f) := by
  have le := b.answer_le (j, T.W.tag t, Params.Ct.enc (P := P) ct)
  obtain ⟨m, hn, hn'⟩ : ∃ m, (m = 0 ∨ l.1.st.seen.lookup ((j, t), ct) = none ∧ m = P.nMain) ∧
      (l.1.st.seen.lookup ((j, t), ct) = none → P.nMain ≤ m) := by
    by_cases e : l.1.st.seen.lookup ((j, t), ct) = none
    exacts [⟨_, .inr ⟨e, rfl⟩, fun _ => le_rfl⟩, ⟨0, .inl rfl, fun h => (e h).elim⟩]
  have tx := tix_eval (ht := fun g => F (.inl (.inl (.ht ((QPrf.keysOf (sks u d σ.ks)).kid g.1) g.2))))
    (QPrf.keysOf (sks u d σ.ks)) (i := j) (t := t) hh hw l.1.st hn'
  refine lift_run (fun k hk => le.1 ▸ hb.sub k hk) hl none
    ((fine_srv hF ht hPt tx (hn.imp_right ?_)).mono ?_)
  · rintro ⟨e, rfl⟩
    have ns := mt (hb.seen j t ct) (by simp [e])
    have := hb.paid (encG T (j, t))
    simp only [Book.answer, ns, if_false, encG, if_true, add_mul, one_mul] at *
    omega
  · intro o f' h r e
    obtain ⟨h', ⟨_, h₀, h₁, h₂, h₃⟩, h₄⟩ := h r e
    exact ⟨h₀, h', books_eval hb hn h₁ h₂ h₃ h₄⟩

variable (ρ Pt hT d O Z) in
/-- What follows the test of a request. -/
noncomputable def afterTest (ks : List (Made C N))
    (o : Option ((List ℕ × Option (Acc C N u)) × Live E u) × KetL T E κ n × Unit) :
    PMF (Option ((List ℕ × Option Bytes) × Live E u) × KetL T E κ n × Unit) :=
  o.1.elim (PMF.pure (none, o.2)) fun r => r.1.2.elim (PMF.pure (some ((r.1.1, none), r.2), o.2)) fun a =>
    (runF ρ Pt hT d O Z ks (fcall (.inr (.inr (.eval a.1 a.2.1 a.2.2.1 a.2.2.2)))) r.2 o.2.1).map
      fun o' => (o'.1.map fun x => ((r.1.1, Option.map T.W.resp x.1), x.2), o'.2)

omit hl hb in
theorem left_test (i t req sec) : runF ρ Pt hT d O Z ks
      ((transC T (pos u ks) (pubs d ks) sec id (.eval i t req)).subst toF) l ψ =
    (runF ρ Pt hT d O Z ks ((check T (Par.real T d Pt) ks i t req).subst toF) l ψ).bind
      (afterTest ρ Pt hT d O Z ks) := by
  have triv : ∀ v : List ℕ, runF ρ Pt hT d O Z ks (pure (v, (none : Option Bytes))) l ψ =
      (runF ρ Pt hT d O Z ks (pure (v, none)) l ψ).bind (afterTest ρ Pt hT d O Z ks) := fun v => by
    rw [runF_pure, runF_pure, PMF.pure_bind]; rfl
  simp only [transC, check]
  cases pos u ks i with
  | none => exact triv _
  | some j =>
    dsimp only [Option.elim]
    rcases partialInv T.W.tag t with _ | t'
    · exact triv _
    rcases partialInv T.W.req (cut req) with _ | r
    · exact triv _
    simp only [subst_bind, runF_bind]
    erw [runF_callT hF ht]
    simp only [PMF.pure_bind, Option.elim]
    cases hh : (C.suite N).H.toH (F (.inl (.inl (.ht (pubs d ks j).kid t')))) with
    | none => exact triv _
    | some h =>
      simp only [subst_bind, runF_bind, PMF.bind_bind]
      refine congrArg _ (funext ?_)
      rintro ⟨_ | ⟨_ | w, l'⟩, φ, _⟩
      · refine Eq.trans ?_ (PMF.pure_bind _ (afterTest ρ Pt hT d O Z ks)).symm; rfl
      · refine Eq.trans ?_ (PMF.pure_bind _ (afterTest ρ Pt hT d O Z ks)).symm; rfl
      · refine Eq.trans ?_ (PMF.pure_bind _ (afterTest ρ Pt hT d O Z ks)).symm
        simp only [id, subst_map, runF_map, afterTest, Option.elim]
        split_ifs with hw
        · rfl
        · erw [subst_ask, runF_long hF hh hw, PMF.pure_map]; rfl

include hk in
omit hl in
theorem fine_test (i t req) : FineM O Z b σ.cs (runM (M := M) T E ρ Pt hT d σ.ks
      ((check T (Par.real T d Pt) σ.ks i t req).subst toF) l.1) f fun o f' => ∀ r, o = some r →
    r.2 = l.1 ∧ f' = f ∧ ∀ a, r.1.2 = some a → a.1.1 = i ∧ T.W.tag a.2.1 = t ∧
      T.sch.reqId req = Params.Ct.enc (P := P) a.2.2.1 ∧ ∃ h,
      (C.suite N).H.toH (F (.inl (.inl (.ht (sks u d σ.ks a.1).kid a.2.1)))) = some h ∧
      a.2.2.2.Short (sks u d σ.ks a.1).full h a.2.2.1 := by
  simp only [check, runM]
  cases hp : pos u σ.ks i with
  | none => rintro _ ⟨⟩; exact ⟨rfl, rfl, nofun⟩
  | some j =>
    obtain ⟨rfl, -⟩ := pos_some hp
    dsimp only [Option.elim]
    rcases hx : partialInv T.W.tag t with _ | t'
    · rintro _ ⟨⟩; exact ⟨rfl, rfl, nofun⟩
    rcases hr : partialInv T.W.req (cut req) with _ | r
    · rintro _ ⟨⟩; exact ⟨rfl, rfl, nofun⟩
    simp only [subst_bind]
    refine fine_callT hF ht _ _ ?_
    cases hh : (C.suite N).H.toH (F (.inl (.inl (.ht (pubs d σ.ks j).kid t')))) with
    | none => erw [hh]; rintro _ ⟨⟩; exact ⟨rfl, rfl, nofun⟩
    | some h =>
      erw [hh]
      simp only [subst_bind]
      erw [Comp.simE_bind]
      refine .bind ((fine_noP (fun j hj => hb.cor j hj (hk j)) hb.sub (by
        erw [subst_ask]; exact Cost.ask _)).mono ?_)
      rintro (_ | ⟨_ | w, s⟩) _ ⟨rfl, e⟩
      · exact nofun
      · rintro _ ⟨⟩; exact ⟨e _ rfl, rfl, nofun⟩
      · rintro _ ⟨⟩
        refine ⟨e _ rfl, rfl, fun a e => ?_⟩
        dsimp only at e
        split_ifs at e with hw
        cases e
        exact ⟨rfl, partialInv_some hx, CtFirst.cut T.take_req hr, h, hh, hw⟩

include hk hPt in
theorem goalS_eval (i t req) : GoalS ρ Pt hT d mk O Z b f l ψ σ (.inr (.eval i t req)) := by
  unfold GoalS
  rw [run_srv]
  erw [idealCallO_eval _ O b (thinSimOf T E ρ Pt hT d κ n mk) i t req σ ψ f, left_test hF ht]
  refine Lift.map_right ?_
  erw [runI_map, PMF.bind_map]
  refine (Lift.bind (lift_run hb.sub hl _ (fine_test hF hb ht hk i t req)) (δ := 0) ?_).mono
    (fun _ _ h => h) (by simp)
  rintro ⟨_ | ⟨⟨v, a⟩, l'⟩, φ, _⟩ - ⟨⟨x, f'⟩, L⟩ - h
  · exact Lift.of_forall fun a ha _ _ => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact nofun
  obtain ⟨rfl, rfl, e₁, rfl, spec⟩ := h _ rfl
  have hb' := (congrArg (Books (T := T) σ.ks b σ.cs ·.st f') e₁).mpr hb
  have ht' := (congrArg NoTag e₁).mpr ht
  rcases a with _ | ⟨j, t', ct, w⟩
  · exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, hb', ht'⟩)
  obtain ⟨rfl, rfl, hid, h, hh, hw⟩ := spec _ rfl
  have := lift_evalS (Z := Z) (Pt := Pt) (hT := hT) (ψ := φ) (l := l')
    (σ := { σ with live := some l', acc := some (j, t', ct, w) }) hF rfl hb' ht' hPt hh hw
  dsimp only [Function.comp] at hid ⊢
  rw [if_pos Option.isSome_some, hid]
  erw [simStep_L]
  simp only [callL, Option.elim, afterTest]
  rw [runW_map]
  refine Lift.map_left (Lift.map_right (Lift.map_right (Lift.map_right (this.mono ?_ le_rfl))))
  rintro ⟨_ | ⟨r, s'⟩, φ, _⟩ ⟨⟨x, f'⟩, L⟩ h _ ⟨⟩
  obtain ⟨rfl, rfl, e₁, e₀, e₂⟩ := h _ rfl
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 e₁
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, e₀⟩
  show Books _ (b.answer (_, _, T.sch.reqId req)) _ _ _
  rw [hid]; exact e₂

end Sylvanite.Final.QPrf.TS
