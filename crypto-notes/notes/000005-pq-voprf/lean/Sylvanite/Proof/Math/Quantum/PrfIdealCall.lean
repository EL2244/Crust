import Sylvanite.Proof.Math.Quantum.PrfIdealStep
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
/-! The calls of a slim adversary, one by one. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {X : QExtractor C N u} {V : Par C N u} {M : Reg (TQ C N)} (hX : X.Physical)
  {ks : List (Made C N)} {Z zo : Outs (C.suite N) u} {H : ∀ q, R₂ C N q} {α β : Type}
  {dl cm : ℕ → ℕ → ℝ≥0∞} {Rel} (hS : X.Sound Rel dl cm)

theorem pos_some {i} {j : Fin u} (h : pos u ks i = some j) : j.1 = i ∧ (key? ks j).isSome := by
  unfold pos at h
  split_ifs at h with c
  cases h; exact ⟨rfl, c.2⟩

theorem stepR_srv (g : Srv) (b) (σ : State T X) (ψ : KetT T X M) (f) : stepR V hX H (.inr g) ((b, (σ, ψ), f), tape T Z) =
    (((tsch T).idealCallO (prfSim T X V M hX).simulator b g ((σ, ψ), f)).run (fixFn (tsch T) H)
      (tape T Z)).map fun o => (o.1.1, ((tsch T).note b g o.1.1, o.1.2), o.2) := by
  unfold stepR compose
  erw [Scheme.idealStepO, run_map, PMF.map_comp]
  rfl

theorem stepR_hash (x : Op (TR C N) M ⊕ TQ C N) (b) (σ : State T X) (ψ : KetT T X M) (f) :
    stepR V hX H (.inl x) ((b, (σ, ψ), f), tape T Z) = (runR Z H b σ.cs (σ.hash V x) ψ f).map
      fun o => (o.1.1.1.1, (b, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  unfold stepR compose
  erw [Scheme.idealStepO, run_map, simStep_hash hX, PMF.map_comp, PMF.map_comp]
  rfl

theorem runL_pure (a : α) (s : Back X) (ψ : KetT T X M) :
    runL V ks Z zo H (.pure a) s ψ = PMF.pure ((a, s), ψ, ()) := rfl

theorem runR_pure (b cs) (a : α) (ψ : KetT T X M) (f) :
    runR Z H b cs (.pure a) ψ f = PMF.pure (((a, ψ), f), tape T Z) := rfl

theorem runR_map (b cs) (c : P₅ T u (X.reg (regV T M)) α) (g : α → β) (ψ f) :
    runR Z H b cs (g <$> c) ψ f =
      (runR Z H b cs c ψ f).map fun o => (((g o.1.1.1, o.1.1.2), o.1.2), o.2) := runI_map ..

theorem runR_ask (b cs q) (ψ : KetT T X M) (f) : runR Z H b cs (ask₅ T (.inl q)) ψ f =
    PMF.pure (((H q, ψ), f), tape T Z) := runI_hash ..

theorem runR_bind (b cs) (c : P₅ T u (X.reg (regV T M)) α) (k : α → P₅ T u (X.reg (regV T M)) β) (ψ f) :
    runR Z H b cs (c >>= k) ψ f = (runR Z H b cs c ψ f).bind fun o =>
      runI (tsch T) (reg₅ T u _) H b cs (k o.1.1.1) o.1.1.2 o.1.2 o.2 := runI_bind ..

/-- The goal of each step. -/
abbrev Goal (x : (Op (TR C N) M ⊕ TQ C N) ⊕ Srv) (σ : State T X) (ψ : KetT T X M) (b : Book)
    (f : Fn) : Prop :=
  Lift (fun o o' => o.1 = o'.1 ∧ InStep σ.ks Z σ.zo o.2 o'.2) 0
    (stepL V σ.ks Z σ.zo H x (σ.tabs, σ.back, ψ)) (stepR V hX H x ((b, (σ, ψ), f), tape T Z))

variable {σ : State T X} {ψ : KetT T X M} {b : Book} {f : Fn}
  (hb : Books (T := T) σ.ks b σ.cs σ.back.2.1 f)
include hS hb

theorem goal_hash (x : Op (TR C N) M ⊕ TQ C N) : Goal (V := V) (Z := Z) (H := H) hX (.inl x) σ ψ b f := by
  unfold Goal stepL
  rw [stepR_hash, State.hash, runR_map, PMF.map_comp]
  refine Lift.map_left (Lift.map_right ((lift_noP hS hb rfl rfl (cost_front x _) ψ).mono ?_ le_rfl))
  rintro ⟨⟨a, s⟩, φ, _⟩ ⟨⟨⟨a', φ'⟩, f'⟩, L⟩ ⟨e, rfl, e₁, rfl⟩
  cases e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (congrArg (Books (T := T) σ.ks b σ.cs · f') e₁).mpr hb⟩

theorem goal_upkeep (i) : Goal (V := V) (Z := Z) (H := H) hX (.inr (.upkeep i)) σ ψ b f := by
  unfold Goal stepL
  rw [stepR_srv]
  erw [Scheme.idealCallO, simStep_srv hX]
  exact Lift.map_left (Lift.map_right (Lift.map_right
    (Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩)))

omit hS hb in
theorem fine_callP {q : PQ (C.suite N) u} {b cs f Φ} {s : Back X} (hok : s.2.2.ok = true)
    (hS : X.Sound Rel dl cm)
    (h : Fine T ks Z zo H b cs ((server (keysOf (sks u V.d ks)) q s.2.1).sim
      (sworld (M := X.reg (regV T M)) (keysOf (sks u V.d ks)) (V.sy ks) V.Pt) s.2.2) f
      fun o => Φ (o.1.1, s.1, o.1.2, o.2)) :
    Fine T ks Z zo H b cs (mid T X V ks (liftR (callP q) : PV T M _ _) s) f Φ := by
  rw [mid_callP hS]
  simp only [scall, hok, if_true]
  exact .map (.map h)

variable (hPt : ∀ p, V.Pt.grp p = (p.1, p.2.1)) (hok : σ.back.2.2.ok = true)
include hPt hok

theorem goal_corrupt (i) : Goal (V := V) (Z := Z) (H := H) hX (.inr (.corrupt i)) σ ψ b f := by
  have hk := hb.keys
  have nb : ∀ r, (tsch T).note b (.corrupt i) r = (tsch T).note b (.corrupt i) none := fun _ => rfl
  have sub : ∀ j ∈ b.corrupt, j ∈ ((tsch T).note b (.corrupt i) none).corrupt := by
    intro j hj; simp only [Scheme.note]; split_ifs <;> simp [hj]
  have same : ((tsch T).note b (.corrupt i) none).keys = b.keys ∧
      ((tsch T).note b (.corrupt i) none).cnt = b.cnt ∧
      ((tsch T).note b (.corrupt i) none).seen = b.seen := by
    simp only [Scheme.note]; split_ifs <;> simp
  unfold Goal stepL
  rw [stepR_srv]
  erw [Scheme.idealCallO, simStep_srv hX]
  simp only [pre, simCall, transC]
  rw [runL_map, runR_map]
  refine Lift.map_left (Lift.map_left (Lift.map_right (Lift.map_right (Lift.map_right ?_))))
  cases hp : pos u σ.ks i with
  | none =>
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb.cor, fun j hj => sub j (hb.sub j hj),
      same.1 ▸ hk, same.2.1 ▸ hb.paid, same.2.2 ▸ hb.seen⟩
  | some j =>
    obtain ⟨rfl, -⟩ := pos_some hp
    refine ((lift_fine (fun j hj => sub j (hb.sub j hj)) rfl rfl
      (Φ := fun o f' => (o.2.2.1.cor = j :: σ.back.2.1.cor ∧ o.2.2.1.seen = σ.back.2.1.seen) ∧
        ∀ g, paid f' g ≤ paid f g) ?_ ψ).mono ?_ le_rfl)
    · simp only [Option.elim, liftR, subst_map]
      rw [mid_map]
      refine .map (fine_callP hok hS ((fine_tix hPt (g := (j, T.W_ok.someTag.some))
        (tix_corrupt _ _ _) (.inl rfl) _).mono ?_))
      rintro o f' ⟨m, h₁, h₂⟩
      exact ⟨h₁, fun g => by have := h₂ g; simp only [ite_self] at this; omega⟩
    · rintro ⟨⟨a, s⟩, φ, _⟩ ⟨⟨⟨a', φ'⟩, f'⟩, L⟩ ⟨e, rfl, ⟨e₁, e₂⟩, e₃⟩
      cases e
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk' hm => ?_, fun k hk' => ?_, same.1 ▸ hk,
        fun g => (e₃ g).trans (same.2.1 ▸ hb.paid g), ?_⟩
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

omit hb hPt hok in
theorem runL_callT (kid t) (s : Back X) : runL V ks Z zo H (liftR (callT kid t) : PV T M _ _) s ψ =
    PMF.pure ((H (.inl (.ht kid t)), s), ψ, ()) := by
  unfold runL
  rw [mid_callT hS]
  simp [ycall, stepAt, ans, joinH, PMF.pure_map]

omit hb hPt in
theorem runL_value (j t x) : runL V ks Z zo H (liftR (callP (.value j t x)) : PV T M _ _) σ.back ψ =
    PMF.pure ((((C.suite N).H.toH (H (.inl (.ht (sks u V.d ks j).kid t)))).map
      fun _ => mixZ ks Z zo (j, t, x), σ.back), ψ, ()) := by
  unfold runL
  rw [mid_callP hS]
  simp only [scall, hok, if_true, server, QPrf.call, sim_bind, sim_ask, sworld, ycall, run_map, run_bind,
    run_ask, stepAt, PMF.pure_map, PMF.pure_bind, ans, joinH, Keys.htIn, keysOf]
  cases (C.suite N).H.toH (H (.inl (.ht (sks u V.d ks j).kid t))) <;>
    simp [sworld, ycall, stepAt, ans, PMF.pure_map]

omit hb hPt hok in
theorem runL_long {j t ct w h} {s : Back X} (hok : s.2.2.ok = true)
    (hh : (C.suite N).H.toH (H (.inl (.ht (sks u V.d ks j).kid t))) = some h)
    (hw : ¬ w.Short (sks u V.d ks j).full h ct) :
    runL V ks Z zo H (liftR (callP (.eval j t ct w)) : PV T M _ _) s ψ =
      PMF.pure ((none, s), ψ, ()) := by
  unfold runL
  rw [mid_callP hS]
  simp only [scall, hok, if_true, server, QPrf.call, sim_bind, sim_ask, sworld, ycall, run_map, run_bind,
    run_ask, stepAt, PMF.pure_map, PMF.pure_bind, ans, joinH, Keys.htIn, keysOf, hh, hw,
    not_false_eq_true]
  simp [PMF.pure_map]

omit hPt in
theorem goal_value (i t x) : Goal (V := V) (Z := Z) (H := H) hX (.inr (.value i t x)) σ ψ b f := by
  have hb' : ∀ l, Books (T := T) σ.ks { b with given := l } σ.cs σ.back.2.1 f :=
    fun _ => ⟨hb.cor, hb.sub, hb.keys, hb.paid, hb.seen⟩
  unfold Goal stepL
  rw [stepR_srv]
  erw [Scheme.idealCallO, run_bind, simStep_srv hX, PMF.bind_map]
  simp only [pre, simCall, transC]
  rw [runL_map]
  refine Lift.map_left (Lift.map_left (Lift.map_right ?_))
  cases hp : pos u σ.ks i with
  | none =>
    erw [runR_pure, PMF.pure_bind]
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb' _⟩
  | some j =>
    obtain ⟨rfl, hj⟩ := pos_some hp
    cases ht : partialInv T.W.tag t with
    | none =>
      erw [runR_pure, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb' _⟩
    | some t' =>
      obtain rfl := partialInv_some ht
      by_cases hx : 65535 ≤ x.length
      · have : partialInv T.W.input x = none := by
          cases e : partialInv T.W.input x with
          | none => rfl
          | some v => cases partialInv_some e; exact absurd hx (not_le.2 v.2)
        simp only [Option.elim, this, hx, if_true]
        erw [runR_pure, PMF.pure_bind]
        exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb' _⟩
      · obtain ⟨x', rfl⟩ : ∃ v, T.W.input v = x := ⟨⟨x, not_le.1 hx⟩, rfl⟩
        simp only [Option.elim, partialInv_left T.W_ok.input, hx, if_false, liftR, subst_map]
        erw [runL_map, runL_value hS hok, runR_map, runR_ask, PMF.pure_map, PMF.pure_map,
          PMF.pure_bind]
        cases hh : (C.suite N).H.toH (H (.inl (.ht (sks u V.d σ.ks j).kid t'))) with
        | none =>
          erw [hh]
          exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb' _⟩
        | some h =>
          have e : (Scheme.readFn (M' := rom (Q₂ C N) (R₂ C N)) (enc T (j, t', x'))).run
              (fixFn (tsch T) H) (tape T Z) = PMF.pure (encD (Z (j, t', x')), tape T Z) := by
            simp [Scheme.readFn, Model.call, fixFn, ro_of_some _ (tape_get T Z _)]
          erw [hh]
          simp only [Function.comp, Option.isSome_some, Bool.not_true, Bool.false_eq_true, if_false,
            run_map]
          erw [e, PMF.pure_map]
          refine .pure ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, hb' _⟩
          simp only [mixZ, hj, if_true]; rfl

omit hS hPt hok in
theorem books_answer {j : Fin u} {t} {ct : (C.suite N).P.Ct} {s : St (C.suite N) u} {f' n}
    (hn : n = 0 ∨ σ.back.2.1.seen.lookup ((j, t), ct) = none ∧ n = P.nMain)
    (h₁ : s.cor = σ.back.2.1.cor) (h₂ : (s.seen.lookup ((j, t), ct)).isSome)
    (h₃ : ∀ x, (σ.back.2.1.seen.lookup x).isSome → (s.seen.lookup x).isSome)
    (h₄ : ∀ g, paid f' g ≤ paid f g + if g = encG T (j, t) then n else 0) :
    Books (T := T) σ.ks (b.answer (j, T.W.tag t, Params.Ct.enc (P := P) ct)) σ.cs s f' := by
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

theorem lift_eval {j : Fin u} {t} {ct : (C.suite N).P.Ct} {w h}
    (hh : (C.suite N).H.toH (H (.inl (.ht (sks u V.d σ.ks j).kid t))) = some h)
    (hw : w.Short (sks u V.d σ.ks j).full h ct) :
    Lift (Same (Z := Z) σ fun o f' => o.1.isSome ∧ Books (T := T) σ.ks
      (b.answer (j, T.W.tag t, Params.Ct.enc (P := P) ct)) σ.cs o.2.2.1 f') 0
      (runL V σ.ks Z σ.zo H (liftR (callP (.eval j t ct w)) : PV T M _ _) σ.back ψ)
      (runR Z H (b.answer (j, T.W.tag t, Params.Ct.enc (P := P) ct)) σ.cs
        (σ.run V (liftR (callP (.eval j t ct w)))) ψ f) := by
  have le := b.answer_le (j, T.W.tag t, Params.Ct.enc (P := P) ct)
  obtain ⟨n, hn, hn'⟩ : ∃ n, (n = 0 ∨ σ.back.2.1.seen.lookup ((j, t), ct) = none ∧ n = P.nMain) ∧
      (σ.back.2.1.seen.lookup ((j, t), ct) = none → P.nMain ≤ n) := by
    by_cases e : σ.back.2.1.seen.lookup ((j, t), ct) = none
    exacts [⟨_, .inr ⟨e, rfl⟩, fun _ => le_rfl⟩, ⟨0, .inl rfl, fun h => (e h).elim⟩]
  have tx := tix_eval (ht := fun g => H ((keysOf (sks u V.d σ.ks)).htIn g)) (keysOf (sks u V.d σ.ks))
    (i := j) (t := t) hh hw σ.back.2.1 hn'
  refine lift_fine (fun k hk => le.1 ▸ hb.sub k hk) rfl rfl (fine_callP hok hS ?_) ψ
  refine (fine_tix hPt tx (hn.imp_right ?_) σ.back.2.2).mono ?_
  · rintro ⟨e, rfl⟩
    have ns := mt (hb.seen j t ct) (by simp [e])
    have := hb.paid (encG T (j, t))
    simp only [Book.answer, ns, if_false, encG, if_true, add_mul, one_mul] at *
    omega
  · rintro o f' ⟨m, ⟨h₀, h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₀, books_answer hb hn h₁ h₂ h₃ fun g => (Nat.le_add_right ..).trans (h₄ g)⟩

omit hb hPt hok in
theorem callV_keeps (st π) (s : Back X) :
    ∀ o ∈ (runL V ks Z zo H (liftR (callV st π) : PV T M _ _) s ψ).support, o.1.2.2 = s.2 := by
  have : ∀ {β} {c : Suite.QPrf.Adv (C.suite N) u (RR C N) (X.reg (regV T M)) β},
      c.Cost (weight 0 fun _ => 1) 0 → (c.sim (Y4 T X V M ks).step s.2).Ends fun o => o.2 = s.2 := by
    intro β c h
    induction c with
    | pure a => exact .pure _ rfl
    | sample p k ih => exact .sample _ _ fun x => ih x (h.of_sample x)
    | query x k ih =>
      have h := h.of_query
      refine Ends.bind (P := fun o => o.2 = s.2) ?_
        (by rintro ⟨a, _⟩ rfl; exact ih a (by simpa using h.2 a))
      rcases x with (I | q) | q
      · exact Ends.bind' _ fun _ => .pure _ rfl
      · refine Ends.bind (P := (· = s.2)) ?_ fun _ h => .pure _ h
        show Ends _ (ite _ _ _)
        by_cases k : s.2.2.ok = true
        · erw [if_pos k]; exact Ends.bind' _ fun _ => .pure _ rfl
        · erw [if_neg k]; exact .pure _ rfl
      · simp [weight] at h
  refine Ends.support (P := fun o : _ × Back X => o.2.2 = s.2) ?_ _ _
  unfold mid
  simp only [liftR, callV, subst_ask, sim_ask]
  exact (this (silent (hS.ver _ _ _ _ _) (Nat.zero_le _) _)).bind fun _ h => .pure _ h

variable (V Z H) in
/-- What follows the test of a request. -/
noncomputable def afterCheck (ks : List (Made C N)) (zo : Outs (C.suite N) u)
    (o : ((List ℕ × Option (Acc C N u)) × Back X) × KetT T X M × Unit) :
    PMF (((List ℕ × Option Bytes) × Back X) × KetT T X M × Unit) :=
  o.1.1.2.elim (PMF.pure (((o.1.1.1, none), o.1.2), o.2)) fun a =>
    (runL V ks Z zo H (liftR (callP (.eval a.1 a.2.1 a.2.2.1 a.2.2.2)) : PV T M _ _) o.1.2 o.2.1).map
      fun o' => (((o.1.1.1, Option.map T.W.resp o'.1.1), o'.1.2), o'.2)

omit hb hPt hok in
theorem left_eval (i t req) {s : Back X} (hok : s.2.2.ok = true) (sec) :
    runL V ks Z zo H (liftR (transC T (pos u ks) (pubs V.d ks) sec id (.eval i t req)) : PV T M _ _) s ψ =
      (runL V ks Z zo H (liftR (check T V ks i t req)) s ψ).bind (afterCheck V Z H ks zo) ∧
    ∀ o ∈ (runL V ks Z zo H (liftR (check T V ks i t req) : PV T M _ _) s ψ).support,
      o.1.2.2.2.ok = true ∧ ∀ a, o.1.1.2 = some a → a.1.1 = i ∧ T.W.tag a.2.1 = t ∧
        (tsch T).reqId req = Params.Ct.enc (P := P) a.2.2.1 ∧ ∃ h,
        (C.suite N).H.toH (H (.inl (.ht (sks u V.d ks a.1).kid a.2.1))) = some h ∧
        a.2.2.2.Short (sks u V.d ks a.1).full h a.2.2.1 := by
  have triv : ∀ l : List ℕ, runL V ks Z zo H (.pure (l, none) : PV T M _ (_ × Option Bytes)) s ψ =
      (runL V ks Z zo H (.pure (l, none)) s ψ).bind (afterCheck V Z H ks zo) ∧
      ∀ o ∈ (runL V ks Z zo H (.pure (l, none) : PV T M _ (_ × Option (Acc C N u))) s ψ).support,
        o.1.2.2.2.ok = true ∧ o.1.1.2 = none := fun l => by
    simp only [runL_pure, PMF.pure_bind, PMF.mem_support_pure_iff]
    exact ⟨rfl, by rintro _ rfl; exact ⟨hok, rfl⟩⟩
  have triv' := fun l => (triv l).imp_right fun h o ho => (h o ho).imp_right fun e =>
    show ∀ a, o.1.1.2 = some a → a.1.1 = i ∧ T.W.tag a.2.1 = t ∧
        (tsch T).reqId req = Params.Ct.enc (P := P) a.2.2.1 ∧ ∃ h,
        (C.suite N).H.toH (H (.inl (.ht (sks u V.d ks a.1).kid a.2.1))) = some h ∧
        a.2.2.2.Short (sks u V.d ks a.1).full h a.2.2.1 from fun a e' => by rw [e] at e'; cases e'
  simp only [transC, check]
  cases hp : pos u ks i with
  | none => exact triv' _
  | some j =>
    obtain ⟨rfl, hj⟩ := pos_some hp
    dsimp only [Option.elim]
    rcases ht : partialInv T.W.tag t with _ | t'
    · exact triv' _
    rcases hr : partialInv T.W.req (cut req) with _ | r
    · exact triv' _
    simp only [liftR, subst_bind, runL_bind]
    erw [runL_callT hS]
    simp only [PMF.pure_bind]
    cases hh : (C.suite N).H.toH (H (.inl (.ht (pubs V.d ks j).kid t'))) with
    | none => exact triv' _
    | some h =>
      simp only [subst_bind, runL_bind, PMF.bind_bind]
      refine ⟨bind_congr_support _ fun o ho => ?_, fun o ho => ?_⟩
      · have ok : o.1.2.2.2.ok = true := (congrArg (·.2.ok) (callV_keeps hS _ _ _ o ho)).trans hok
        obtain ⟨⟨_ | w, s'⟩, φ, _⟩ := o
        · refine Eq.trans ?_ (PMF.pure_bind _ (afterCheck V Z H ks zo)).symm; rfl
        · refine Eq.trans ?_ (PMF.pure_bind _ (afterCheck V Z H ks zo)).symm
          simp only [id, subst_map, runL_map, afterCheck]
          split_ifs with hw
          · rfl
          · erw [runL_long hS ok hh hw, PMF.pure_map]; rfl
      · obtain ⟨o₁, h₁, h₂⟩ := (PMF.mem_support_bind_iff ..).1 ho
        have ok : o₁.1.2.2.2.ok = true := (congrArg (·.2.ok) (callV_keeps hS _ _ _ o₁ h₁)).trans hok
        obtain ⟨⟨_ | w, s'⟩, φ, _⟩ := o₁ <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 h₂
        · exact ⟨ok, fun a e => by cases e⟩
        · refine ⟨ok, fun a e => ?_⟩
          dsimp only at e
          split_ifs at e with hw
          cases e
          exact ⟨rfl, partialInv_some ht, CtFirst.cut T.take_req hr, h, hh, hw⟩

omit hS hb hPt hok in
theorem cost_check (i t req) :
    (liftR (check T V ks i t req) : PV T M _ _).Cost (weight 0 wP) 0 := by
  refine Cost.liftR (w := weight 0 wP) ?_
  unfold check
  cases pos u ks i; · exact .pure ..
  dsimp only [Option.elim]
  split
  · refine (Cost.ask _).bind (m := 0) fun _ => ?_
    split
    · refine (Cost.ask _).bind (m := 0) fun _ => ?_
      split <;> exact .pure ..
    · exact .pure ..
  · exact .pure ..

omit hS hb hPt hok in
theorem respond_run {a : Acc C N u} (ha : σ.acc = some a) (i t req) :
    ((tsch T).simStepO (prfSim T X V M hX).simulator b (.inr (.respond i t req)) ((σ, ψ), f)).run
      (fixFn (tsch T) H) (tape T Z) =
    (runR Z H b σ.cs (σ.run V (liftR (callP (.eval a.1 a.2.1 a.2.2.1 a.2.2.2)))) ψ f).map fun o =>
      (((Option.map T.W.resp o.1.1.1.1).getD [], (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  rw [simStep_srv hX]
  simp only [simCall, ha, Option.elim]
  rw [runR_map, PMF.map_comp]; rfl

omit hS hb hPt hok in
theorem eval_run (i t req) :
    ((tsch T).idealCallO (prfSim T X V M hX).simulator b (.eval i t req) ((σ, ψ), f)).run
      (fixFn (tsch T) H) (tape T Z) =
    (runR Z H b σ.cs (σ.run V (liftR (check T V σ.ks i t req))) ψ f).bind fun o =>
      if o.1.1.1.1.2.isSome then
        (((tsch T).simStepO (prfSim T X V M hX).simulator (b.answer (i, t, (tsch T).reqId req))
          (.inr (.respond i t req)) (({ o.1.1.1.2 with acc := o.1.1.1.1.2 }, o.1.1.2), o.1.2)).run
          (fixFn (tsch T) H) o.2).map fun o' => (((o.1.1.1.1.1, some o'.1.1), o'.1.2), o'.2)
      else PMF.pure (((o.1.1.1.1.1, none), ({ o.1.1.1.2 with acc := o.1.1.1.1.2 }, o.1.1.2), o.1.2), o.2) := by
  refine (idealCallO_eval _ H b (prfSim T X V M hX) i t req σ ψ f _).trans ?_
  refine (congrArg (PMF.bind · _) (runR_map b σ.cs (σ.run V (liftR (check T V σ.ks i t req))) _ ψ f)).trans ?_
  exact PMF.bind_map _ _ _

theorem goal_eval (i t req) : Goal (V := V) (Z := Z) (H := H) hX (.inr (.eval i t req)) σ ψ b f := by
  obtain ⟨e, spec⟩ := left_eval (V := V) (Z := Z) (zo := σ.zo) (H := H) (ψ := ψ) (ks := σ.ks) hS i t req
    hok (secs u σ.ks)
  unfold Goal stepL
  rw [stepR_srv, eval_run]
  simp only [pre]
  rw [runL_map, e]
  refine Lift.map_left (Lift.map_left (Lift.map_right ?_))
  refine (Lift.bind (lift_noP hS hb rfl rfl (cost_check i t req) ψ) (δ := 0) ?_).mono
    (fun _ _ h => h) (by simp)
  rintro ⟨⟨⟨l, a⟩, s⟩, φ, _⟩ ho ⟨⟨⟨a', φ'⟩, f'⟩, L⟩ - ⟨e, rfl, e₁, rfl⟩
  cases e
  obtain ⟨ok, spec⟩ := spec _ ho
  have hb' := (congrArg (Books (T := T) σ.ks b σ.cs · f') e₁).mpr hb
  rcases a with _ | ⟨j, t', ct, w⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb'⟩
  obtain ⟨rfl, rfl, hid, h, hh, hw⟩ := spec _ rfl
  have := lift_eval (V := V) (Z := Z) (H := H) (ψ := φ)
    (σ := { σ with back := s, acc := some (j, t', ct, w) }) hS hb' hPt ok hh hw
  dsimp only at hid ⊢
  rw [if_pos Option.isSome_some, hid, respond_run hX (a := (j, t', ct, w)) rfl]
  refine Lift.map_left (Lift.map_right (Lift.map_right (this.mono ?_ le_rfl)))
  rintro ⟨⟨r, s'⟩, φ, _⟩ ⟨⟨⟨a', φ'⟩, f'⟩, L⟩ ⟨e, rfl, e₁, e₂⟩
  cases e
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 e₁
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  show Books _ (b.answer (_, _, (tsch T).reqId req)) _ _ _
  rw [hid]; exact e₂

end Sylvanite.Final.QPrf
