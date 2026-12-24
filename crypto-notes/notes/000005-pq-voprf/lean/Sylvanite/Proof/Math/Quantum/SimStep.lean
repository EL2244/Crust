import Sylvanite.Proof.Math.Quantum.SimTix
import Sylvanite.Proof.Math.Quantum.SimOuter
/-! One call of a slim adversary in game R4 on strings and in the ideal world. -/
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

abbrev Live (E : (C.suite N).cl.Thin) (u : ℕ) := Kept (N := N) u × Log (In E u) (InR E u)

variable (ρ Pt hT d κ n) in
/-- A program of the front on the list; `none` if it gives up. -/
noncomputable def flatL (ks : List (Made C N)) (c : FProg C N u M α) (l : Live E u) :
    OnL T E κ n (Option (α × Live E u)) :=
  (fun o => o.bind fun o => o.1.map fun r => (r.1, r.2, o.2)) <$>
    MProg.onList κ n (runM T E ρ Pt hT d ks c l.1) l.2

variable (ρ Pt hT d O Z) in
noncomputable def runF (ks : List (Made C N)) (c : FProg C N u M α) (l : Live E u)
    (ψ : KetL T E κ n) := runP O Z (flatL ρ Pt hT d κ n ks c l) ψ

variable {ks : List (Made C N)} {l : Live E u} {ψ : KetL T E κ n} {σ : Thinned u E}

theorem runF_pure (a : α) : runF ρ Pt hT d O Z ks (pure a) l ψ = PMF.pure (some (a, l), ψ, ()) := rfl

theorem runF_bind (c : FProg C N u M α) (k : α → FProg C N u M β) :
    runF ρ Pt hT d O Z ks (c >>= k) l ψ = (runF ρ Pt hT d O Z ks c l ψ).bind fun o =>
      o.1.elim (PMF.pure (none, o.2)) fun r => runF ρ Pt hT d O Z ks (k r.1) r.2 o.2.1 := by
  simp only [runF, flatL, runM, runP_map]
  erw [Comp.simE_bind, onList_bind, runP_bind, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | ⟨_ | r, L⟩, φ, _⟩
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · rfl

theorem runF_map (c : FProg C N u M α) (g : α → β) : runF ρ Pt hT d O Z ks (g <$> c) l ψ =
    (runF ρ Pt hT d O Z ks c l ψ).map fun o => (o.1.map fun r => (g r.1, r.2), o.2) := by
  refine (runF_bind c _).trans (congrArg _ (funext ?_))
  rintro ⟨_ | r, φ, _⟩ <;> rfl

theorem runF_call (x : FQ C N u M) : runF ρ Pt hT d O Z ks (fcall x) l ψ =
    (runP O Z (MProg.onList κ n (stepM T E (keysOf (sks u d ks)) (symsOf (sks u d ks)) ρ Pt hT
      (ctxOf (pubs (u := u) d ks)) x l.1) l.2) ψ).map fun o =>
      (o.1.bind fun o => o.1.map fun r => (r.1, r.2, o.2), o.2) := by
  simp only [runF, flatL, runM, runP_map, fcall]
  erw [Comp.simE_ask]

theorem runP_strs {c : Comp Bytes (RB Bytes Block) α} {a} (h : c.val O = some a)
    (k : α → SimM T u E M β) (L) : runP O Z (MProg.onList κ n (strs T E c >>= k) L) ψ =
      runP O Z (MProg.onList κ n (k a) L) ψ := by
  induction c with
  | pure a => cases h; rfl
  | sample => cases h
  | query q k ih => exact (runP_call ..).trans (ih _ h)

/-- What a program of the simulator leaves, against the same program in game R4. -/
def SameL (Z : Outs (C.suite N) u) (σ : Thinned u E) (Φ : α × Kept (N := N) u → Fn → Prop)
    (o : Option (α × Live E u) × KetL T E κ n × Unit)
    (o' : (((α × Thinned u E) × KetL T E κ n) × Fn) × Table) : Prop :=
  ∀ r, o.1 = some r → o'.1.1 = ((r.1, { σ with live := some r.2 }), o.2.1) ∧ o'.2 = tape T Z ∧
    Φ (r.1, r.2.1) o'.1.2

theorem lift_run (hc : ∀ i ∈ cs, i ∈ b.corrupt) (hl : σ.live = some l) {c : FProg C N u M α} (a)
    {Φ : α × Kept (N := N) u → Fn → Prop} (h : FineM O Z b cs (runM T E ρ Pt hT d σ.ks c l.1) f
      fun o f' => ∀ r, o = some r → Φ r f') :
    Lift (SameL Z σ Φ) 0 (runF ρ Pt hT d O Z σ.ks c l ψ)
      (runW O Z b cs (σ.run T E ρ Pt hT d κ n a c) ψ f) := by
  simp only [Thinned.run, hl, Option.elim, runF, flatL, runP_map, runW_map]
  refine Lift.map_left (Lift.map_right ((h.lift hc l.2 ψ).mono ?_ le_rfl))
  rintro ⟨_ | ⟨_ | r, L⟩, φ, _⟩ ⟨⟨⟨x, φ'⟩, f'⟩, L'⟩ h _ ⟨⟩
  obtain ⟨e, e', h⟩ := h _ rfl
  cases e
  exact ⟨rfl, e', h _ rfl⟩

variable (T E κ n) in
abbrev SW := (Book × (Thinned u E × KetL T E κ n) × Fn) × Table

variable (ρ Pt hT d mk O) in
noncomputable def stepW (x : (Op (TR C N) (regS C N M) ⊕ TQ C N) ⊕ Srv) (s : SW T E κ n) :
    PMF (SumR (SumR OpR (TR C N)) (Srv.Ans ℕ) x × SW T E κ n) :=
  compose (T.sch.idealStepO (thinSimOf T E ρ Pt hT d κ n mk).simulator) (fixFn T.sch O) x s

structure InS (Z : Outs (C.suite N) u) (ks : List (Made C N)) (l : Live E u) (ψ : KetL T E κ n)
    (s : SW T E κ n) : Prop where
  hks : s.1.2.1.1.ks = ks
  live : s.1.2.1.1.live = some l
  ket : s.1.2.1.2 = ψ
  htape : s.2 = tape T Z
  books : Books (T := T) ks s.1.1 s.1.2.1.1.cs l.1.st s.1.2.2
  tag : NoTag l.1

variable (ρ Pt hT d mk O Z b f l ψ σ) in
abbrev GoalS (x : (Op (RB Bytes Block) M ⊕ TQ C N) ⊕ Srv) : Prop :=
  Lift (fun o o' => ∀ r, o.1 = some r → r.1 = o'.1 ∧ InS Z σ.ks r.2 o.2.1 o'.2) 0
    (runF ρ Pt hT d O Z σ.ks (frontF T (pos u σ.ks) (pubs d σ.ks) (secs u σ.ks) x) l ψ)
    ((upStr _ x).run (stepW ρ Pt hT d mk O) ((b, (σ, ψ), f), tape T Z))

theorem simStep_L (q : SimQ) : (T.sch.simStepO (thinSimOf T E ρ Pt hT d κ n mk).simulator b (.inr q)
      ((σ, ψ), f)).run (fixFn T.sch O) (tape T Z) =
    (runW O Z b σ.cs (callL T E ρ Pt hT d κ n mk q σ) ψ f).map fun o =>
      ((o.1.1.1.1, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) :=
  simStepO_srv _ O b (thinSimOf T E ρ Pt hT d κ n mk) q σ ψ f _

theorem run_srv (g : Srv) : (upStr (M := M) _ (.inr g)).run (stepW ρ Pt hT d mk O) ((b, (σ, ψ), f), tape T Z) =
    ((T.sch.idealCallO (thinSimOf T E ρ Pt hT d κ n mk).simulator b g ((σ, ψ), f)).run (fixFn T.sch O)
      (tape T Z)).map fun o => (o.1.1, (T.sch.note b g o.1.1, o.1.2), o.2) := by
  simp only [upStr, liftR, subst_ask, run_ask, stepW, compose, Scheme.idealStepO, run_map]
  erw [PMF.map_comp]; rfl

theorem born_equiv {W : Type} [Fintype W] [DecidableEq W] (I J : Instr W) (e : Fin I.n ≃ Fin J.n)
    (h : ∀ i, I.K i = J.K (e i)) (φ : Ket W) :
    (I.born φ).map (fun o => (e o.1, o.2)) = J.born φ := by
  have : ∀ p q, (PMF.ofFintype (fun i => ENNReal.ofReal (∑ w, ‖(I.K i).mulVec φ.1 w‖ ^ 2)) p).map e =
      PMF.ofFintype (fun i => ENNReal.ofReal (∑ w, ‖(J.K i).mulVec φ.1 w‖ ^ 2)) q := fun p q => by
    ext j
    refine (PMF.map_apply ..).trans ((tsum_eq_single (e.symm j) fun i hi =>
      if_neg fun x => hi (by simp [x])).trans ?_)
    simp [h]
  simp only [Instr.born]
  rw [← this, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun i => by simp [h])

noncomputable local instance : DecidableEq (regL T E κ n).W := Reg.dec _

theorem born_list (I : Instr M.W) (L) : runP O Z (MProg.onList κ n
      (opM T E (.act (M := M.on _) I)) L) ψ =
    ((I.onLeft (eL T E κ n)).born ψ).map
      fun o => (some (o.1, L), o.2, ()) := by
  erw [onList_query, ← born_equiv (Instr.ofLin (B := (regL T E κ n).W) (fun j : Fin I.n =>
    sonW (M := regH T u E M) ((I.onLeft (Equiv.refl _)).K j)) ?h) (I.onLeft (eL T E κ n)) (Fintype.equivFin (Fin I.n)).symm,
    PMF.map_comp]
  · simp only [runP, compileM, run_bind]
    erw [CProg.runS_map, run_map, show (cop (RY := OutR N u) _).runS (M := regH T u E M) κ n =
      COp.runS (M := regH T u E M) κ n _ from Comp.subst_ask ..]
    simp only [COp.runS, perform]
    erw [run_query, PMF.bind_bind]
    simp only [stepAt, opAt]
    erw [PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun o => ?_)
    exact PMF.pure_bind ..
  · intro i
    show _ = onLeft (listE κ n) _
    rw [onLeft_listE]
    refine LinearMap.toMatrix'.symm.injective (LinearMap.ext fun φ => ?_)
    erw [LinearEquiv.symm_apply_apply]
    exact (onList_mulVec _).symm

variable (hl : σ.live = some l) (hb : Books (T := T) σ.ks b σ.cs l.1.st f) (ht : NoTag l.1)
  (hk : ∀ j : Fin u, (key? σ.ks j).isSome)
include hl hb ht hk

omit ht in
theorem lift_free {c : FProg C N u M α} (h : c.Cost wSrv 0) (a) :
    Lift (SameL Z σ fun o f' => o.2 = l.1 ∧ f' = f) 0 (runF ρ Pt hT d O Z σ.ks c l ψ)
      (runW O Z b σ.cs (σ.run T E ρ Pt hT d κ n a c) ψ f) :=
  lift_run hb.sub hl a ((fine_noP (fun j hj => hb.cor j hj (hk j)) hb.sub h).mono
    fun _ _ e r er => ⟨e.2 r er, e.1⟩)

theorem goalS_hash (x) : GoalS ρ Pt hT d mk O Z b f l ψ σ (.inl x) := by
  have fin : ∀ {γ} (o : Option (γ × Live E u) × KetL T E κ n × Unit) o',
      SameL Z σ (fun o f' => o.2 = l.1 ∧ f' = f) o o' → ∀ r, o.1 = some r → r.1 = o'.1.1.1.1 ∧
        InS Z σ.ks r.2 o.2.1 ((b, (o'.1.1.1.2, o'.1.1.2), o'.1.2), o'.2) := by
    rintro γ o ⟨⟨x, f'⟩, L⟩ h r e
    obtain ⟨rfl, rfl, e₁, rfl⟩ := h r e
    exact ⟨rfl, rfl, rfl, rfl, rfl, (congrArg (Books (T := T) σ.ks b σ.cs ·.st f') e₁).mpr hb,
      (congrArg NoTag e₁).mpr ht⟩
  unfold GoalS
  rcases x with (I | q) | q <;>
    simp only [upStr, upOp, liftL, subst_ask, run_ask, stepW, compose, Scheme.idealStepO, run_map, frontF]
  · erw [simStepO_act _ _ _ _ _ _ _ _ _ rfl, runF_call]
    simp only [stepM]
    erw [onList_bind, runP_bind, born_list, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.map_comp]
    refine Lift.bind_same _ fun o _ => ?_
    erw [PMF.pure_map]
    refine .pure ?_
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, hl, rfl, rfl, hb, ht⟩
  · erw [simStepO_query]
    refine Lift.map_right (Lift.map_right (Lift.map_right ?_))
    have := lift_free (O := O) (Z := Z) (ρ := ρ) (Pt := Pt) (hT := hT) (d := d) (ψ := ψ) hl hb hk
      (c := fcall (.inl (.inl (.query q)))) (Cost.ask _) ()
    simp only [thinSimOf]
    erw [runI_map, down_query]
    exact Lift.map_right (this.mono (fun o o' h r e => ⟨trivial, (fin o o' h r e).2⟩) le_rfl)
  · erw [simStepO_hash]
    refine Lift.map_right (Lift.map_right (Lift.map_right ?_))
    exact (lift_free hl hb hk (c := fcall (.inl (.inr q))) (Cost.ask _) _).mono fin le_rfl

end Sylvanite.Final.QPrf.TS
