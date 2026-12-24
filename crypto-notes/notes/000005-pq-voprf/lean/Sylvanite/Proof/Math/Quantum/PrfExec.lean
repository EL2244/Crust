import Sylvanite.Spec.Final.QuantumSim
import Sylvanite.Proof.Math.Final.IdealFn
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Quantum.PrfTape
/-! Programs of a quantum simulator in the ideal world, on a fixed hash function. -/
open ENNReal
namespace Sylvanite.Final
open Quantum Model
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {M : Reg Q}
  {Leak : Type} (S : Scheme Q R Leak) (X : Reg (Q' ⊕ Triple)) (H : ∀ q, R' q) {α β : Type}

/-- The function `H` beside the lazily sampled random function. -/
noncomputable def fixFn : ∀ y : ((rom Q' R').E ⊕ Q') ⊕ Triple, Table →
    PMF (SumR (SumR (rom Q' R').RE R') (fun _ => Bytes) y × Table)
  | .inl (.inl e), _ => Empty.elim e
  | .inl (.inr q), L => PMF.pure (H q, L)
  | .inr p, L => ro (fun _ => S.out) p L

theorem run_hon_ask (q : Q') (L) : (alone (hon (ask q)) : FnProg (rom Q' R') _).run (fixFn S H) L =
    PMF.pure (H q, L) := run_ask ..

variable (R') in
abbrev SimP := Quantum.Prog (SimR R') X (Q' ⊕ Triple) (SimR R')

/-- `QSim.exec`, for a register. -/
noncomputable def execR (cs : List ℕ) {α} (c : SimP R' X α) (ψ : Ket X.W) :
    (rom Q' R').Adv Triple (fun _ => Option Bytes) (α × Ket X.W) :=
  (c.sim (Quantum.step fun
    | .inl q => Comp.ask (R := SimR R') (.inl q)
    | .inr p => if p.1 ∈ cs then Comp.ask (R := SimR R') (.inr p) else pure none) ψ).subst simAsk

variable (b : Book) (cs : List ℕ)

noncomputable def runI (c : SimP R' X α) (ψ : Ket X.W) (f : Fn) (L : Table) :=
  (wrap (S.limitedO b) (execR X cs c ψ) f).run (fixFn S H) L

theorem runI_pure (a : α) (ψ f L) : runI S X H b cs (.pure a) ψ f L = PMF.pure (((a, ψ), f), L) := rfl

theorem runI_bind (c : SimP R' X α) (k : α → SimP R' X β) (ψ f L) : runI S X H b cs (c >>= k) ψ f L =
    (runI S X H b cs c ψ f L).bind fun o => runI S X H b cs (k o.1.1.1) o.1.1.2 o.1.2 o.2 := by
  simp only [runI, execR, sim_bind, subst_bind, wrap_bind, run_bind]

theorem runI_map (c : SimP R' X α) (k : α → β) (ψ f L) : runI S X H b cs (k <$> c) ψ f L =
    (runI S X H b cs c ψ f L).map fun o => (((k o.1.1.1, o.1.1.2), o.1.2), o.2) :=
  runI_bind S X H b cs c _ ψ f L

theorem runI_coin (p : PMF α) (ψ f L) :
    runI S X H b cs (coin p) ψ f L = p.map fun a => (((a, ψ), f), L) := by
  simp [runI, execR, PMF.map_comp, Function.comp_def]

theorem runI_act (I : Instr X.W) (ψ f L) :
    runI S X H b cs (ask (R := SumR OpR (SimR R')) (.inl (.act I))) ψ f L =
      (I.born ψ).map fun o => ((o, f), L) := by
  simp [runI, execR, Quantum.step, PMF.map_comp, Function.comp_def]

theorem runI_hash (q : Q') (ψ f L) :
    runI S X H b cs (ask (R := SumR OpR (SimR R')) (.inr (.inl q))) ψ f L =
      PMF.pure (((H q, ψ), f), L) := by
  simp [runI, execR, Quantum.step, simAsk, run_hon_ask, PMF.pure_map]

variable {b} in
theorem run_limitedO {p : Triple} {f f' : Fn} {L : Table} {y} (hL : L.get p = some y)
    (h : S.limitedO (M' := rom Q' R') b p f = (some ·, f') <$> Scheme.readFn p) :
    (S.limitedO (M' := rom Q' R') b p f).run (fixFn S H) L = PMF.pure ((some y, f'), L) := by
  rw [h]; simp [Scheme.readFn, call, fixFn, ro_of_some _ hL, PMF.pure_map]

variable {b} in
theorem runI_fn {p : Triple} {f f' : Fn} {L : Table} {y} (hL : L.get p = some y)
    (h : S.limitedO (M' := rom Q' R') b p f = (some ·, f') <$> Scheme.readFn p) (ψ) :
    runI S X H b cs (ask (R := SumR OpR (SimR R')) (.inr (.inr p))) ψ f L =
      PMF.pure (((some y, ψ), f'), L) := by
  simp [runI, execR, Quantum.step, simAsk, run_limitedO S H hL h, PMF.pure_map]

/-- What a superposition query finds. -/
def visible (L : Table) : ∀ q, SimR R' q
  | .inl q => H q
  | .inr p => if p.1 ∈ cs then L.get p else none

variable {b cs} in
theorem runI_query (hc : ∀ i ∈ cs, i ∈ b.corrupt) {L : Table}
    (hL : ∀ p, .inr p ∈ X.D → L.get p ≠ none) (q : Query (SimR R') X) (ψ f) :
    runI S X H b cs (ask (R := SumR OpR (SimR R')) (.inl (.query q))) ψ f L =
      PMF.pure ((((), ψ.perm (q.σ (visible H cs L))), f), L) := by
  have key : ∀ l : List (Q' ⊕ Triple), (∀ p, .inr p ∈ l → L.get p ≠ none) → ∃ H' : ∀ q, SimR R' q,
      (wrap (S.limitedO b) ((readAll (R := SimR R') (fun
        | .inl q => Comp.ask (R := SimR R') (.inl q)
        | .inr p => if p.1 ∈ cs then Comp.ask (R := SimR R') (.inr p) else pure none) l).subst simAsk)
        f).run (fixFn S H) L = PMF.pure ((H', f), L) ∧ ∀ q ∈ l, H' q = visible H cs L q := by
    intro l hl
    induction l with
    | nil => exact ⟨_, rfl, by simp⟩
    | cons x l ih =>
      obtain ⟨H', e, h⟩ := ih fun p hp => hl p (by simp [hp])
      simp only [pure_def] at e
      refine ⟨Function.update H' x (visible H cs L x), ?_, fun y hy => ?_⟩
      · simp only [readAll, subst_bind, wrap_bind, run_bind]
        rcases x with x | p
        · simp [simAsk, run_hon_ask, PMF.pure_map, e, visible]
        by_cases hp : p.1 ∈ cs
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hl p (by simp))
          have := run_limitedO S H (b := b) (f := f) (f' := f) hy (if_pos (.inl (hc _ hp)))
          simp [hp, simAsk, this, e, visible, hy]
        · simp [hp, e, visible]
      · by_cases e : y = x
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h y ((List.mem_cons.1 hy).resolve_left e)
  obtain ⟨H', e, h⟩ := key X.D.toList fun p hp => hL p (Finset.mem_toList.1 hp)
  simp only [runI, execR, sim_ask, Quantum.step, subst_map, wrap_map, run_map]
  refine (congrArg (PMF.map _) e).trans ?_
  rw [PMF.pure_map, q.σ_congr fun x hx => h x (Finset.mem_toList.2 hx)]

variable (Y : QSim R R' M Leak)

theorem simStepO_srv (q : SimQ) (σ ψ f L) :
    (S.simStepO Y.simulator b (.inr q) ((σ, ψ), f)).run (fixFn S H) L =
      (runI S Y.reg H b (Y.corrupt σ) (Y.call (.inr q) σ) ψ f L).map fun o =>
        ((o.1.1.1.1, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  simp only [Scheme.simStepO, QSim.simulator, run_map]
  erw [wrap_map, run_map, PMF.map_comp]
  rfl

theorem simStepO_hash (q : Q) (σ ψ f L) :
    (S.simStepO Y.simulator b (.inl (.inr q)) ((σ, ψ), f)).run (fixFn S H) L =
      (runI S Y.reg H b (Y.corrupt σ) (Y.call (.inl q) σ) ψ f L).map fun o =>
        ((o.1.1.1.1, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  simp only [Scheme.simStepO, QSim.simulator, run_map]
  erw [wrap_map, run_map, PMF.map_comp]
  rfl

theorem simStepO_query (q : Query R M) (σ ψ f L) :
    (S.simStepO Y.simulator b (.inl (.inl (.query q))) ((σ, ψ), f)).run (fixFn S H) L =
      (runI S Y.reg H b (Y.corrupt σ) (Y.query q σ) ψ f L).map fun o =>
        (((), (o.1.1.1, o.1.1.2), o.1.2), o.2) := by
  simp only [Scheme.simStepO, QSim.simulator, run_map]
  erw [wrap_map, run_map, PMF.map_comp]
  rfl

theorem simStepO_act (I : Instr M.W) (σ ψ f L) (h : Y.wake σ = pure σ) :
    (S.simStepO Y.simulator b (.inl (.inl (.act I))) ((σ, ψ), f)).run (fixFn S H) L =
      ((I.onLeft Y.e).born ψ).map fun o => ((o.1, (σ, o.2), f), L) := by
  simp only [Scheme.simStepO, QSim.simulator, run_map, h]
  erw [wrap_bind, pure_bind', wrap_map, wrap_coin]
  simp only [run_map, run_coin, PMF.map_comp]
  rfl

theorem idealCallO_eval (i t req σ ψ f L) :
    (S.idealCallO Y.simulator b (.eval i t req) ((σ, ψ), f)).run (fixFn S H) L =
      (runI S Y.reg H b (Y.corrupt σ) (Y.call (.inr (.accept i t req)) σ) ψ f L).bind fun o =>
        if o.1.1.1.1.2 then ((S.simStepO Y.simulator (b.answer (i, t, S.reqId req))
          (.inr (.respond i t req)) ((o.1.1.1.2, o.1.1.2), o.1.2)).run (fixFn S H) o.2).map
            fun o' => (((o.1.1.1.1.1, some o'.1.1), o'.1.2), o'.2)
        else PMF.pure (((o.1.1.1.1.1, none), (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  rw [Scheme.idealCallO, run_bind, simStepO_srv]
  erw [PMF.bind_map]
  refine congrArg _ (funext ?_)
  rintro ⟨⟨⟨⟨⟨l, _ | _⟩, s⟩, φ⟩, f⟩, L⟩
  · rfl
  · exact run_map ..

/-- The random function inside, the hash function outside. -/
noncomputable def keepH : ∀ y : ((rom Q' R').E ⊕ Q') ⊕ Triple, Table →
    Comp Q' R' (SumR (SumR (rom Q' R').RE R') (fun _ => Bytes) y × Table)
  | .inl (.inl e), _ => Empty.elim e
  | .inl (.inr q), L => (·, L) <$> ask q
  | .inr p, L => coin (ro (fun _ => S.out) p L)

theorem mean_lazyFn {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] {e : I → Triple}
    (he : e.Injective) {d : A → Bytes} (hd : S.out = (PMF.uniformOfFintype A).map d)
    (c : FnProg (rom Q' R') α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun H => Ex (PMF.uniformOfFintype (I → A)) fun Z =>
        Ex (c.run (fixFn S H) (tapeLog e d Z Finset.univ.toList)) fun o => g o.1)
      (Ex (c.run (S.lazyFn (rom Q' R')) ([], [])) fun o => g o.1) := by
  have k : ∀ L, Sylvanite.out (fun _ => S.out) (Prod.fst <$> c.sim (keepR (rom Q' R').step) []) L =
      (c.run (S.lazyFn (rom Q' R')) ([], L)).map Prod.fst := fun L => by
    rw [Sylvanite.out, run_map]
    erw [run_keepR, PMF.map_comp, PMF.map_comp]; rfl
  have k' : ∀ L, Sylvanite.out (unif R') (Prod.fst <$> c.sim (keepH S) L) [] =
      (c.run (S.lazyFn (rom Q' R')) ([], L)).map Prod.fst := fun L => by
    rw [Sylvanite.out, run_map, run_sim, PMF.map_comp, PMF.map_comp]
    refine (congrArg _ (run_map_state' (h := S.lazyFn (rom Q' R')) Prod.swap ?_ c ([], L)).symm).trans
      (PMF.map_comp _ _ _)
    rintro ((e | q) | p) s
    · exact e.elim
    · simp only [compose, keepH, run_map, run_ask, PMF.map_comp]
      exact PMF.map_comp _ _ _
    · simp only [compose, keepH, run_coin, PMF.map_comp]
      exact PMF.map_comp _ _ _
  have m := mean_out (coin (PMF.uniformOfFintype (I → A)) >>= fun Z =>
    Prod.fst <$> c.sim (keepH S) (tapeLog e d Z Finset.univ.toList)) hg []
  have v : Sylvanite.out (unif R') (coin (PMF.uniformOfFintype (I → A)) >>= fun Z =>
      Prod.fst <$> c.sim (keepH S) (tapeLog e d Z Finset.univ.toList)) [] =
      (c.run (S.lazyFn (rom Q' R')) ([], [])).map Prod.fst := by
    rw [← k, hd, out_tape he d _ (Finset.nodup_toList Finset.univ), ← hd]
    simp only [k, ← k']
    simp only [Sylvanite.out, run_bind, run_coin, PMF.bind_map, PMF.map_bind, Function.comp_def]
  rw [v, ex_map] at m
  refine m.congr fun H => ?_
  simp only [Log.overlay_nil, eval_bind, eval_coin, ex_bind, eval_map, ex_map, eval_sim]
  suffices h : (fun y L => (keepH S y L).eval H) = fixFn S H by rw [h]
  funext y L
  rcases y with (e | q) | p
  · exact e.elim
  · simp [keepH, fixFn, PMF.pure_map]
  · simp [keepH, fixFn]

end Sylvanite.Final
