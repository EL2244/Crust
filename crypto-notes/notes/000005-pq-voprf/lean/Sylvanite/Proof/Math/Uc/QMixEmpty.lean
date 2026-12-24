import Sylvanite.Spec.Math.Uc.QMixEmpty
import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.PrfServer
import Sylvanite.Proof.Math.Uc.QMixPassCopy
import Sylvanite.Proof.Math.Uc.QPhysEq
import Sylvanite.Proof.Math.Final.AverageRom
/-!
Without keys the real world equals the ideal world with the translating simulator; `emptySim` passes, is tame, and
gives the same equality.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Bridge
open Quantum Sylvanite.Comp Final
variable {Bq A Qt : Type} {Rt : Qt → Type} [DecidableEq Qt] [DecidableEq Bq] [Fintype A] [Nonempty A]
  (β : Bridge Bq A Qt Rt) {M : Reg Bq}

theorem fits_ro' {L : Sides β} {q o} (ho : o ∈ (ro (unif β.SideR) q L).support) {T}
    (hT : Sides.Fits (β := β) o.2 T) : L.Fits T ∧ T q = o.1 :=
  ⟨fun x r e => hT x r (ro_le _ ho x r e), hT _ _ (ro_get _ ho)⟩

/-- Typed answers in `pass` are those of `G`. -/
def typedOk (pass : Qt → Prop) (G : ∀ q, Rt q) {N : Reg Qt} : ∀ x : Op Rt N ⊕ Qt, SumR OpR Rt x → Prop
  | .inr q, r => pass q → r = G q
  | _, _ => True

theorem ends_raise (pass G) (x : Op (RB Bq A) M ⊕ Bq) (L : Sides β) :
    (β.toLocal.step x L).EndsOn (typedOk pass G) fun o => ∀ T, Sides.Fits (β := β) o.2 T → L.Fits T ∧
      ∀ b (e : x = .inr b), Passed β pass b → (e ▸ o.1 : SumR OpR (RB Bq A) (.inr b)) = β.toLocal.Φ G T b := by
  rcases x with (I | q) | b
  · exact .query _ _ fun _ _ => .pure _ fun T h => ⟨h, by simp⟩
  · refine .sample _ _ fun o ho => .query _ _ fun _ _ => .pure _ fun T h => ⟨?_, by simp⟩
    exact run_inv (ro (unif β.SideR)) (fun L' => ∀ T, Sides.Fits (β := β) L' T → L.Fits T)
      (fun q s hs o ho T hT => hs T (β.fits_ro' ho hT).1) _ L (fun _ h => h) o ho T h
  · simp only [Local.step, Local.cl, toLocal]
    cases e : β.dec b with
    | none =>
      refine .sample _ _ fun o ho => .pure _ fun T h => ⟨(β.fits_ro' ho h).1, ?_⟩
      rintro _ ⟨⟩ -
      simp only [e, Option.elim]; exact (β.fits_ro' ho h).2.symm
    | some x =>
      refine .query _ _ fun r hr => .sample _ _ fun o ho => .pure _ fun T h => ⟨(β.fits_ro' ho h).1, ?_⟩
      rintro _ ⟨⟩ hb
      simp only [e, Option.elim]
      rw [(β.fits_ro' ho h).2, ← hr (hb x e)]

end Sylvanite.Bridge

namespace Sylvanite.Final
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q Q₁ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {Leak α β τ : Type}

/-- The answers when there is no key. -/
def Srv.none (Leak : Type) : ∀ q : Srv, q.Ans Leak
  | .key _ => ([], .none)
  | .corrupt _ => .none
  | .upkeep _ => ([], .none)
  | .eval .. => ([], .none)
  | .value .. => ([], .none)
  | .check .. => ([], false)
  | .session .. => ([], .none, .none, .none)
  | .start .. => ([], .none)
  | .finish .. => ([], false)

def mute {M : Model Q R} (A : M.Adv Srv (Srv.Ans Leak) α) : M.Prog α :=
  A.subst fun
    | .inl x => ask x
    | .inr q => .pure (q.none Leak)

theorem Scheme.real_mute (S : Scheme Q R Leak) {M : Model Q R} {A : M.Adv Srv (Srv.Ans Leak) α}
    (h : Calls A Srv.wKey 0) : S.real A = M.run (mute A) := by
  have : ∀ (s : S.Servers), s.keys = [] → (∀ x ∈ s.sessions, x = none) →
      Prod.fst <$> serve S.servers A s = mute A := by
    unfold Calls at h
    induction A with
    | pure a => intros; rfl
    | sample p k ih => exact fun s a b => congrArg (Comp.sample p) (funext fun x => ih x (h.of_sample x) s a b)
    | query x k ih =>
      intro s a b
      obtain ⟨h0, hk⟩ := h.of_query
      have hk := fun r => ih r (by simpa using hk r)
      rcases x with x | q
      · exact congrArg (Comp.query x) (funext fun r => hk r s a b)
      · have : ∃ s', S.servers q s = .pure (q.none Leak, s') ∧ s'.keys = [] ∧ ∀ x ∈ s'.sessions, x = none := by
          cases q with
          | key => simp [Srv.wKey] at h0
          | start i t xs =>
            refine ⟨{ s with sessions := s.sessions ++ [none] }, ?_, a, fun x hx => by
              rcases List.mem_append.1 hx with e | e; exacts [b x e, List.mem_singleton.1 e]⟩
            simp [Scheme.servers, Scheme.onKey, a, Srv.none]
          | finish j r =>
            refine ⟨s, ?_, a, b⟩
            simp only [Scheme.servers]
            split
            · rename_i st e; cases b _ (List.mem_of_getElem? e)
            · rfl
          | _ => exact ⟨s, by simp [Scheme.servers, Scheme.onKey, a, Srv.none], a, b⟩
        obtain ⟨s', e, a', b'⟩ := this
        have := hk (q.none Leak) s' a' b'
        simp only [serve, sim_query, e] at this ⊢
        exact this
  rw [Scheme.real, this _ rfl (by simp)]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₁]
  [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] {M : Reg Q} (D : Finset Q₁)

variable {D} (T : Translate R R₁ M D τ)

theorem leaves_triv {X : Type} {RX : X → Type} (c : Comp X RX α) : c.Leaves fun _ => True := by
  induction c with
  | pure a => exact .pure trivial
  | query q k ih => exact .query ih
  | sample p k ih => exact .sample ih

theorem Translate.tame : Uc.Wrap.Tame (T.sim Leak) fun _ _ _ => True where
  init := trivial
  sub _ _ _ _ _ h := by cases h
  wake _ _ _ _ := leaves_triv _
  query _ _ _ _ _ := leaves_triv _
  call _ _ _ _ _ _ := leaves_triv _

/-- The fixed function as a handler. -/
noncomputable def atH (H : ∀ q, R₁ q) : ∀ x : (rom Q₁ R₁).E ⊕ Q₁, Unit → PMF (SumR (rom Q₁ R₁).RE R₁ x × Unit)
  | .inl e, _ => e.elim
  | .inr q, u => PMF.pure (H q, u)

def h₀ : ∀ q : Q₁ ⊕ Triple, Comp (Q₁ ⊕ Triple) (SimR R₁) (SimR R₁ q)
  | .inl q => ask (R := SimR R₁) (.inl q)
  | .inr _ => .pure none

noncomputable def execUp (c : Up M R₁ D β) (ψ : Ket M.W) :
    (rom Q₁ R₁).Adv Triple (fun _ => Option Bytes) (β × Ket M.W) :=
  (c.sim (Quantum.step (M := regUp M D) h₀) ψ).subst simAsk

theorem exec_eq (c : Up M R₁ D β) (ψ : Ket M.W) : (T.sim Leak).exec [] c ψ = execUp c ψ := by
  unfold QSim.exec execUp
  congr 3

variable (S : Scheme Q R Leak)

theorem run_exec (H : ∀ q, R₁ q) (b f) (c : Prog R₁ (regOn M D) Q₁ R₁ β) (ψ : Ket M.W) :
    (serve (S.limited b) (execUp (c.subst (liftS D)) ψ) f).run (atH H) () =
      (c.run (stepAt (fun _ => H) fun q u => PMF.pure (H q, u)) (ψ, ())).map
        fun o => (((o.1, o.2.1), f), ()) := by
  induction c generalizing ψ with
  | pure a => rw [run_pure, PMF.pure_map]; rfl
  | sample p k ih =>
    rw [run_sample, PMF.map_bind]
    exact congrArg (PMF.bind p) (funext fun x => ih x ψ)
  | query x k ih =>
    have step : (serve (S.limited b) (execUp (liftS D x) ψ) f).run (atH H) () =
        (stepAt (M := regOn M D) (fun _ => H) (fun q u => PMF.pure (H q, u)) x (ψ, ())).map
          fun o => (((o.1, o.2.1), f), ()) := by
      rcases x with (I | q) | q
      · simp [execUp, serve, liftS, Quantum.step, stepAt, opAt, PMF.map_comp, Function.comp_def]
      · obtain ⟨H', e, hH⟩ := run_readAll (R := SimR R₁) (Y := (rom Q₁ R₁).E ⊕ Q₁) (h := atH H) (s := ())
          (hash := fun | .inl q => hon (ask q) | .inr _ => .pure none)
          (H := fun | .inl q => H q | .inr _ => none) (by rintro (q | q) <;> simp [hon, atH])
          (regUp M D).D.toList
        have r : ∀ l, serve (S.limited b) ((readAll h₀ l).subst simAsk) f =
            (·, f) <$> readAll (R := SimR R₁) (fun | .inl q => hon (ask q) | .inr _ => .pure none) l := by
          intro l
          induction l with
          | nil => rfl
          | cons x l ih => rcases x with x | x <;> simp [readAll, h₀, simAsk, ih, map_def]
        have : q.σ (fun c => H' (.inl c)) = q.σ H := q.σ_congr fun x hx =>
          hH _ (Finset.mem_toList.2 (Finset.mem_map_of_mem _ hx))
        simp only [execUp, liftS, sim_ask, Quantum.step, subst_map, serve_map, r]
        simp [e, stepAt, opAt, PMF.pure_map, liftQ, this]
      · simp [execUp, serve, liftS, Quantum.step, stepAt, simAsk, alone, hon, atH, PMF.pure_map]
    rw [subst_query, execUp, sim_bind, subst_bind, serve_bind, run_bind, ← execUp, step, run_query,
      PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun o => ih o.1 o.2.1)

/-- One call, translated. -/
noncomputable def Translate.one : ∀ x : (Op R M ⊕ Q) ⊕ Srv, τ →
    Prog R₁ (regOn M D) Q₁ R₁ (SumR (SumR OpR R) (Srv.Ans Leak) x × τ)
  | .inl x, t => T.tr x t
  | .inr q, t => .pure (q.none Leak, t)

theorem lift_of_eq {α β γ : Type} {Φ : α → β → Prop} {p : PMF α} {p' : PMF β} (μ : PMF γ) (u v)
    (h : p = μ.map u) (h' : p' = μ.map v) (e : ∀ c, Φ (u c) (v c)) : Lift Φ 0 p p' :=
  h ▸ h' ▸ .of_map _ _ _ fun c _ => e c

theorem born_unit (I : Instr M.W) (ψ : Ket M.W) :
    (I.onLeft (Equiv.prodUnique M.W Unit).symm).born ψ = I.born ψ := by
  obtain ⟨n, K, h⟩ := I
  simp only [Instr.onLeft]
  congr 2

theorem Translate.step_rel (H : ∀ q, R₁ q) (x : (Op R M ⊕ Q) ⊕ Srv) (b) (t : τ) (ψ : Ket M.W) (f) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2.2.1.1 = o'.1.2 ∧ o.1.2.2.1.2 = o'.2.1) 0
      ((S.idealStep (T.sim Leak).simulator x (b, (t, ψ), f)).run (atH H) ())
      ((T.one (Leak := Leak) x t).run (stepAt (fun _ => H) fun q u => PMF.pure (H q, u)) (ψ, ())) := by
  have ex := fun {β} (c : Prog R₁ (regOn M D) Q₁ R₁ β) => run_exec S H b f c ψ
  rcases x with ((I | q) | q) | q
  · refine lift_of_eq (I.born ψ) (fun o => ((o.1, b, (t, o.2), f), ())) (fun o => ((o.1, t), o.2, ()))
      ?_ ?_ fun _ => ⟨rfl, rfl, rfl⟩
    · rw [← born_unit]
      exact (PMF.bind_pure_comp _ _)
    · rw [Translate.one, T.act]
      simp only [run_map, run_ask, stepAt, opAt, PMF.map_comp]; rfl
  · refine lift_of_eq _ (fun o => (((), b, (o.1.2, o.2.1), f), ())) id ?_ (PMF.map_id _).symm
      fun _ => ⟨rfl, rfl, rfl⟩
    have : S.idealStep (T.sim Leak).simulator (.inl (.inl (.query q))) (b, (t, ψ), f) =
        (fun o => ((), b, (o.1.1.2, o.1.2), o.2)) <$>
          serve (S.limited b) (execUp ((T.tr (.inl (.query q)) t).subst (liftS D)) ψ) f := by
      refine (congrArg (fun c => _ <$> _ <$> serve _ (_ <$> c) f) ((exec_eq T ..).trans
        ((congrArg _ (sim_map ..)).trans (subst_map ..)))).trans ?_
      erw [serve_map, serve_map]
      simp only [Functor.map_map]; rfl
    refine (congrArg (Comp.run (atH H) · ()) this).trans ((run_map ..).trans ?_)
    erw [ex, PMF.map_comp]; rfl
  · refine lift_of_eq _ (fun o => ((o.1.1, b, (o.1.2, o.2.1), f), ())) id ?_ (PMF.map_id _).symm
      fun _ => ⟨rfl, rfl, rfl⟩
    have : S.idealStep (T.sim Leak).simulator (.inl (.inr q)) (b, (t, ψ), f) =
        (fun o => (o.1.1.1, b, (o.1.1.2, o.1.2), o.2)) <$>
          serve (S.limited b) (execUp ((T.tr (.inr q) t).subst (liftS D)) ψ) f := by
      refine (congrArg (fun c => _ <$> _ <$> serve _ (_ <$> c) f) (exec_eq T ..)).trans ?_
      erw [serve_map]
      simp only [Functor.map_map]; rfl
    refine (congrArg (Comp.run (atH H) · ()) this).trans ((run_map ..).trans ?_)
    erw [ex, PMF.map_comp]; rfl
  · cases q
    case check i tg x y =>
      exact lift_of_eq (S.rand (i, tg, x) f) (fun o => ((([], false), S.note b (.check i tg x y) ([], false),
        (t, ψ), o.2), ())) (fun _ => ((([], false), t), ψ, ())) (PMF.bind_pure_comp _ _)
        (PMF.map_const ..).symm fun _ => ⟨rfl, rfl, rfl⟩
    all_goals exact Lift.pure ⟨rfl, rfl, rfl⟩

theorem Translate.ideal_eq (A : (qrom R M).Adv Srv (Srv.Ans Leak) α) :
    S.ideal (T.sim Leak).simulator A = (qrom R M).run (mute A) := by
  refine Eq.trans ?_ ((T.law _ (mute A)).trans (qrom_run _)).symm
  refine (rom_run _).trans (out_congr_eval fun H => ?_)
  have e : ∀ {γ} (c : (rom Q₁ R₁).Prog γ), (Model.plain c).eval H = (c.run (atH H) ()).map Prod.fst := fun c => by
    erw [run_plain]
    exact ((congrArg _ (eval_eq_run H _ ())).trans (by rw [PMF.map_comp]; exact PMF.map_id _)).symm
  have m : Comp.sim T.tr (mute A) T.init = Comp.sim (T.one (Leak := Leak)) A T.init := by
    refine (sim_subst ..).trans (congrArg (Comp.sim · A _) ?_)
    funext x t; rcases x with x | q
    exacts [sim_ask .., rfl]
  rw [Log.overlay_nil]
  refine (e _).trans (Eq.trans ?_ (eval_den ..).symm)
  erw [evalAt, m, run_map, run_map, PMF.map_comp, PMF.map_comp, run_sim, run_sim, PMF.map_comp, PMF.map_comp]
  refine run_fst_eq (fun s t => s.1.2.1.1 = t.1 ∧ s.1.2.1.2 = t.2.1) ?_ A ⟨rfl, rfl⟩
  rintro x ⟨⟨b, ⟨t, ψ⟩, f⟩, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ ⟨rfl, rfl⟩
  exact (T.step_rel S H x b t ψ f).map_left.map_right

/-- Without keys the two worlds coincide. -/
theorem Translate.real_eq {A : (qrom R M).Adv Srv (Srv.Ans Leak) α} (h : Calls A Srv.wKey 0) :
    S.real A = S.ideal (T.sim Leak).simulator A := (S.real_mute h).trans (T.ideal_eq S A).symm

namespace QPrf
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (M : Reg Bytes)

theorem lift_ends (H : ∀ q, R₂ C N q) (x : Op (RB Bytes Block) M ⊕ Bytes) (t) :
    (((plainT T M).tr x t).subst (liftS _)).EndsOn (under H) fun o =>
      ∀ F, Sides.Fits (β := T.β) o.2.1 F → Sides.Fits (β := T.β) t.1 F ∧ ∀ b (e : x = .inr b),
        Passed T.β (passed C N) b → (e ▸ o.1 : SumR OpR (RB Bytes Block) (.inr b)) =
          T.β.toLocal.Φ (reading C N H) F b := by
  let ok : ∀ x : Op (R₂ C N) (regOn M ((toTwo C N).keep.reg (T.β.toLocal.reg M)).D) ⊕ Q₂ C N,
      SumR OpR (R₂ C N) x → Prop
    | .inr q, r => r = H q
    | _, _ => True
  refine EndsOn.subst (ok := ok) (.map (((T.β.ends_raise (passed C N) (reading C N H) x t.1).sim
    (I := fun _ => True) (fun y L _ => ?_) trivial).mono fun _ h => h.1)) ?_
  · rcases y with y | (q | q | q) | q
    · exact (EndsOn.triv ..).mono fun _ _ => ⟨trivial, trivial⟩
    · exact .query _ _ fun r e => .pure _ ⟨fun _ => e, trivial⟩
    · exact (EndsOn.triv ..).mono fun _ _ => ⟨False.elim, trivial⟩
    · exact .query _ _ fun r e => .pure _ ⟨fun _ => e, trivial⟩
    · exact .query _ _ fun r e => .pure _ ⟨fun _ => e, trivial⟩
  · rintro ((I | q) | q)
    exacts [.triv .., .triv .., .query _ _ fun _ e => .pure _ e]

theorem lift_cost (x : Op (RB Bytes Block) M ⊕ Bytes) (t) :
    (((plainT T M).tr x t).subst (liftS _)).Cost wOuter 1 := by
  have h := Cost.sim (toTwo C N).keep.step_cost (T.β.toLocal.step_cost x t.1) t.2
  refine Cost.subst (w := weight 1 fun _ => 1) ?_ ((h.mono ?_).map _)
  · rintro ((I | q) | q) <;> exact Cost.ask _
  · rcases x with (_ | _) | _ <;> simp [weight]

theorem lift_spent (x : Op (RB Bytes Block) M ⊕ Bytes) (t) : (((plainT T M).tr x t).subst (liftS _)).Cost
    (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) 1 := by
  have h := Cost.sim (toTwo C N).keep.step_cost (T.β.toLocal.step_cost x t.1) t.2
  refine Cost.subst (w := weight 1 fun _ => 1) ?_ ((h.mono ?_).map _)
  · rintro ((I | q) | q)
    exacts [Cost.ask _, Cost.ask _, (Cost.ask _).mono (Nat.zero_le _)]
  · rcases x with (_ | _) | _ <;> simp [weight]

noncomputable def emptySim_passes (Leak : Type) :
    (emptySim T M Leak).Passes T.β (passed C N) (reading C N) 1 fun _ => 0 where
  side s := s.1
  wake _ _ := .pure _ fun _ h => h
  query H q s := .map ((lift_ends T M H _ s).mono fun _ e F h => (e F h).1)
  call H
    | .inl b, s => (lift_ends T M H (.inr b) s).mono fun _ e F h => (e F h).1
    | .inr q, s => .pure _ fun _ h => h
  ask H b s hb := (lift_ends T M H (.inr b) s).mono fun _ e F h => (e F h).2 b rfl hb
  quiet _ _ := .pure _ _
  Up _ := True
  upKey _ _ := .triv ..
  upWake _ _ := ⟨.pure _ _, .triv ..⟩
  upQuery q s _ := ⟨(lift_cost T M _ s).map _, .triv ..⟩
  upCall _ _ _ := .triv ..
  hashCost b s _ := lift_cost T M (.inr b) s
  callCost _ _ _ _ := .pure _ _

theorem emptySim_tame (Leak : Type) : Uc.Wrap.Tame (emptySim T M Leak) fun _ _ _ => True :=
  (plainT T M).tame

theorem emptySim_real (S : Scheme Bytes (RB Bytes Block) Leak)
    {A : (qrom (RB Bytes Block) M).Adv Srv (Srv.Ans Leak) α} (h : Calls A Srv.wKey 0) :
    S.real A = S.ideal (emptySim T M Leak).simulator A := (plainT T M).real_eq S h

end QPrf
end Sylvanite.Final
