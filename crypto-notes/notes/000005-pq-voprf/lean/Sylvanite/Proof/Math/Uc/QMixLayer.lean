import Sylvanite.Proof.Math.Uc.QMixLayerNat
import Sylvanite.Proof.Math.Uc.QMixLayerLaw
import Sylvanite.Proof.Math.Uc.QMixPlain
/-! World 1 for the engine on the typed oracle is world 1 for the engine on its two oracles. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model Mix Privacy
open Sylvanite.Comp hiding pure
variable {Q O α β σ Ω₀ Ω Q₂ G N : Type} {R : Q → Type} {R₀ : Ω₀ → Type} {RΩ : Ω → Type} {R₂ : Q₂ → Type}
  {RG : G → Type} [DecidableEq Q] [DecidableEq Ω₀] [DecidableEq Ω] [DecidableEq Q₂] [Fintype O] [Nonempty O]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R₀ q)] [∀ q, Nonempty (R₀ q)]
  [∀ q, Fintype (RΩ q)] [∀ q, Nonempty (RΩ q)] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [∀ g, Nonempty (RG g)] {bytes : O → Bytes} {blank : O}
@[reducible] def xrFin' (x : Q ⊕ Point) : Fintype (XR R O x) := by cases x <;> infer_instance
attribute [local instance] xrNe xrFin' sumFin sumNe

section
variable {M : Reg (Ω ⊕ (Q ⊕ Point))} (one : ∀ x : G ⊕ N, σ → Comp Ω RΩ (ROut RG N O x × σ))

/-- The program whose law is `wOneP`. -/
noncomputable def inOne (s₀ : σ) (p : (wideWorld R RΩ (ROut RG N O) M bytes blank).M.Prog α) :
    Prog (Wide RΩ R O) M (Ω ⊕ (Q ⊕ Point)) (Wide RΩ R O) α :=
  Prod.fst <$> (toProg p).sim (onCalls (oneP one)) s₀

variable (M bytes blank) in
noncomputable def oneAt (H : ∀ x, Wide RΩ R O x) :
    ∀ x : (wideWorld R RΩ (ROut RG N O) M bytes blank).M.E ⊕ (Q ⊕ Point), σ × Ket M.W →
      PMF (SumR (wideWorld R RΩ (ROut RG N O) M bytes blank).M.RE (SumR R fun _ => O) x × (σ × Ket M.W))
  | .inl (.inl o), t => (opAt H o t.2).map fun r => (r.1, t.1, r.2)
  | .inl (.inr c), t => ((one c t.1).eval fun q => H (.inl q)).map fun r => (r.1, r.2, t.2)
  | .inr x, t => PMF.pure (H (.inr x), t)

theorem evalAt_inOne (s₀) (p : (wideWorld R RΩ (ROut RG N O) M bytes blank).M.Prog α) (H) :
    evalAt (inOne one s₀ p) H = (p.run (oneAt bytes blank M one H) (s₀, M.init)).map Prod.fst := by
  rw [evalAt, inOne, run_map, run_sim, PMF.map_comp, PMF.map_comp, toProg, run_subst,
    ← run_map_state' (h' := oneAt bytes blank M one H) (fun t : σ × Ket M.W × Unit => (t.1, t.2.1)) ?_ p
      (s₀, M.init, ()), PMF.map_comp]
  · rfl
  rintro ((o | c) | x) ⟨s, ψ, u⟩
  · simp [compose, onCalls, stepAt, oneAt, PMF.map_comp, Function.comp_def]
  · simp only [run_ask, compose, onCalls, oneP, run_liftR_hAt, oneAt, PMF.map_comp]
    rw [← joinH_eta' H, eval_liftL']; rfl
  · simp only [run_ask, compose, onCalls, oneP, run_liftR_hAt, oneAt, eval_map, eval_ask, PMF.pure_map]
end

variable (J : Local R₀ RΩ R₂) (hash : ∀ q, Comp G RG (RΩ q)) (used : Ω₀ ⊕ G → Bool)
  (one : ∀ x : G ⊕ N, σ → Comp Ω RΩ (ROut RG N O x × σ))
  (low : ∀ x : (Ω₀ ⊕ G) ⊕ N, σ → Comp Ω₀ R₀ (ROut (SumR R₀ RG) N O x × σ))

/-- `low` does on `J.Φ H T` what `one` does on `H`, for outputs and for the calls in `used`. -/
structure Lowered : Prop where
  hashes : ∀ H q s, (hash q).run (fun x s => (one (.inl x) s).eval H) s = PMF.pure (H q, s)
  uses : ∀ q, used (.inl q)
  asks : ∀ q s H, (low (.inl (.inl q)) s).eval H = PMF.pure (H q, s)
  calls : ∀ g s H T, (low (.inl (.inr g)) s).eval (J.Φ H T) = if used (.inr g) then (one (.inl g) s).eval H
    else PMF.pure (Classical.arbitrary (SumR R₀ RG (.inr g)), s)
  outs : ∀ n s H T, (low (.inr n) s).eval (J.Φ H T) = (one (.inr n) s).eval H

variable {M : Reg (Ω₀ ⊕ (Q ⊕ Point))} (H : ∀ x, Wide RΩ R O x)

variable (M bytes blank) in
/-- One call, as a program that asks the side oracle. -/
noncomputable def sideAt : ∀ x : (wideWorld R R₀ (ROut (SumR R₀ RG) N O) M bytes blank).M.E ⊕ (Q ⊕ Point),
    σ × Ket M.W → Comp Q₂ R₂ (SumR (wideWorld R R₀ (ROut (SumR R₀ RG) N O) M bytes blank).M.RE
      (SumR R fun _ => O) x × (σ × Ket M.W))
  | .inl (.inl (.act I)), t => coin ((I.born t.2).map fun r => (r.1, t.1, r.2))
  | .inl (.inl (.query q)), t => (fun T => ((), t.1, t.2.perm (q.σ ((J.beside _).Φ H T)))) <$>
      readAll ask (M.left.D.biUnion J.side).toList
  | .inl (.inr (.inl (.inl q))), t => (·, t) <$> (J.link q).subst (fixL' fun q => H (.inl q))
  | .inl (.inr (.inl (.inr g))), t => coin ((if used (.inr g) then (one (.inl g) t.1).eval fun q => H (.inl q)
      else PMF.pure (Classical.arbitrary (SumR R₀ RG (.inr g)), t.1)).map fun r => (r.1, r.2, t.2))
  | .inl (.inr (.inr n)), t => coin (((one (.inr n) t.1).eval fun q => H (.inl q)).map fun r => (r.1, r.2, t.2))
  | .inr x, t => .pure (H (.inr x), t)

variable {J hash used one low} (h : Lowered J hash used one low)
include h

theorem eval_sideAt (T x t) : (sideAt bytes blank J used one M H x t).eval T =
    oneAt bytes blank M low ((J.beside _).Φ H T) x t := by
  rcases x with ((I | q) | (q | g) | n) | x
  · simp [sideAt, oneAt, opAt]
  · obtain ⟨T', e, hT⟩ := eval_readAll (M.left.D.biUnion J.side).toList T
    have : q.σ ((J.beside _).Φ H T') = q.σ ((J.beside _).Φ H T) := q.σ_congr fun x hx => by
      rcases x with x | x
      · exact J.dep x _ _ _ _ (fun _ _ => rfl) fun y hy =>
          hT y (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨x, by simpa using hx, hy⟩))
      · rfl
    simp [sideAt, oneAt, opAt, e, this, PMF.pure_map]
  · simp only [sideAt, oneAt, eval_map, eval_fixL', J.link_eval, h.asks, PMF.pure_map]; rfl
  · simp only [sideAt, oneAt, eval_coin]; erw [h.calls]
  · simp only [sideAt, oneAt, eval_coin]; erw [h.outs]
  · rfl

omit h in
theorem run_up (Ψ : Phys R₀ RΩ M.left (Ω₀ ⊕ G) (SumR R₀ RG) G RG) (c : Comp G RG β) (t) :
    ((Ψ.lift (liftR c)).subst (upper N bytes blank Ψ)).run (oneAt bytes blank Ψ.wide one H) t =
      (c.run (fun x s => (one (.inl x) s).eval fun q => H (.inl q)) t.1).map fun r => (r.1, r.2, t.2) := by
  induction c generalizing t with
  | pure a => rw [run_pure, PMF.pure_map]; rfl
  | sample p k ih => exact (congrArg _ (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | query x k ih =>
    refine (congrArg _ (funext fun o => ih _ _)).trans ?_
    simp [oneAt, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem run_hash {γ} (c : Comp Ω RΩ γ) (H s) :
    (c.subst hash).run (fun x s => (one (.inl x) s).eval H) s = (c.eval H).map (·, s) := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query x k ih => simp [ih, h.hashes]

omit h in
theorem act_unit' {X : Type} [Fintype X] [DecidableEq X] (I : Instr X) (ψ) :
    (I.onLeft (Equiv.prodUnique _ Unit).symm).born ψ = I.born ψ := by
  have : ∀ K (_ : K = I.K) s, Instr.born ⟨I.n, K, s⟩ ψ = I.born ψ := by rintro _ rfl _; rfl
  exact this _ (funext fun i => onLeft_unit _) _

omit h in
theorem two_perms (q : Query (Wide R₀ R O) M) (T) (ψ : Ket M.W) :
    (ψ.perm (q.first.σ (J.Φ (fun q => H (.inl q)) T))).perm (q.second fun p => H (.inr p)) =
      ψ.perm (q.σ ((J.beside _).Φ H T)) := by
  rw [Ket.perm_perm, Query.split]; rfl

theorem step_phys (x) (L : Log Q₂ R₂) (t : σ × Ket M.W) :
    compose (through N bytes blank used (J.phys M.left id hash)) (oneAt bytes blank _ one H) x (L, t) =
      ((sideAt bytes blank J used one M H x t).run (ro (unif R₂)) L).map fun o => (o.1.1, o.2, o.1.2) := by
  rcases x with ((I | q) | (q | g) | n) | x
  · refine (congrArg _ (PMF.bind_pure_comp ..)).trans ?_
    simp only [sideAt, run_coin, oneAt, opAt]
    erw [act_unit']
    simp only [PMF.map_comp]; rfl
  · simp only [sideAt, run_map]
    erw [PMF.map_comp]
    refine (PMF.map_bind ..).trans (congrArg _ (funext fun o => ?_))
    erw [run_query, oneAt, opAt, PMF.pure_map, PMF.pure_bind, run_query, oneAt, opAt, PMF.pure_map,
      PMF.pure_bind, run_pure, PMF.pure_map]
    exact congrArg (fun ψ => PMF.pure ((), o.2, t.1, ψ)) (two_perms H q o.1 t.2)
  · simp only [compose, through, h.uses, if_true, sideAt, Local.phys]
    erw [run_up, run_hash h, Local.cl, eval_keepL, run_map]
    simp only [PMF.map_comp]; rfl
  · simp only [compose, through, sideAt, run_coin]
    split_ifs
    · erw [run_query, oneAt, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.map_comp]
      exact congrArg _ (funext fun _ => PMF.pure_map ..)
    · erw [run_pure]; simp only [PMF.pure_map]
  · simp only [compose, through, sideAt, run_coin]
    erw [run_map, run_ask, oneAt]
    simp only [PMF.map_comp]; rfl
  · simp only [compose, through, sideAt]
    erw [run_map, run_ask, oneAt]
    simp only [run_pure, PMF.pure_map]

theorem step_physAt (T x) (u : Unit) (t : σ × Ket M.W) :
    compose (through N bytes blank used (J.physAt T M.left hash)) (oneAt bytes blank _ one H) x (u, t) =
      ((sideAt bytes blank J used one M H x t).eval T).map fun o => (o.1, u, o.2) := by
  rcases x with ((I | q) | (q | g) | n) | x
  · refine (congrArg _ (PMF.bind_pure_comp ..)).trans ?_
    simp only [sideAt, eval_coin, oneAt, opAt]
    erw [act_unit']
    simp only [PMF.map_comp]; rfl
  · rw [eval_sideAt H h]
    simp only [compose]
    erw [run_query, oneAt, opAt, PMF.pure_map, PMF.pure_bind, run_query, oneAt, opAt, PMF.pure_map,
      PMF.pure_bind, run_pure, PMF.pure_map, oneAt, opAt, PMF.pure_map, PMF.pure_map]
    exact congrArg (fun ψ => PMF.pure ((), (), t.1, ψ)) (two_perms H q T t.2)
  · simp only [compose, through, h.uses, if_true, sideAt, Local.physAt, Phys.lift]
    erw [subst_map, subst_map, run_map, run_up, run_hash h, Local.eval_fixR', eval_map, eval_fixL']
    simp only [PMF.map_comp]; rfl
  · simp only [compose, through, sideAt, eval_coin]
    split_ifs
    · erw [run_query, oneAt, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      exact congrArg _ (funext fun _ => PMF.pure_map ..)
    · erw [run_pure]; simp only [PMF.pure_map]
  · simp only [compose, through, sideAt, eval_coin]
    erw [run_map, run_ask, oneAt]
    simp only [PMF.map_comp]; rfl
  · simp only [compose, through, sideAt]
    erw [run_map, run_ask, oneAt]
    simp only [eval_pure, PMF.pure_map]

variable (s₀ : σ) (p : (wideWorld R R₀ (ROut (SumR R₀ RG) N O) M bytes blank).M.Prog α)

theorem evalAt_physAt (T) : evalAt (inOne one s₀ (Prod.fst <$>
      p.sim (through N bytes blank used (J.physAt T M.left hash)) ())) H =
    evalAt (inOne low s₀ p) ((J.beside _).Φ H T) := by
  rw [evalAt_inOne, evalAt_inOne, run_map, run_sim, PMF.map_comp, PMF.map_comp]
  erw [← run_map_state' (h := oneAt bytes blank M low ((J.beside _).Φ H T)) (fun t => ((), t))
    (fun x t => by rw [← eval_sideAt H h]; exact (step_physAt H h T x () t).symm) p (s₀, M.init), PMF.map_comp]
  rfl

theorem run_phys : (qrom _ _).run (inOne one s₀ (Prod.fst <$>
      p.sim (through N bytes blank used (J.phys M.left id hash)) [])) =
    (((den ask (inOne low s₀ p)).subst (J.beside _).link).run
      (prodH (ro (unif (Wide RΩ R O))) (ro (unif R₂))) ([], [])).map Prod.fst := by
  rw [qrom_run]
  have := out_congr_eval (L := []) (L' := []) (c := den ask (inOne one s₀ (Prod.fst <$>
      p.sim (through N bytes blank used (J.phys M.left id hash)) [])))
    (c' := Prod.fst <$> ((den ask (inOne low s₀ p)).subst (J.beside _).link).sim (keepL (ro (unif R₂))) [])
    fun H => by
    rw [Log.overlay_nil, eval_den, eval_map, eval_keepL, evalAt_inOne, run_map, run_sim, PMF.map_comp, PMF.map_comp]
    refine Eq.trans ?_ (out_congr_eval (L := []) (L' := [])
      (c := Prod.fst <$> p.sim (sideAt bytes blank J used one M H) (s₀, M.init)) fun T => ?_)
    · rw [Sylvanite.out, run_map, run_sim, PMF.map_comp, PMF.map_comp]
      erw [← run_map_state' (h := compose (sideAt bytes blank J used one M H) (ro (unif R₂))) (fun t => (t.2, t.1))
        (fun x t => by rw [step_phys H h, compose, PMF.map_comp]; rfl) p ((s₀, M.init), []), PMF.map_comp]
      rfl
    · rw [Log.overlay_nil, eval_fixL', eval_subst_of _ _ _ ((J.beside _).link_eval _ _), eval_den, evalAt_inOne,
        eval_map, eval_sim]
      simp only [eval_sideAt H h]
  rw [this, Sylvanite.out, run_map, run_keepL, PMF.map_comp, PMF.map_comp]
  rfl

theorem law_phys (law : J.Law) : wOneP one s₀ (toProg (Prod.fst <$>
      p.sim (through N bytes blank used (J.phys M.left id hash)) [])) = wOneP low s₀ (toProg p) :=
  (run_phys h s₀ p).trans ((law.beside (RP := XR R O) _ _).trans (qrom_run (inOne low s₀ p)).symm)

theorem le_phys {E : α → Prop} {ε} (hT : ∀ T, Pr (wOneP one s₀ (toProg (Prod.fst <$>
      p.sim (through N bytes blank used (J.physAt T M.left hash)) ()))) E ≤ ε) :
    Pr (wOneP one s₀ (toProg (Prod.fst <$>
      p.sim (through N bytes blank used (J.phys M.left id hash)) []))) E ≤ ε := by
  classical
  refine le_of_eq_of_le (congrArg (Pr · E) (run_phys h s₀ p)) ?_
  rw [pr_eq_ex]
  refine (mean_prod _ fun _ => by split_ifs <;> simp).le_const fun T => le_of_eq_of_le ?_ (hT T)
  rw [← pr_eq_ex]
  refine congrArg (Pr · E) (Eq.trans (out_congr_eval fun H => ?_) (qrom_run (inOne one s₀ _)).symm)
  rw [Log.overlay_nil, Local.eval_fixR', eval_subst_of _ _ _ ((J.beside _).link_eval _ _), eval_den, eval_den,
    evalAt_physAt H h]

omit h in
theorem Wrap.opened_uses {Q' C Leak : Type} {R' : Q' → Type} {RC : C → Type} {S : Scheme Q R Leak} {M : Reg Q}
    [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] (K : Wrap.Kit S O) (X : Final.QSim R R' M Leak) (blank fgn)
    {ld : Bytes → C} {used : (Q ⊕ Q') ⊕ C → Bool} (h₁ : ∀ q, used (.inl q)) (h₂ : ∀ b, used (.inr (ld b))) :
    (Wrap.opened RC K X blank fgn ld).Uses used := by
  open Wrap in
  let w : ((WO RC K X blank).M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ := fun
    | .inl (.inl (.inr c)) => if used c then 0 else 1
    | _ => 0
  have re : ∀ {α} {c : SimProg (WO RC K X blank) α}, c.Cost w 0 →
      (c.subst (openRegroup RC K X blank)).Cost (wUnused used) 0 := fun h => h.subst (by
    rintro ((((_ | _) | _) | _) | _) <;> exact Cost.ask (R := SumR OpR (SumR (RE R R' RC) (YR R O))) _)
  have one : ∀ x, w x = 0 → Cost w (ask x : SimProg (WO RC K X blank) _) 0 := fun x e => e ▸ Cost.ask x
  have hP : Closed (WO RC K X blank) fun c => c.Cost w 0 :=
    ⟨fun _ => .pure _ _, fun h h' => h.bind (m := 0) h', fun _ _ h => .sample _ _ _ h, fun _ => one _ rfl⟩
  have run : ∀ {α} (c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)) s,
      (openRun RC K X blank c s).Cost w 0 := fun c s => by
    refine (Cost.sim (w := fun _ => 0) ?_ (Cost.zero _) _).map _
    rintro ((I | q) | q | p) b
    iterate 2 exact (one _ rfl).map _
    · exact (one (.inl (.inl (.inr _))) (if_pos (h₁ _))).map _
    dsimp only [openOp]; unfold purchase; dsimp only
    repeat' first
      | exact .pure _ _
      | exact (one _ rfl).map _
      | split
  refine ⟨fun s => re (((run _ _).map _).map _),
    fun q s => re (((run _ _).map _).bind (m := 0) fun _ => (one _ rfl).bind (m := 0) fun _ => (run _ _).map _),
    fun q s => re ?_⟩
  rcases q with (q | q) | l | pk
  · dsimp only [openCall]; split
    exacts [(one (.inl (.inl (.inr _))) (if_pos (h₁ _))).map _, (run _ _).map _]
  · exact Cost.map (Closed.callOn K (P := fun c => c.Cost w 0) hP (eng := openEng RC K X blank)
      (fun q s => run (X.call (.inl q)) s) (fun q _ s => run (X.call (.inr q)) s) _ _) _
  · exact .pure _ _
  · exact (one (.inl (.inl (.inr _))) (if_pos (h₂ _))).map _

end Sylvanite.Final.Uc

namespace Sylvanite.Final.Uc.QF
open Quantum Bridge Foreign Wrap Nizk Mix
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop)
  (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R) {M : Reg Bytes} {α γ : Type}
attribute [local instance] xrNe xrFin' sumFin sumNe

theorem eval_lowZ (H T) (q) : (lowZ β (.inl q)).eval ((joint β).Φ H T) = PMF.pure (H (.inl q)) := by
  rcases q with q | q
  · simp only [lowZ]
    split_ifs with e
    · rw [← joinH_eta' ((joint β).Φ H T), eval_liftL', eval_read]
      have : ∀ i, keyedOf β (β.enc ⟨.inl (.inl q), i⟩) = some ⟨q, i⟩ := fun i => by
        simp only [keyedOf, β.dec_enc, e, if_true]
      simp only [joint, this, Option.elim]
      exact congrArg (fun p => PMF.pure p.1) ((β.split _).apply_symm_apply _)
    · have : ∀ a : Σ x, RZZ C c k x ≃ R₂' C c k (.inl q), a = ⟨.inl (.inl q), .refl _⟩ → a.2 (H a.1) = H (.inl (.inl q)) := by
        rintro _ rfl; rfl
      exact congrArg PMF.pure (this _ (if_neg e))
  · rfl

theorem eval_low {p : Comp (ZZ C c k) (RZZ C c k) α} (h : p.Cost (Sum.elim (fun _ => 0) fun _ => 1) 0) (H T) :
    (p.subst (lowZ β)).eval ((joint β).Φ H T) = p.eval H := by
  induction p with
  | pure a => rfl
  | sample p f ih => exact congrArg p.bind (funext fun b => ih b (h.of_sample b))
  | query q f ih =>
    obtain ⟨e, hf⟩ := h.of_query
    rcases q with q | q
    · rw [subst_query, Comp.eval_bind, eval_lowZ, PMF.pure_bind, eval_query]; exact ih _ (hf _)
    · cases e

theorem lowered_joint [DecidableEq (C.seeding (Nz C c k)).Q] :
    Lowered (joint β) askZ used (one₀ (RR := KR C c k) W Good) (oneLow W Good β) where
  hashes H q s := by simp [askZ, one₀, PMF.pure_map]
  uses _ := rfl
  asks q s H := by simp [oneLow, PMF.pure_map]
  calls := by
    rintro (z | l | b) s H T
    · rfl
    · rfl
    · refine eval_low β (Cost.map ?_ _) H T
      exact Cost.subst (w := fun _ => 0) (fun q => Cost.ask (R := RZZ C c k) (.inl q)) (Cost.zero _)
  outs n s H T := by
    refine eval_low β ?_ H T
    simp only [one₀]
    split
    · exact .pure _ _
    have a : ∀ q, (askH (C := C) (c := c) (k := k) (RR := KR C c k) q).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 :=
      fun q => Cost.ask (R := RZZ C c k) (.inl (.inl q))
    refine Cost.map (Cost.bind (n := 0) (m := 0) (Cost.bind (n := 0) (m := 0) (a _) fun r => ?_) fun o => ?_) _
    · split
      exacts [Cost.bind (n := 0) (m := 0) (a _) fun _ => .pure _ _, .pure _ _]
    · split
      exacts [(a _).map _, .pure _ _]

variable {S : Scheme Bytes (RB Bytes Block) ℕ}

theorem engine₀_uses (K : Kit S Digest) (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ) (blank) :
    (engine₀ β K X blank).Uses used := opened_uses K X blank _ (fun _ => rfl) fun _ => rfl

variable {V : Inner C c k M} (hV : V.Uses used) (D : Uc.Dummy S) (bytes : Digest → Bytes) (blank : Digest)
  (nameOf : Site → Option (Name C)) (v : Bool) (u : ℕ) (lim : ℕ∞)
  (Z : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α)
  (j : List (S.CK × Bytes × List Bytes) → Comp Bytes (RB Bytes Block) γ)
include hV

/-- **Raising the engine keeps the law.** -/
theorem raised_law : wOneP (one₀ W Good) [] (toProg (midJ D ((raised β V).engine bytes blank (Name C)) v
      (fun _ => outWide (RCC C c k) bytes blank nameOf) u lim Z j)) =
    wOneP (oneLow W Good β) [] (toProg (midJ D (V.engine bytes blank (Name C)) v
      (fun _ => outWide (RLC C c k) bytes blank nameOf) u lim Z j)) := by
  classical
  exact (congrArg (fun p => wOneP _ _ (toProg p)) (midJ_comp hV _ D nameOf v u lim Z j)).trans
    (law_phys (lowered_joint W Good β) [] _ (joint_law β))

/-- **A bound for every side function is a bound.** -/
theorem raised_le {F : (α × Mid D) × γ → Prop} {ε}
    (h : ∀ T, Pr (wOneP (one₀ W Good) [] (toProg (midJ D ((raisedAt β T V).engine bytes blank (Name C)) v
      (fun _ => outWide (RCC C c k) bytes blank nameOf) u lim Z j))) F ≤ ε) :
    Pr (wOneP (one₀ W Good) [] (toProg (midJ D ((raised β V).engine bytes blank (Name C)) v
      (fun _ => outWide (RCC C c k) bytes blank nameOf) u lim Z j))) F ≤ ε := by
  classical
  refine le_of_eq_of_le (congrArg (fun p => Pr (wOneP _ _ (toProg p)) F) (midJ_comp hV _ D nameOf v u lim Z j))
    (le_phys (lowered_joint W Good β) [] _ fun T => le_of_eq_of_le ?_ (h T))
  exact (congrArg (fun p => Pr (wOneP _ _ (toProg p)) F) (midJ_comp hV _ D nameOf v u lim Z j)).symm

end Sylvanite.Final.Uc.QF
