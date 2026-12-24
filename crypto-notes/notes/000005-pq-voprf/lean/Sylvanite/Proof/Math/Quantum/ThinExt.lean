import Sylvanite.Spec.Math.Quantum.ThinExt
import Sylvanite.Spec.QuantumTry
import Sylvanite.Proof.Math.Quantum.ThinTyped
import Sylvanite.Proof.Math.Quantum.Peek
import Sylvanite.Proof.Math.Quantum.PhysAlg
/-! The thin extractor as an online extractor. It keeps the rest of the proof system's oracle in a
table of its own; this form serves the analysis only. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

namespace ProofSys.Thin
variable {St Ctx Wit Q₂ Y : Type} {P : ProofSys St Ctx Wit} (E : P.Thin) {R₂ : Q₂ → Type}
  {RY : Y → Type} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg (P.Q ⊕ Q₂)}

theorem mixedAt_congr (q : Query (SumR P.R R₂) M) {H H' : ∀ q, P.R q}
    (h : ∀ c ∈ M.left.D, H' c = H c) : E.mixedAt H' q = E.mixedAt H q := by
  have : ∀ H₂ G, q.σ (E.carve.join G (joinH H' H₂)) = q.σ (E.carve.join G (joinH H H₂)) :=
    fun H₂ G => Equiv.ext fun w => q.reads _ _ w fun c e => by
      rcases c with c | c
      · simp only [Carve.join, joinH, h c (by simpa using q.dom w _ e)]
      · rfl
  simp only [mixedAt, Carve.mixed, this]

theorem stepO_at (ctx : St → Ctx) (H) (x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y) (t) :
    (E.stepO (RY := RY) ctx x t).subst (atR H) = E.stepAt H ctx x t := by
  have l : ∀ {γ} (c : Prog R₂ (E.reg R₂ M) (Q₂ ⊕ Y) (SumR R₂ RY) γ),
      (liftL c).subst (atR H) = c := fun c => by rw [liftL, subst_subst]; exact subst_ask_id c
  have s : ∀ {γ} (c : Comp E.TQ E.TR γ) L, (c.sim (E.tO (RY := RY) (M := M)) L).subst (atR H) =
      CProg.run (c.sim (E.tAt H) L) := fun c L => by
    unfold CProg.run
    rw [subst_sim, subst_sim]
    congr 1; funext x L
    rcases x with q | t | g
    exacts [rfl, l _, l _]
  rcases x with (I | q) | (q | q) | v | y
  · exact l _
  · obtain ⟨H', e, e'⟩ := subst_atR_liftR (RX := SumR OpR (SumR R₂ RY))
      (X := Op R₂ (E.reg R₂ M) ⊕ (Q₂ ⊕ Y)) H M.left.D.toList
    simp only [stepO, subst_bind]
    erw [e']
    refine (l _).trans ?_
    simp only [stepAt]
    rw [E.mixedAt_congr q fun c hc => e c (Finset.mem_toList.2 hc)]
  · simp only [stepO, stepAt, subst_map, s]
  · exact l _
  · simp only [stepO, stepAt, subst_map, s]
  · exact l _

theorem step'_eq (ctx : St → Ctx) (x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y) (t) :
    E.step' (RY := RY) ctx x t = (fun o => (o.1.1, o.1.2, o.2)) <$>
      (E.stepO ctx x t.1).sim (keepL (Sylvanite.ro (unif P.R))) t.2 := by
  rcases x with (I | q) | (q | q) | v | y <;> rfl

/-- Under any handler into Kraus programs, the table is a function drawn in advance. -/
theorem mean_qext {B σ α : Type} [Fintype B] {κ : ∀ x : Op R₂ (E.reg R₂ M) ⊕ (Q₂ ⊕ Y), σ →
      KProg B (SumR OpR (SumR R₂ RY) x × σ)} (hκ : ∀ x s, Sub (κ x s))
    {f : (α × (Log E.T E.TD × Bool)) × σ → Vec B → ℝ≥0∞} (hf : ∀ a φ, f a φ ≤ nsq φ) (ctx)
    (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY (Option Wit)) α) (t L s ψ) :
    Mean (fun H => wp ((A.sim (E.stepAt (Log.overlay L H) ctx) t).sim κ s) f ψ)
      (wp ((A.sim (E.step' ctx) (t, L)).sim κ s) (fun o => f ((o.1.1, o.1.2.1), o.2)) ψ) := by
  have m := mean_wp hκ hf (A.sim (E.stepO ctx) t) L s ψ
  simp only [subst_sim, stepO_at] at m
  rw [sim_sim (h := E.stepO ctx), wp_sim_map] at m
  rwa [funext₂ (E.step'_eq ctx)]

/-- The Kraus operators of the extractor's own calls. -/
noncomputable def tK (H : ∀ q, P.R q) {N : Reg E.T} :
    ∀ x : E.TQ, Log E.T E.TD → KProg (Bas E.TD N) (E.TR x × Log E.T E.TD)
  | .inl q, L => .pure (H q, L)
  | .inr (.inl t), L => cpeek t L
  | .inr (.inr g), L => (·, L) <$> cmeas g L

section Fixed
variable {σ α : Type} {H : ∀ q, P.R q} {H₂ : ∀ q, R₂ q}
  {hash : ∀ q, Comp (Q₂ ⊕ Y) (SumR R₂ RY) (R₂ q)} {g : ∀ y, σ → PMF (SumR R₂ RY y × σ)}

theorem wp_tAt (c : Comp E.TQ E.TR α) (L s F ψ) :
    wp ((CProg.run (c.sim (E.tAt (M := M) H) L)).sim (kstep hash g) s) F ψ =
      wp (c.sim (E.tK H) L) (fun o => F (o, s)) ψ := by
  rw [wp_run]
  induction c generalizing L ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b L ψ
  | query x k ih =>
    rw [sim_query, wp_sim_bind, wp_sim_query]
    rcases x with q | t | e
    · exact ih _ L ψ
    · simp only [tAt, tK, wp_peekC, ih]
    · simp only [tAt, tK, wp_sim_map, wp_map]
      erw [wp_cop]
      simp only [kop, wp_map, ih]

theorem wp_try {N : Reg E.T} (p : Comp P.Q P.R α) (L)
    {F : Option (α × Unit) × Log E.T E.TD → Vec (Bas E.TD N) → ℝ≥0∞} (h : ∀ L φ, F (none, L) φ = 0)
    (ψ) : wp ((p.simE (fun q (u : Unit) => Option.map (·, u) <$> E.tryRead
      (fun q => E.tcall (.inl q)) (fun t => E.tcall (.inr (.inl t))) q) ()).sim (E.tK H) L) F ψ =
    wp ((p.subst (E.at H)).sim cread L) (fun o => F (some (o.1, ()), o.2)) ψ := by
  induction p generalizing L ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b L ψ
  | query q k ih =>
    refine (wp_sim_bind _ _ _ L F ψ).trans ?_
    rw [subst_query, wp_sim_bind]
    simp only [tryRead, Thin.at]
    cases E.src q with
    | none => exact ih _ L ψ
    | some t =>
      simp only [Option.elim, wp_sim_map, tcall, sim_ask, tK]
      rw [wp_cpeek _ _ fun L φ => h L φ]
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih _ _ φ)

theorem wp_stepAt (ctx : St → Ctx) (hh : ∀ q s, (hash q).run g s = PMF.pure (H₂ q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H₂ q, s)) (x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y) (s L ψ)
    {F : SumR OpR (P.VR R₂ Y RY (Option Wit)) x × (Log E.T E.TD × Bool) → σ → _ → ℝ≥0∞}
    (h : ∀ a L s φ, F (a, L, false) s φ = 0) :
    wp ((E.stepAt H ctx x (L, true)).sim (kstep hash g) s) (fun o φ => F o.1 o.2 φ) ψ =
    wp (killed (E.step ctx) (E.carve.kraus (E.carve.dom_dom M) (joinH H H₂) fun y => g (.inr y)) x
      ((), L, s)) (fun o φ => F (o.1, o.2.2.1, true) o.2.2.2 φ) ψ := by
  have hr : ∀ q, (liftR (ask (R := SumR P.R R₂) (.inl q))).subst
      (atR (RX := fun _ : E.T => E.D) (joinH H H₂)) = .pure (H q) := fun _ => rfl
  rw [wp_killed_step]
  rcases x with (I | q) | (q | q) | v | y
  · refine Finset.sum_congr rfl fun j _ => congrArg (F _ _) ?_
    exact (congrArg (Matrix.mulVec · ψ) (E.onLeft_refl _)).trans (onDb_mulVec ψ)
  · obtain ⟨H', e', e⟩ := run_readAll (h := g) (s := s) (fun q => hh q s) M.D.toRight.toList
    simp only [stepAt, Thin.step, wp_sim_map, TProg.call, sim_ask, Carve.kraus, wp_map, wp_apply]
    erw [wp_run]
    simp only [wp_sim_bind, cop, sim_ask, kop, wp_map, wp_apply, wp_sample, e', ex_pure]
    rw [(E.mixedAt H q).q_congr (H' := H₂) fun c hc => e c (Finset.mem_toList.2 hc),
      ← (E.mixedAt H q).swapAt_eq L H₂]
    rfl
  · simp only [stepAt, Thin.step, wp_sim_map]
    erw [E.wp_tAt, Carve.wp_reads, E.read_at H hr]
    simp only [tryOwn, Thin.at]
    cases E.src q with
    | none => rfl
    | some t =>
      simp only [Option.elim, wp_sim_map, tcall, sim_ask, tK]
      exact wp_cpeek _ _ (fun L φ => by exact h ..) ψ
  · simp only [stepAt, wp_sim_map, sim_ask, kstep, wp_coin, h₁, ex_pure]
    rfl
  · simp only [stepAt, Thin.step, wp_sim_map]
    erw [E.wp_tAt, E.wp_check H hr]
    simp only [tryCheck, wp_sim_bind]
    refine (E.wp_try _ L (fun L φ => by exact h ..) ψ).trans ?_
    refine congrArg (wp _ · ψ) ?_
    funext o φ
    rcases o with ⟨_ | _, L'⟩
    · rfl
    simp only [wp_sim_bind, if_true, sim_subst, wp_sim_map, tcall, sim_ask, tK, wp_map]
    refine congrArg (wp _ · φ) ?_
    funext o φ
    refine congrArg (wp _ · φ) ?_
    funext W φ
    cases E.fin v.1 (ctx v.1) W
    exacts [h .., rfl]
  · simp only [stepAt, Thin.step, wp_sim_map, TProg.call, sim_ask, kstep, Carve.kraus, wp_map]
    rfl

theorem ends_dead (ctx : St → Ctx)
    (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY (Option Wit)) α) (L) :
    (A.sim (E.stepAt H ctx) (L, false)).Ends fun o => o.2.2 = false := by
  induction A generalizing L with
  | pure a => exact .pure _ rfl
  | sample p c ih => exact .sample _ _ fun b => ih b L
  | query x c ih =>
    have : (E.stepAt (RY := RY) H ctx x (L, false)).Ends fun o => o.2.2 = false := by
      rcases x with (I | q) | (q | q) | v | y <;> exact Ends.bind' _ fun o => .pure _ rfl
    refine this.bind ?_
    rintro ⟨a, L', _⟩ rfl
    exact ih a L'

theorem wp_runAt (ctx : St → Ctx) (hh : ∀ q s, (hash q).run g s = PMF.pure (H₂ q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H₂ q, s))
    (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY (Option Wit)) α) (v : α × σ → ℝ≥0∞)
    (s L ψ) : wp ((A.sim (E.stepAt H ctx) (L, true)).sim (kstep hash g) s)
      (Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) ψ =
    wp (A.sim (killed (E.step ctx) (E.carve.kraus (E.carve.dom_dom M) (joinH H H₂)
      fun y => g (.inr y))) ((), L, s)) (Quantum.out fun o => v (o.1, o.2.2.2)) ψ := by
  induction A generalizing s L ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b s L ψ
  | query x c ih =>
    rw [sim_query, wp_sim_bind, E.wp_stepAt ctx hh h₁ x s L ψ (F := fun a s φ =>
      wp (((c a.1).sim (E.stepAt H ctx) a.2).sim (kstep hash g) s)
        (Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) φ) fun a L s φ =>
      Nizk.wp_ends (E.ends_dead ctx (c a) L) _ (fun o φ e => by simp [Quantum.out, e]) ..,
      wp_sim_query]
    exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih ..)
end Fixed

theorem implements_qext : E.Implements (E.qext Y R₂ RY) := by
  intro ctx M DT hD σ α H₂ g h₁ A s v hv
  obtain rfl : DT = E.carve.dom M := Finset.ext fun t => (hD t).trans (E.carve.dom_dom M t).symm
  rw [ex_den]
  refine (E.mean_qext (kstep_sub _ g) (f := Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0)
    (fun a φ => ?_) ctx A ([], true) [] s _).congr fun H => ?_
  · exact mul_le_of_le_one_left' (by dsimp only; split_ifs <;> simp [hv])
  · exact E.wp_runAt ctx (fun q s => by rw [run_ask, h₁]) h₁ A v s [] _

omit E in
theorem ends_sim' {G G' σ α : Type} {RG : G → Type} {RG' : G' → Type} {c : Comp G RG α} {p}
    (h : c.Ends p) (g : ∀ q, σ → Comp G' RG' (RG q × σ)) (s) : (c.sim g s).Ends (p ·.1) := by
  induction h generalizing s with
  | pure a ha => exact .pure _ ha
  | query q _ _ ih => exact Ends.bind' _ fun o => ih _ _
  | sample p _ _ ih => exact .sample _ _ fun b => ih b s

theorem ends_chk (st ctx π) : (E.chk st ctx π).Ends fun o =>
    ∀ w, o.join = some w → ∃ W, E.fin st ctx W = some w := by
  refine Ends.bind' _ fun o => ?_
  rcases o with _ | ⟨_ | _, _⟩
  · exact .pure _ fun _ e => by cases e
  · exact .pure _ fun _ e => by cases e
  refine Ends.bind' _ fun xs => Ends.bind' _ fun W => .pure _ fun w e => ⟨W, ?_⟩
  cases h : E.fin st ctx W <;> simp_all

theorem cost_tO {γ} (c : Comp E.TQ E.TR γ) (L) (w : Q₂ ⊕ Y → ℕ) :
    (c.sim (E.tO (R₂ := R₂) (RY := RY) (M := M)) L).Cost (Sum.elim (weight 1 w) fun _ => 0) 0 := by
  refine Cost.sim (w := fun _ => 0) (fun x L => ?_) (Cost.zero c) L
  rcases x with q | t | e
  · exact (Cost.ask _).map _
  · refine Cost.liftL ?_
    simp only [tAt, peekC, AP.compile]
    cases L.get t with
    | some r => exact .pure _ _
    | none =>
      dsimp only; split
      · exact .query _ _ 0 fun _ => .pure _ _
      · exact .sample _ _ _ fun _ => .pure _ _
  · exact .query _ _ 0 fun _ => .pure _ _

theorem pr_qext {X : P.QExt R₂ Y RY} (hE : E.Implements X) (ctx) {M α σ}
    (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY Bool) α)
    (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) (s L) (Ev : α × σ → Prop) :
    Pr (((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q))
      ((A.subst P.verdict).sim (X.step ctx) X.init)).sim (serve₂ k) s).run
      (Sylvanite.ro (unif R₂)) L) (fun o => X.ok o.1.1.2 ∧ Ev (o.1.1.1, o.1.2)) =
    Pr (((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q)) ((A.subst P.verdict).sim
      ((E.qext Y R₂ RY).step ctx) (E.qext Y R₂ RY).init)).sim (serve₂ k) s).run
      (Sylvanite.ro (unif R₂)) L) fun o => (E.qext Y R₂ RY).ok o.1.1.2 ∧ Ev (o.1.1.1, o.1.2) := by
  classical
  have key : ∀ X' : P.QExt R₂ Y RY, E.Implements X' → Mean (fun H₂ => Filter.limsup (fun D =>
      Ex (window P.R D) fun H => wp ((A.subst P.verdict).sim (killed (E.step ctx)
        (E.carve.kraus (E.carve.dom_dom M) (joinH H (L.overlay H₂))
          fun y s => (serve₂ k (.inr y) s).eval (L.overlay H₂))) ((), [], s))
        (Quantum.out fun o => if Ev (o.1, o.2.2.2) then 1 else 0) (start _ _)) Filter.atTop)
      (Pr (((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q))
        ((A.subst P.verdict).sim (X'.step ctx) X'.init)).sim (serve₂ k) s).run
        (Sylvanite.ro (unif R₂)) L) fun o => X'.ok o.1.1.2 ∧ Ev (o.1.1.1, o.1.2)) := fun X' h => by
    have m := mean_out ((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q))
        ((A.subst P.verdict).sim (X'.step ctx) X'.init)).sim (serve₂ k) s)
      (g := fun o => if X'.ok o.1.2 then (if Ev (o.1.1, o.2) then 1 else 0) else 0)
      (fun o => by split_ifs <;> simp) L
    rw [Sylvanite.out, ex_map] at m
    rw [pr_eq_ex]
    convert m.congr fun H₂ => ?_ using 3
    · split_ifs <;> simp_all
    rw [eval_sim]
    exact (h ctx M _ (E.carve.dom_dom M) (L.overlay H₂)
      (fun y s => (serve₂ k y s).eval (L.overlay H₂)) (fun q s => by simp [serve₂, PMF.pure_map])
      (A.subst P.verdict) s (fun o => if Ev o then 1 else 0)
      fun o => by split_ifs <;> simp).limsup_eq.symm
  exact (key X hE).unique (key _ E.implements_qext)

theorem qext_sound {X : P.QExt R₂ Y RY} {Rel dl cm} (hE : E.Implements X) (hX : X.Sound Rel dl cm)
    (hfin : ∀ st ctx W w, E.fin st ctx W = some w → Rel st ctx w) :
    (E.qext Y R₂ RY).Sound Rel dl cm where
  wit ctx M v t := by
    have h := ends_sim' (E.ends_chk v.1 (ctx v.1) v.2) (E.tO (R₂ := R₂) (RY := RY) (M := M)) t.1.1
    have h' : (E.stepO (RY := RY) (M := M) ctx (.inr (.inr (.inl v))) t.1).Ends
        fun o => ∀ w, o.1 = some w → Rel v.1 (ctx v.1) w :=
      h.bind fun o h => .pure _ fun w e => have ⟨W, e⟩ := h w e; hfin _ _ W w e
    exact (ends_sim' h' _ t.2).bind fun o h => .pure _ h
  hash _ _ _ _ := rfl
  pass _ _ _ _ := rfl
  op ctx M o t w := by
    rcases o with I | q
    · exact (Cost.ask _).map _
    refine (cost_keepL (w := Sum.elim (weight 1 w) fun _ => 0) _ ?_ _).map _
    refine Cost.bind (n := 0) (m := 1) (Cost.subst (fun _ => Cost.ask _) (Cost.zero _)) fun H => ?_
    exact .query _ _ 1 fun _ => .query _ _ 0 fun _ => .query _ _ 0 fun _ => .pure _ _
  own ctx M q t w := (cost_keepL _ ((E.cost_tO _ _ w).map _) _).map _
  ver ctx M v t w := (cost_keepL _ ((E.cost_tO _ _ w).map _) _).map _
  bound ctx M α σ A T n hT hn k s L Ev := by
    classical
    refine (hX.bound ctx M A T n hT hn k s L Ev).trans (le_of_eq ?_)
    congr 3
    exact E.pr_qext hE ctx A k s L Ev

end ProofSys.Thin
end Sylvanite
