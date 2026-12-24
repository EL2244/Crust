import Sylvanite.Proof.Math.Uc.QMixTwoDefs
import Sylvanite.Proof.Math.Quantum.ClaimTools
import Sylvanite.Proof.Math.Quantum.ClientKeep
/-! Runs with programmed entries as games on a part of the oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Privacy
open Sylvanite.Comp hiding pure
variable {Q Q₁ Q₂ G σ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q} {ε : ℝ≥0∞}

/-- The program on `Φ · H₂`. -/
def fixC (S : Local R R₁ R₂) (H₂ : ∀ q, R₂ q) (c : Comp Q R α) : Comp Q₁ R₁ α :=
  (c.subst S.link).subst (Local.fixR' H₂)

theorem eval_fixC (S : Local R R₁ R₂) (H₁ H₂) (c : Comp Q R α) :
    (fixC S H₂ c).eval H₁ = c.eval (S.Φ H₁ H₂) := by
  rw [fixC, Local.eval_fixR', eval_subst_of _ _ _ (S.link_eval H₁ _)]

theorem cost_fixC (S : Local R R₁ R₂) (H₂) {c : Comp Q R α} {n} (h : c.QBound n) :
    (fixC S H₂ c).QBound n :=
  Cost.subst (w := Sum.elim (fun _ => 1) fun _ => 0) (by rintro (q | q); exacts [Cost.ask _, .pure _ _])
    (Cost.subst S.link_cost h)

theorem mean_fixC (S : Local R R₁ R₂) (law : S.Law) (c : Comp Q R α) (E : α → Prop) :
    Mean (fun H₂ => Pr (Sylvanite.out (unif R₁) (fixC S H₂ c) []) E) (Pr (Sylvanite.out (unif R) c []) E) := by
  rw [← law]
  have e : ((c.subst S.link).run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], [])).map Prod.fst =
      Sylvanite.out (unif R₂) (Prod.fst <$> (c.subst S.link).sim (keepR (ro (unif R₁))) []) [] := by
    rw [Sylvanite.out, run_map, run_keepR, PMF.map_comp, PMF.map_comp]; rfl
  rw [e]
  refine (mean_pr_out _ E).congr fun H₂ => congrArg (Pr · E) ?_
  rw [eval_map, eval_sim, Sylvanite.out, fixC, run_subst (c := c.subst S.link)]
  congr 2
  funext q L
  rcases q with q | q <;> simp [keepR, Local.fixR', PMF.pure_map]

theorem close_of_local (S : Local R R₁ R₂) (law : S.Law) {c c' : Comp Q R α}
    (h : ∀ H₂, Close ε (Sylvanite.out (unif R₁) (fixC S H₂ c) [])
      (Sylvanite.out (unif R₁) (fixC S H₂ c') [])) :
    Close ε (Sylvanite.out (unif R) c []) (Sylvanite.out (unif R) c' []) := fun E =>
  ⟨(mean_fixC S law c E).le_add (mean_fixC S law c' E) fun H => (h H E).1,
    (mean_fixC S law c' E).le_add (mean_fixC S law c E) fun H => (h H E).2⟩

theorem out_eq_law {M₁ : Reg Q₁} {c : Comp Q₁ R₁ α} {g : Game R₁ M₁ α}
    (h : ∀ H, c.eval H = lawAt g H) : Sylvanite.out (unif R₁) c [] = law g :=
  pmf_ext_ex fun _ hg => (mean_out c hg []).unique ((mean_law g hg []).congr fun H => by
    rw [Log.overlay_nil, h])

theorem eval_onPatch (P : Log Q R) (c : Comp Q R α) (H) : (onPatch P c).eval H = c.eval (P.overlay H) :=
  eval_subst_of _ _ _ (fun q => by cases e : P.get q <;> simp [e, Log.overlay]) c

theorem overlay_append (P P' : Log Q R) (H) : (P ++ P').overlay H = P.overlay (P'.overlay H) := by
  funext q
  have : Log.get (P ++ P') q = (P.get q).or (P'.get q) := List.dlookup_append ..
  simp only [Log.overlay, this]
  cases P.get q <;> simp

/-- The same register over another oracle. -/
@[reducible] def regOn (M : Reg Q) (D : Finset Q₁) : Reg Q₁ := { W := M.W, D := D, init := M.init }

/-- The oracle as a function of a smaller one. -/
structure Seen (R : Q → Type) (R₁ : Q₁ → Type) (M : Reg Q) where
  D : Finset Q₁
  Φ : (∀ q, R₁ q) → ∀ q, R q
  qm : Query R M → Query R₁ (regOn M D)
  σ_qm : ∀ q H, (qm q).σ H = q.σ (Φ H)

variable (V : Seen R R₁ M)

def Seen.step (k : ∀ g, σ → Comp (AP R₁) APR (RG g × σ)) :
    ∀ x : Op R M ⊕ G, σ → Game R₁ (regOn M V.D) (SumR OpR RG x × σ)
  | .inl (.act J), s => (·, s) <$>
      ask (Q := Op R₁ (regOn M V.D) ⊕ AP R₁) (R := SumR OpR APR) (.inl (.act J))
  | .inl (.query q), s => (·, s) <$>
      ask (Q := Op R₁ (regOn M V.D) ⊕ AP R₁) (R := SumR OpR APR) (.inl (.query (V.qm q)))
  | .inr g, s => inGame (k g s)

/-- `k` does to the small oracle what `h` does to the large one. -/
def Seen.Tracks (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R))
    (k : ∀ g, σ → Comp (AP R₁) APR (RG g × σ)) : Prop :=
  ∀ g s H, ((h g s).eval (V.Φ H)).map (fun o => (o.1, o.2.overlay (V.Φ H))) =
    ((k g s).run tabP H).map fun o => (o.1, V.Φ o.2)

theorem lift_of_map_eq {α β γ : Type} {p : PMF α} {p' : PMF β} {f : α → γ} {f' : β → γ}
    (h : p.map f = p'.map f') : Lift (fun a b => f a = f' b) 0 p p' := by
  have := (Lift.of_map_eq (ε := 0) h).trans (Lift.of_eq_map (ε := 0) (p := p'.map f') rfl)
  exact this.mono (by rintro a b ⟨c, rfl, e⟩; exact e) (by simp)

theorem Seen.evalAt_patched {h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)} {k} (hk : V.Tracks h k)
    (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s H) :
    evalAt (Prod.fst <$> c.sim (patched (fun _ => false) h) ([], s)) (V.Φ H) =
      lawAt (Prod.fst <$> c.sim (V.step k) s) H := by
  rw [evalAt, lawAt, run_map, run_map, run_sim, run_sim]
  simp only [PMF.map_comp]
  refine run_fst_eq (fun a b => a.1.2 = b.1 ∧ a.2.1 = b.2.1 ∧ a.1.1.overlay (V.Φ H) = V.Φ b.2.2) ?_ c
    ⟨rfl, rfl, rfl⟩
  rintro ((J | q) | g) ⟨⟨P, s⟩, ψ, u⟩ ⟨_, _, H'⟩ ⟨rfl, rfl, e⟩
  · simp only [compose, patched, Seen.step, run_map, run_ask, stepAt, opAt, PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, e⟩
  · simp only [compose, patched, Seen.step, run_map, run_ask, stepAt, opAt, PMF.pure_map]
    refine .pure ⟨trivial, rfl, ?_, e⟩
    simp only [V.σ_qm, id]; rw [← e]; rfl
  · have := lift_of_map_eq (hk g s H')
    simp only [compose, patched, Seen.step, run_map, run_stepAt_liftR, eval_eq_run, PMF.map_comp,
      Bool.false_eq_true, if_false, eval_onPatch]
    erw [run_stepAt_liftR]
    simp only [PMF.map_comp]
    simp only at e
    rw [e]
    refine Lift.map_iff (this.mono ?_ le_rfl)
    rintro a b x
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 x
    simp only at e₁ e₂
    exact ⟨congrArg Prod.fst e₁, congrArg Prod.snd e₁, rfl, by
      simp only [Function.comp, overlay_append, e, e₂]⟩

theorem Seen.step_cost {rel : Q₁ → Prop} {k : ∀ g, σ → Comp (AP R₁) APR (RG g × σ)} {w : G → ℕ}
    (hk : ∀ g s, (k g s).QBound (w g)) (x : Op R M ⊕ G) (s) :
    (V.step k x s).Cost (wq rel) (weight 1 w x) := by
  rcases x with (J | q) | g
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _
  · exact Cost.subst (w := fun _ => 1) (fun x => (Cost.ask _).mono (by
      cases x <;> simp only [wq, weight] <;> split_ifs <;> simp)) (hk g s)

/-- Replacing the calls one by one. -/
theorem Seen.close {rel : Q₁ → Prop} {h h' : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)} {k k'}
    (hk : V.Tracks h k) (hk' : V.Tracks h' k') {w wS : G → ℕ} (c₁ : ∀ g s, (k g s).QBound (w g))
    (c₂ : ∀ g s, (k' g s).QBound (w g)) {B n : ℕ} {δ}
    (e : ∀ g s, QCC (M := regOn M V.D) rel (wS g * δ) B B (inGame (k g s)) (inGame (k' g s)))
    {c : Comp (Op R M ⊕ G) (SumR OpR RG) α} (hB : c.Cost (weight 1 w) B) (hn : c.Cost (weight 0 wS) n)
    (s) {a a' : Comp Q₁ R₁ α}
    (ha : ∀ H, a.eval H = (den ask (Prod.fst <$> c.sim (patched (fun _ => false) h) ([], s))).eval (V.Φ H))
    (ha' : ∀ H, a'.eval H =
      (den ask (Prod.fst <$> c.sim (patched (fun _ => false) h') ([], s))).eval (V.Φ H)) :
    Close (n * δ) (Sylvanite.out (unif R₁) a []) (Sylvanite.out (unif R₁) a' []) := by
  rw [out_eq_law fun H => (ha H).trans ((eval_den _ _).trans (V.evalAt_patched hk c s H)),
    out_eq_law fun H => (ha' H).trans ((eval_den _ _).trans (V.evalAt_patched hk' c s H))]
  refine QCC.close (rel := rel) (TK := 0) (qcc_sim (weight 1 w) (weight 0 wS) (V.step_cost c₁) (V.step_cost c₂)
    (B := B) ?_ hB hn (by omega) s) fun _ => .pure _ _
  rintro ((J | q) | g) s
  exacts [(WE.refl _).qcc, (WE.refl _).qcc, e g s]

theorem Seen.tracks_reads {h : Comp Q R (α × Log Q R)} {k : Comp Q₁ R₁ α} (H)
    (e : h.eval (V.Φ H) = (k.eval H).map (·, [])) :
    (h.eval (V.Φ H)).map (fun o => (o.1, o.2.overlay (V.Φ H))) =
      ((reads k).run tabP H).map fun o => (o.1, V.Φ o.2) := by
  have : (reads k).run tabP H = (k.eval H).map (·, H) := by
    rw [← eval_eq_run, reads, run_subst]
    clear e
    induction k with
    | pure a => rfl
    | query q k ih => simp [askP, tabP] at ih ⊢; exact ih _
    | sample p k ih => simp only [run_sample, ih]
  rw [e, this, PMF.map_comp, PMF.map_comp]; rfl

/-- Without entries it does not matter who reads them. -/
theorem patchedLaw_none {h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)}
    (hh : ∀ g s H, ∀ o ∈ ((h g s).eval H).support, o.2 = []) (b b' : G → Bool)
    (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s) : patchedLaw b h c s = patchedLaw b' h c s := by
  refine qrom_congr fun H => ?_
  suffices evalAt (Prod.fst <$> c.sim (patched b h) ([], s)) H =
    evalAt (Prod.fst <$> c.sim (patched b' h) ([], s)) H from this
  simp only [evalAt, run_map, run_sim, PMF.map_comp]
  refine run_fst_eq (fun a b => a = b ∧ a.1.1 = []) ?_ c ⟨rfl, rfl⟩
  rintro ((J | q) | g) ⟨⟨P, s⟩, ψ, u⟩ _ ⟨rfl, rfl⟩
  · simp only [compose, patched, run_map, run_ask, stepAt, PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
  · simp only [compose, patched, run_map, run_ask, stepAt, PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨trivial, rfl, rfl⟩
  · have : ∀ x : Bool, (if x then h g s else onPatch [] (h g s)).eval H = (h g s).eval H := fun x => by
      cases x <;> simp [eval_onPatch]
    simp only [compose, patched, run_map, run_stepAt_liftR, eval_eq_run, PMF.map_comp, this]
    exact .of_map _ _ _ fun o ho => ⟨rfl, rfl, by simp [hh g s H o ho]⟩

theorem patched_RC {h h' : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)} {w : G → ℕ} (b)
    (e : ∀ g s, Seeds.RC (w g * ε) (h g s) (h' g s)) {c : Comp (Op R M ⊕ G) (SumR OpR RG) α} {n}
    (hn : c.Cost (weight 0 w) n) (s) :
    Seeds.RC (n * ε) (c.sim (patched b h) s) (c.sim (patched b h') s) := by
  induction hn generalizing s with
  | pure a n => exact Seeds.RC.refl _
  | sample p k n _ ih => exact Seeds.RC.right (coin p) fun b => ih b s
  | query x k n _ ih =>
    rw [Nat.cast_add, add_mul]
    refine Seeds.RC.bind ?_ fun o => ih o.1 o.2
    rcases x with (J | q) | g
    · exact Seeds.RC.refl _
    · exact Seeds.RC.refl _
    · simp only [patched, map_def]
      refine (Seeds.RC.bind (δ := 0) ?_ fun _ => Seeds.RC.refl _).mono (add_zero _).le
      cases b g
      exacts [((e g s.2).subst _).subst _, (e g s.2).subst _]

end Sylvanite.Final.Uc
