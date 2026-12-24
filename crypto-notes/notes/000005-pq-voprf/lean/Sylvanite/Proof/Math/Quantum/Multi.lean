import Sylvanite.Spec.QuantumMulti
import Sylvanite.Proof.Math.Quantum.TableLaw
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.Peek
import Sylvanite.Spec.Lemmas.Eqns.Spec.QuantumMulti
/-! Programs with several outer reads per query, when the outer oracle is a function of the state. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q₁ Q₂ Y β α τ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {k : ℕ}
  {D₂ : Finset Q₂} {M : Reg Q₁} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]

/-- The Kraus operators of each call when the outer oracle is `H t` in state `t`. -/
noncomputable def krausM (H : τ → ∀ q, R₂ q) (g : ∀ y, τ → PMF (RY y × τ)) :
    ∀ x : MOp β R₁ R₂ M D₂ k ⊕ Y, Log Q₁ R₁ × τ →
    KProg (Bas R₁ M) (SumR MOpR RY x × (Log Q₁ R₁ × τ))
  | .inl (.act I), s => .query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, s)
  | .inl (.query m), s => (·, s) <$> apply (cquery s.1 (m.F (H s.2)))
  | .inl (.ap x), s => (fun o => (o.1, o.2, s.2)) <$> co (.inr x) s.1
  | .inl (.peek q), s => (fun o => (o.1, o.2, s.2)) <$> cpeek q s.1
  | .inl (.meas e), s => (·, s) <$> cmeas e s.1
  | .inr y, s => (fun o => (o.1, s.1, o.2)) <$> coin (g y s.2)

/-- The vector with the slots in the state `a w`. -/
noncomputable def held (a : M.W → Held R₂ D₂ k) (ψ : Vec (Bas R₁ M)) :
    Vec (Bas R₁ (M.held R₂ D₂ k)) := fun b => if b.1.2 = a b.1.1 then ψ (b.1.1, b.2) else 0

variable {a a' : M.W → Held R₂ D₂ k} (ψ : Vec (Bas R₁ M))

theorem nsq_held : nsq (held a ψ) = nsq ψ := by
  simp only [nsq, held, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun db _ => ?_
  rw [Finset.sum_eq_single (a w)] <;> simp +contextual

theorem start_held : start R₁ (M.held R₂ D₂ k) = held (fun _ _ => none) (start R₁ M) := by
  funext b; simp only [start, held]; split_ifs <;> rfl

theorem onW_held (K : Matrix M.W M.W ℂ) (c : Held R₂ D₂ k) :
    onW (M := M.held R₂ D₂ k) (onLeft (Equiv.refl _) K) (held (fun _ => c) ψ) =
      held (fun _ => c) (onW K ψ) := by
  funext b
  simp only [onW, held, onLeft, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Matrix.of_apply, Equiv.refl_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single c] <;> simp +contextual [h]
  · refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases e : d = c <;> simp [e, h]

theorem swap_held (x : M.D) : swap (M := M.held R₂ D₂ k) x (held a ψ) = 
    held a (swap (M := M) x ψ) := by
  funext b; simp only [swap, held, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

theorem take_held (x : M.D) (r) : take (M := M.held R₂ D₂ k) x r (held a ψ) = 
    held a (take (M := M) x r ψ) := by
  funext b; simp only [take, held, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl

theorem proj_held (p : Db R₁ M → Prop) :
    proj (fun b : Bas R₁ (M.held R₂ D₂ k) => p b.2) (held a ψ) = held a (proj (fun b => p b.2) ψ) := by
  funext b; simp only [proj, held, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl

theorem read_held (x : M.D) (o) : readKraus (M := M.held R₂ D₂ k) x o (held a ψ) =
    held a (readKraus (M := M) x o ψ) := by
  cases o <;> simp only [readKraus, LinearMap.comp_apply, swap_held, take_held]
  exact proj_held _ fun db => db x = none

theorem swapAt_held {L} {q' : Query R₁ (M.held R₂ D₂ k)} {q : Query R₁ M}
    (h : ∀ w, q'.at' (w, a w) = q.at' w) : swapAt L q' (held a ψ) = held a (swapAt L q ψ) := by
  funext ⟨⟨w, c⟩, db⟩
  by_cases e : c = a w
  · subst e
    have : target L q' (w, a w) = target L q w :=
      Option.ext fun x => by rw [target_eq_some, target_eq_some, h]
    simp only [swapAt, LinearMap.coe_mk, AddHom.coe_mk, this]
    cases t : target L q w <;> simp [held, swap_held, t]
  · simp only [swapAt, LinearMap.coe_mk, AddHom.coe_mk]
    cases target L q' (w, c) <;> simp [held, swap_held, e]

theorem ctrl_held {L} {q' : Query R₁ (M.held R₂ D₂ k)} {q : Query R₁ M}
    (h : ∀ G w, q'.σ G (w, a w) = (q.σ G w, a' (q.σ G w))) :
    ctrl L q' (held a ψ) = held a' (ctrl L q ψ) := by
  funext ⟨⟨v, c⟩, db⟩
  simp only [ctrl, LinearMap.funLeft_apply, held]
  generalize hG : (view (M := M) L db).total = G
  have hG' : (view (M := M.held R₂ D₂ k) L db).total = G := hG
  rw [hG']
  by_cases e : c = a' v
  · have : (q'.σ G).symm (v, c) = ((q.σ G).symm v, a ((q.σ G).symm v)) := by
      rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply, e]
    rw [this, if_pos rfl, if_pos e]
  · rw [if_neg e, if_neg]
    intro e'
    have := h G ((q'.σ G).symm (v, c)).1
    rw [← e', Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.injEq] at this
    exact e (this.1 ▸ this.2)

theorem fn_loaded (m : Multi R₁ R₂ M D₂ k) (H : ∀ q, R₂ q) (w j c) (h : m.p j w = some c) :
    Held.fn (D₂ := D₂) (fun j => entryOf H (m.p j w)) c = H c := by
  have hc := m.dom j w c h
  have e : (fun j => entryOf (D₂ := D₂) H (m.p j w)) = fun j => ((m.p j w).bind fun c =>
      if h : c ∈ D₂ then some (⟨c, h⟩ : D₂) else none).map fun x => ⟨x, H x⟩ := by
    funext i; cases m.p i w <;> simp only [entryOf, Option.bind_none, Option.bind_some, Option.map_none]
    split_ifs <;> rfl
  rw [Held.fn, dif_pos hc, e]
  exact tab_loaded (fun x : D₂ => H x) (j := j) (by simp [h, hc])

theorem cquery_multi (m : Multi R₁ R₂ M D₂ k) (H : ∀ q, R₂ q) (L) :
    cquery L m.fed (held (fun w j => entryOf H (m.p j w)) ψ) =
      held (fun w j => entryOf H (m.p j w)) (cquery L (m.F H) ψ) := by
  have s := fun φ => swapAt_held (L := L) (q' := m.fed) (q := m.F H)
    (a := fun w j => entryOf H (m.p j w)) φ fun w => m.at_eq _ _ w (fn_loaded m H w)
  simp only [cquery, LinearMap.comp_apply, s]
  rw [ctrl_held (q := m.F H) (a' := fun w j => entryOf H (m.p j w)) _ fun G w =>
    Prod.ext (m.σ_eq _ _ w (fn_loaded m H w) G) (by simp only [m.keeps]; rfl), s]

variable {hash : ∀ q, Comp Y RY (R₂ q)} {g : ∀ y, τ → PMF (RY y × τ)} {H : τ → ∀ q, R₂ q}

variable (hash g H D₂) in
/-- In state `t` the outer oracle answers `H t` on `D₂` and keeps the state. -/
def Answers : Prop := ∀ t, ∃ H', (readAll hash D₂.toList).run g t = PMF.pure (H', t) ∧
  ∀ c ∈ D₂, H' c = H t c

theorem Answers.of (h : ∀ q t, (hash q).run g t = PMF.pure (H t q, t)) : Answers D₂ hash g H :=
  fun t => let ⟨H', e, h'⟩ := run_readAll (fun q => h q t) D₂.toList
    ⟨H', e, fun c hc => h' c (Finset.mem_toList.2 hc)⟩

variable (hA : Answers D₂ hash g H)
include hA

theorem wp_outer {N : Reg Q₁} (m : Mixed R₁ N R₂ D₂) (L t f φ) :
    wp ((cop (β := β) (.oracle L m)).sim (kop hash g) t) f φ = f ((), t) (ctrl L (m.q (H t)) φ) := by
  obtain ⟨H', e, hH⟩ := hA t
  rw [wp_cop, kop, wp_sample, e, ex_pure, wp_map, wp_apply, m.q_congr hH]

open Classical in
theorem wp_loadsM (m : Multi R₁ R₂ M D₂ k) (L t) {l : List (Fin k)} (hl : l.Nodup) (a f) :
    wp ((m.loads (β := β) L l).sim (kop hash g) t) f (held a ψ) =
      f ((), t) (held (fun w j => if j ∈ l then
        Equiv.swap none (entryOf (H t) (m.p j w)) (a w j) else a w j) ψ) := by
  induction l generalizing a with
  | nil => simp [Multi.loads]; try rfl
  | cons j l ih =>
    rw [Multi.loads, sim_bind, wp_bind, wp_outer hA]
    rw [ctrl_held (q := ⟨fun _ => none, fun _ => 1, by simp, by simp, by simp⟩)
      (a' := fun w => flipAt j (entryOf (H t) (m.p j w)) (a w)) ψ fun G w => rfl]
    refine (ih (List.nodup_cons.1 hl).2 _).trans ?_
    congr 2
    funext w i
    by_cases e : i = j
    · subst e
      rw [if_neg (List.nodup_cons.1 hl).1, if_pos List.mem_cons_self]
      exact (Function.update_self ..).trans (by congr)
    · have : flipAt j (entryOf (D₂ := D₂) (H t) (m.p j w)) (a w) i = a w i :=
        Function.update_of_ne e ..
      simp only [this, List.mem_cons, e, false_or]

theorem wp_compileM (x : MOp β R₁ R₂ M D₂ k ⊕ Y) (L t) (f : _ × Log Q₁ R₁ × τ → _ → ℝ≥0∞) :
    wp ((compileM x L).sim (kop hash g) t) (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ)
      (held (fun _ _ => none) ψ) =
    wp (krausM H g x (L, t)) (fun o φ => f o (held (fun _ _ => none) φ)) ψ := by
  rcases x with (I | m | x | q | e) | y
  · simp only [compileM, wp_sim_map, wp_cop, krausM, kop]
    exact Finset.sum_congr rfl fun j _ => congrArg (f _) (onW_held ψ _ _)
  · simp only [compileM, sim_bind, wp_bind, wp_sim_map, krausM, wp_map, wp_apply,
      wp_loadsM ψ hA _ _ _ (List.nodup_finRange k), List.mem_finRange, if_true, wp_mixed,
      Equiv.swap_apply_left]
    rw [Mixed.co, if_pos (show ∀ w, (Mixed.ofQuery m.fed).rgt w = none from fun _ => rfl), wp_map, wp_apply]
    erw [cquery_multi, wp_loadsM _ hA _ _ _ (List.nodup_finRange k)]
    simp only [List.mem_finRange, if_true, Equiv.swap_apply_right]
    rfl
  · refine (wp_ap hash g x L t f _).trans ?_
    simp only [krausM, wp_map]
    rcases x with x | ⟨x, r⟩
    swap; · rfl
    simp only [co, cread]
    cases L.get x with
    | some r => rfl
    | none =>
      simp only [wp_map]
      split_ifs
      · simp only [wp_measure, LinearMap.comp_apply, swap_held, take_held]
      · simp only [wp_coin]
  · simp only [compileM, wp_sim_map, krausM, wp_map, cpeek, AP.compile]
    cases L.get q with
    | some r => rfl
    | none =>
      simp only [wp_map, wp_sim_map]
      split_ifs
      · erw [wp_cop]
        simp only [kop, wp_map, wp_measure, read_held]
        exact Finset.sum_congr rfl fun o _ => by cases o <;> rfl
      · simp only [wp_map, wp_sim_map, wp_coin]
        erw [wp_sample]
        rfl
  · simp only [compileM, wp_sim_map, krausM, wp_map]
    erw [wp_cop]
    simp only [kop, wp_map, cmeas, wp_measure]
    refine Finset.sum_congr rfl fun i _ => congrArg (f _) ?_
    exact proj_held ψ fun db => e (view L db) = i.1
  · simp only [compileM, sim_ask, wp_sim_map, krausM, kop, wp_map, wp_coin]; rfl

theorem wp_simM (c : MProg β R₁ R₂ M D₂ k Y RY α) (L t) (f : α × Log Q₁ R₁ × τ → _ → ℝ≥0∞) :
    wp ((c.simE compileM L).sim (kop hash g) t) (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ)
      (held (fun _ _ => none) ψ) =
    wp (c.sim (krausM H g) (L, t)) (fun o φ => f o (held (fun _ _ => none) φ)) ψ := by
  induction c generalizing L t ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b ψ L t
  | query x c ih =>
    erw [Comp.simE, sim_bind, wp_bind, sim_query, wp_bind]
    simp only [← ih]
    refine Eq.trans (congrArg (wp _ · _) ?_) (wp_compileM ψ hA x L t fun a φ =>
      wp (((c a.1).simE compileM a.2.1).sim (kop hash g) a.2.2)
        (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) φ)
    funext o φ
    rcases o with ⟨_ | a, u⟩ <;> rfl

/-- On the full database, the expectation of f under the compiled program equals its weakest precondition under the
Kraus simulation from the start state. -/
theorem ex_dense (c : MProg β R₁ R₂ M D₂ k Y RY α) (t) (f : α × Log Q₁ R₁ × τ → ℝ≥0∞) :
    Ex ((den hash (CProg.run (c.simE compileM []))).run g t)
      (fun o => o.1.elim 0 fun a => f (a.1, a.2, o.2)) =
      wp (c.sim (krausM H g) ([], t)) (out f) (start R₁ M) := by
  have h := wp_simM (start R₁ M) hA c [] t (out f)
  simp only [out, nsq_held] at h
  refine Eq.trans ?_ h
  rw [ex_den, wp_run, ← start_held]
  refine congrArg (wp _ · _) ?_
  funext o φ
  rcases o with ⟨_ | _, u⟩ <;> simp [out]

end Sylvanite.Quantum
