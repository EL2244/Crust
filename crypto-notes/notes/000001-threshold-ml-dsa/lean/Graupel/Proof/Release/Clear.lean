import Common.Channels.Quantum.Proof.Inline
import Common.Tools.Prog
import Graupel.Proof.Release.Reading
import Graupel.Statement.Release.Clear
/-! # Graupel: from the record on ciphertexts to the record in the clear -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_leaves {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P p) (e : ∀ a, P a → f a = g a) :
    p.bind f = p.bind g := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem serve_eq {I : σ → Prop} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (same : ∀ x s, I s → h x s = h' x s)
    (stay : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) : ∀ s, I s → p.serve h s = p.serve h' s := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun s i => congrArg (Prog.draw q) (funext fun b => ih b s i)
  | ask x k ih =>
    intro s i
    show (h x s).bind _ = (h' x s).bind _
    rw [← same x s i]
    exact bind_leaves (stay x s i) fun r u => ih r.1 r.2 u
theorem self_leaves (p : Prog Q R α) : Leaves (fun y => ∀ P, Leaves P p → P y) p := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun b => (ih b).mono fun y u P h => u P (h b)
  | ask x k ih => exact fun b => (ih b).mono fun y u P h => u P (h b)
theorem via_leaves {P : α → Prop} (h : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α} (l : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => ih r (l r)
theorem serve_leaves {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (l : Leaves P p) :
    ∀ s, Leaves (fun r => P r.1) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ => l
  | draw q k ih => exact fun s b => ih b (l b) s
  | ask x k ih => exact fun s => (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => ih r.1 (l r.1) r.2
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem forge_eq (C : Finset Party) (A : Adversary F T N) :
    forge F T N C A = (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N (answer F T N) C A) :=
  congrArg (Env.random Oracle.dist).Pr ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc keyGen _ _).trans rfl)))
theorem stays {p : Party → Secrets} (x : Move (scheme F T N)) (g : Config (scheme F T N)) (h : ∀ i, Reached (p i) (g.state i)) :
    Leaves (fun r => ∀ i, Reached (p i) (r.2.state i)) ((model F T N).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun c => c.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    refine Leaves.bind (P := fun r : (_ × State E) × _ => Reached (p i) r.1.2) (serve_leaves (P := fun r : _ × State E => Reached (p i) r.2) _ (via_leaves _ ?_) _) ?_
    · cases input (State.secrets (g.state i)) x with
      | none => exact h i
      | some y => exact Leaves.map _ (via_leaves _ ((self_leaves _).mono fun y u => .step (h i) u))
    · rintro ⟨⟨y, s⟩, z⟩ u j
      by_cases e : j = i
      · subst e; exact (congrArg (Reached _) (dif_pos rfl)).mpr u
      · exact (congrArg (Reached _) (dif_neg e)).mpr (h j)
theorem same_entries {κ : Keys} (right : E.Right κ) (pos : 0 < T) a K (g : Config (scheme F T N))
    (h : ∀ i, Reached (dealt F T N κ a K i) (g.state i)) (x) (r) : clearEntries F T N κ g x r = entries F T N g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold clearEntries entries
  dsimp only
  cases told : State.run (g.state i) run with
  | told t rid view live =>
    dsimp only
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some l =>
        obtain ⟨-, -, ⟨α, block⟩, iff⟩ := decrypts E κ T a _ g.state right pos (fun _ => ⟨rfl, rfl, rfl, rfl⟩) h i run t rid view live told b k m
        exact if_congr ⟨fun c => (iff α block l).2 (c α block), fun o α' block' => (iff α' block' l).1 o⟩ rfl rfl
  | _ => rfl
theorem rest_eq {κ : Keys} (right : E.Right κ) (pos : 0 < T) (C A) :
    fromKeys F T N (clearAnswer F T N κ) C A κ = fromKeys F T N (answer F T N) C A κ := by
  unfold fromKeys
  refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg (· >>= _) ?_))
  refine serve_eq (I := fun g => ∀ i, Reached (dealt F T N κ a K i) (g.1.state i)) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (stays F T N x g.1 u)) _ _ fun _ => .start
  exact congrArg (· <$> _) (funext fun r => by rw [same_entries F T N right pos a K g.1 u])
/-- The count in the clear costs ε more. -/
theorem bridge (C : Finset Party) (A : Adversary F T N) (ε : ℝ) (pos : 0 < T) (h0 : 0 ≤ ε) (h : E.Correct ε) :
    forgeClear F T N C A ≤ forge F T N C A + ε := by
  rw [forge_eq]
  let H := (Env.random Oracle.dist).answer
  let s₀ : (Env.random Oracle.dist).σ := fun _ => none
  let μ := lawWith H keyGen s₀
  have form (f : Keys → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).law (keyGen >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Oracle.dist).law (keyGen >>= f) = (lawWith H (keyGen.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have bad : ∑' r, μ r * (if ¬ E.Right r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have : keyGenDist = μ.map Prod.fst := Common.Channels.Quantum.lazy_eq_lawAns _ _ _
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Oracle.dist).law (keyGen >>= fun κ => fromKeys F T N (clearAnswer F T N κ) C A κ) True ≤
      (Env.random Oracle.dist).law (keyGen >>= fromKeys F T N (answer F T N) C A) True + .ofReal ε := by
    rw [form, form]
    refine le_trans ?_ (add_le_add le_rfl bad)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases u : E.Right r.1
    · rw [rest_eq F T N u pos]; exact le_self_add
    · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  unfold forgeClear Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]
/-- The other direction: the game in the clear is no easier than the game on ciphertexts, up to ε. -/
theorem back (C : Finset Party) (A : Adversary F T N) (ε : ℝ) (pos : 0 < T) (h0 : 0 ≤ ε) (h : E.Correct ε) :
    forge F T N C A ≤ forgeClear F T N C A + ε := by
  rw [forge_eq]
  let H := (Env.random Oracle.dist).answer
  let s₀ : (Env.random Oracle.dist).σ := fun _ => none
  let μ := lawWith H keyGen s₀
  have form (f : Keys → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).law (keyGen >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Oracle.dist).law (keyGen >>= f) = (lawWith H (keyGen.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have bad : ∑' r, μ r * (if ¬ E.Right r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have : keyGenDist = μ.map Prod.fst := Common.Channels.Quantum.lazy_eq_lawAns _ _ _
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Oracle.dist).law (keyGen >>= fromKeys F T N (answer F T N) C A) True ≤
      (Env.random Oracle.dist).law (keyGen >>= fun κ => fromKeys F T N (clearAnswer F T N κ) C A κ) True + .ofReal ε := by
    rw [form, form]
    refine le_trans ?_ (add_le_add le_rfl bad)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases u : E.Right r.1
    · rw [rest_eq F T N u pos]; exact le_self_add
    · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  unfold forgeClear Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]
theorem inClear : InClear := fun _ F T N C A => ⟨forge_eq F T N C A, fun ε p h r =>
  abs_le.2 ⟨by linarith [back F T N C A ε p h r], by linarith [bridge F T N C A ε p h r]⟩⟩
theorem root_step (e x y : ℝ) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) : (√(e + x) + y) ^ 2 + e ≤ (√(2 * e + x) + y) ^ 2 := by
  have a := Real.sq_sqrt (show 0 ≤ e + x by positivity)
  have b := Real.sq_sqrt (show 0 ≤ 2 * e + x by positivity)
  have c : √(e + x) ≤ √(2 * e + x) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right c hy]
theorem quantum_step (D ε o m c : ℝ) (hD : 0 ≤ D) (he : 0 ≤ ε) : quantumBound D ε o m c + ε ≤ quantumBound D (2 * ε) o m c := by
  unfold quantumBound
  have := root_step ε (2 ^ (-193 : ℝ) + (1.048 * (√(m + rejection c) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ))
    (√(D / 2 ^ 316) + D / 2 ^ 250) he (by positivity) (by positivity)
  simp only [← add_assoc] at this ⊢
  linarith
theorem clearBounds (a : UnforgeableAtRelease) (b : QuantumUnforgeableAtRelease) : ClearBounds := fun E F T N C ε M h1 h2 h3 h4 h5 =>
  ⟨fun A qH h6 => by
    have := bridge F T N C A ε (by omega) h4 h5
    have := a E F T N C ε A qH M h1 h2 h3 h4 h5 h6
    unfold bound at *
    linarith, fun B q d h h6 h7 => (bridge F T N C _ ε (by omega) h4 h5).trans
      ((add_le_add (b E F T N C ε B q d h M h1 h2 h3 h4 h5 h6 h7) le_rfl).trans (quantum_step _ _ _ _ _ (by unfold calls; positivity) h4))⟩
theorem tied : Tied := fun E F keys => by
  refine ⟨fun p S rid view a k v' => ?_, fun s r t rid view live v' run alive ok => ?_, fun T N g i r t rid view live v' y notes => ?_,
    fun T N g x reply κ => ?_⟩
  rotate_left
  · unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]; rfl
  · intro s Noted h
    refine ⟨fun e => ?_, fun κ e => ?_⟩
    all_goals
      simp only [entries, clearEntries, show State.run (E := E) (g.state i) r = _ from h, List.mem_filterMap, List.mem_finRange, true_and,
        Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
      exact ⟨fun ⟨a, k, hk, l, hl, o, e⟩ => ⟨a, k, l, hk, hl, o, e.symm⟩, fun ⟨a, k, l, hk, hl, o, e⟩ => ⟨a, k, hk, l, hl, o, e.symm⟩⟩
  · unfold entries clearEntries
    rintro (h | h) <;> split at h <;> try exact absurd rfl h
    all_goals
      dsimp only at h
      split at h
      · next told => exact ⟨_, _, _, _, _, _, _, _, _, told, rfl⟩
      · exact absurd rfl h
  obtain ⟨kept, ct, c⟩ := k
  have h (x : HashInput E) : (Graupel.hash x).via (primitives F keys) = pure (F.hash x) := rfl
  unfold shareResponse written padInputs
  simp only [via_bind, via_each, h, each_pure, pure_bind]
end Graupel.Release
