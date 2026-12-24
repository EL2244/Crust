import Gyre.Engine.Proof.Steps
import Common.Tools.Law
/-! # Private random oracles: a bijection of answers, and one-sided simulation -/
noncomputable section
namespace Gyre.Engine
open Common Classical Function
open scoped ENNReal
variable {Z' β γ : Type} {V' : Z' → Type}

/-- The random oracles of `aside`, as a host with a table. -/
def tableHost (ν : (z : Z') → PMF (V' z)) : (x : Empty ⊕ Z') → ((z : Z') → Option (V' z)) →
    PMF (Two (fun _ : Empty => Unit) V' x × ((z : Z') → Option (V' z)))
  | .inl e, _ => e.elim
  | .inr z, T => match T z with
    | some v => .pure (v, T)
    | none => (ν z).map fun v => (v, update T z (some v))
theorem under_keeps {τ : Type} (g : Empty → τ → PMF (Unit × τ)) (t : τ) (ν : (z : Z') → PMF (V' z)) (x : Empty ⊕ Z') (T) :
    (lawWith g (keeps (V := fun _ : Empty => Unit) ν x T) t).bind (fun r => .pure r) = (tableHost ν x T).map (·, t) := by
  rcases x with e | z
  · exact e.elim
  · simp only [keeps, tableHost]
    cases T z with
    | some v => simp [PMF.pure_map]
    | none =>
      show PMF.bind (PMF.bind (ν z) fun v => PMF.pure ((v, update T z (some v)), t)) _ = _
      simp only [PMF.map_comp, PMF.bind_pure]; rfl
theorem law_keeps {τ : Type} (g : Empty → τ → PMF (Unit × τ)) (t : τ) (ν : (z : Z') → PMF (V' z))
    (c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') β) (T) :
    (lawWith g (c.serve (keeps ν) T) t).map Prod.fst = lawWith (tableHost ν) c T := by
  induction c generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    show (lawWith _ (keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2) t).map _ = (tableHost ν x T).bind _
    have e := under_keeps g t ν x T
    rw [PMF.bind_pure] at e
    rw [lawWith_seq, PMF.map_bind, e, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The law of a program beside private oracles is its law under the host with an empty table. -/
theorem law_aside (ν : (z : Z') → PMF (V' z)) (c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') β) :
    Env.closed.law (aside ν c) = (lawWith (tableHost ν) c fun _ => none).map Prod.fst := by
  rw [aside, Env.law_map, ← law_keeps Env.closed.answer ()]
  congr 1
  exact PMF.pure_bind _ _
theorem pr_aside (ν : (z : Z') → PMF (V' z)) (c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') β) (φ : β → Prop) :
    Env.closed.Pr (φ <$> aside ν c) = (mean (lawWith (tableHost ν) c fun _ => none) fun r => ind (φ r.1)).toReal := by
  rw [Env.Pr, Env.law_map, law_aside, ← mean_ind_true, mean_map, mean_map]

theorem shift_table (ν : (z : Z') → PMF (V' z)) (θ : (z : Z') → V' z ≃ V' z) (hν : ∀ z, (ν z).map (θ z) = ν z)
    (f : (x : Empty ⊕ Z') → Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') (Two (fun _ : Empty => Unit) V' x))
    (hf : ∀ z, f (.inr z) = θ z <$> call (R := Two (fun _ : Empty => Unit) V') (.inr z))
    (c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') β) (T : (z : Z') → Option (V' z)) :
    (lawWith (tableHost ν) (c.via f) T).map Prod.fst =
    (lawWith (tableHost ν) c fun z => (T z).map (θ z)).map Prod.fst := by
  induction c generalizing T with
  | ret a => simp only [Prog.via, lawWith, PMF.pure_map]
  | draw l k ih => simp only [Prog.via, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    rcases x with e | z
    · exact e.elim
    · rw [Prog.via, hf]
      show ((tableHost _ (.inr z) T).bind fun r => lawWith _ ((k (θ z r.1)).via _) r.2).map _ =
        ((tableHost _ (.inr z) _).bind _).map _
      simp only [PMF.map_bind, ih, tableHost]
      cases T z with
      | some v => simp
      | none =>
        simp only [Option.map_none, PMF.bind_map]
        conv_rhs => rw [← hν z, PMF.bind_map]
        refine congrArg _ (funext fun v => ?_)
        simp only [comp]
        congr 2
        funext y
        by_cases hy : y = z
        · subst hy; simp
        · simp [update_of_ne hy]
theorem law_aside_via (ν : (z : Z') → PMF (V' z)) (θ : (z : Z') → V' z ≃ V' z) (hν : ∀ z, (ν z).map (θ z) = ν z)
    (f : (x : Empty ⊕ Z') → Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') (Two (fun _ : Empty => Unit) V' x))
    (hf : ∀ z, f (.inr z) = θ z <$> call (R := Two (fun _ : Empty => Unit) V') (.inr z))
    (c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') β) :
    Env.closed.law (aside ν c) = Env.closed.law (aside ν (c.via f)) := by
  rw [law_aside, law_aside, shift_table ν θ hν f hf]; rfl
theorem shift_holds : Shift := fun _ _ _ _ _ θ c => law_aside_via _ θ (fun z => unif_map_equiv (θ z)) _ (fun _ => rfl) c

theorem Twin.mean_le {σ : Type} {Z : Type} {V : Z → Type} (g : (x : Z) → σ → PMF (V x × σ)) {P : β → γ → Prop}
    {t : Prog Z V β} {t' : Prog Z V γ} (h : Twin P t t') {F : β × σ → ℝ≥0∞} {F' : γ × σ → ℝ≥0∞}
    (hF : ∀ a b T, P a b → F (a, T) ≤ F' (b, T)) (T : σ) : mean (lawWith g t T) F ≤ mean (lawWith g t' T) F' := by
  induction h generalizing T with
  | ret h => exact (mean_pure _ _).le.trans ((hF _ _ T h).trans (Eq.ge (mean_pure _ _)))
  | ask _ ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r _ => ih r.1 r.2).trans (mean_bind _ _ _).ge)
theorem oneSided : OneSided := by
  intro X Y Z' β σ σ' V' ν h h' Rel Good φ φ' hbad hstep hend 𝒜 s s' hs
  rw [pr_aside, pr_aside]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun r _ => ind_le_one _)) ?_
  have zero : ∀ (𝒜 : Prog X (fun _ => Y) β) s T, ¬ Good s →
      mean (lawWith (tableHost ν) (𝒜.serve h s) T) (fun r => ind (φ r.1)) ≤ 0 := by
    intro 𝒜
    induction 𝒜 with
    | ret a => intro s T hg; exact (mean_pure _ _).le.trans (by simp [ind, show ¬ φ (a, s) from fun x => hg (hend _ _ x).1])
    | draw l k ih => intro s T hg; exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b s T hg)
    | ask x k ih =>
      intro s T hg
      exact (mean_lawWith_seq _ _ (h x s) (fun r => (k r.1).serve h r.2) T).le.trans
        (mean_le _ fun r hr => ih r.1.1 r.1.2 r.2 (lawWith_leaves (hbad x s hg) T r hr))
  generalize (fun _ => none : (z : Z') → Option (V' z)) = T
  induction 𝒜 generalizing s s' T with
  | ret a =>
    refine (mean_pure _ _).le.trans (le_trans ?_ (Eq.ge (mean_pure _ _)))
    exact ind_mono fun x => (hend _ _ x).2 s' hs
  | draw l k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b s s' hs T).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    by_cases hg : Good s
    · refine (mean_lawWith_seq _ _ (h x s) (fun r => (k r.1).serve h r.2) T).le.trans
        (le_trans ?_ (mean_lawWith_seq _ _ (h' x s') (fun r => (k r.1).serve h' r.2) T).ge)
      refine (hstep x s s' hg hs).mean_le _ (fun a b T hab => ?_) T
      by_cases ha : Good a.2
      · obtain ⟨e, hr⟩ := hab ha
        simpa only [e] using ih a.1 a.2 b.2 hr T
      · exact (zero _ _ _ ha).trans zero_le
    · exact (zero _ _ _ hg).trans zero_le
end Gyre.Engine
