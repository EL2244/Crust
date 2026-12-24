import Gyre.Engine.Proof.Oracle
import Common.Tools.Law
/-! # Tools for carrying a win from the game to the bare layer

Three general tools, on programs and bijections alone.

* **A bijection lifts along an action.** Let `val` read a value `t` from a larger value `ω`, and let the values `e` act on `ω`
  so that `val` moves by `e`. Then any bijection on `t` and a side value lifts to one on `ω` and the side value, which moves `ω`
  by the action of the change of `t` (`exists_lift_action`). A shift that sets a part of `ω` to `F (after) - F (before)` is such an
  action.
* **Twins with draws.** Two programs that make the same calls and the same draws, in the same order, with related results
  (`TwinD`), have related means (`TwinD.mean_le`).
* **One-sided simulation** (`oneSidedD`): while the first host stays in a set of states that it never regains, the two hosts
  are twins with equal answers; then an event of the first run that implies good states is no likelier than its image
  under the second. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Function
open scoped ENNReal

/-! ## Lifting a bijection along a cocycle -/

/-- A bijection on values lifts along an action that moves them. -/
theorem exists_lift_action {Ω T Δ : Type} [AddCommGroup T] (val : Ω → T) (act : T → Ω → Ω)
    (hv : ∀ ω e, val (act e ω) = val ω + e) (hc : ∀ ω e e', act e' (act e ω) = act (e + e') ω)
    (h0 : ∀ ω, act 0 ω = ω) (Θ : T × Δ ≃ T × Δ) :
    ∃ Λ : Ω × Δ ≃ Ω × Δ, ∀ ω δ, (val (Λ (ω, δ)).1, (Λ (ω, δ)).2) = Θ (val ω, δ) ∧
      (Λ (ω, δ)).1 = act ((Θ (val ω, δ)).1 - val ω) ω := by
  let f (Θ : T × Δ ≃ T × Δ) (x : Ω × Δ) : Ω × Δ := (act ((Θ (val x.1, x.2)).1 - val x.1) x.1, (Θ (val x.1, x.2)).2)
  have hf (Θ : T × Δ ≃ T × Δ) (x : Ω × Δ) : (val (f Θ x).1, (f Θ x).2) = Θ (val x.1, x.2) := by
    simp only [f, hv, add_sub_cancel]
  have hinv (Θ : T × Δ ≃ T × Δ) (x : Ω × Δ) : f Θ.symm (f Θ x) = x := by
    have h1 := hf Θ x
    have h2 : val (f Θ x).1 = (Θ (val x.1, x.2)).1 := congrArg Prod.fst h1
    show (act ((Θ.symm (val (f Θ x).1, (f Θ x).2)).1 - val (f Θ x).1) (f Θ x).1,
      (Θ.symm (val (f Θ x).1, (f Θ x).2)).2) = x
    rw [h1, Θ.symm_apply_apply, h2]
    ext1
    · simp only [f]
      rw [hc, sub_add_sub_cancel, sub_self, h0]
    · rfl
  exact ⟨⟨f Θ, f Θ.symm, hinv Θ, fun x => by simpa using hinv Θ.symm x⟩, fun ω δ => ⟨hf Θ (ω, δ), rfl⟩⟩


/-- A bijection on values lifts along a family of equivalences that move them. -/
theorem exists_lift_family {Ω T Δ : Type} [AddCommGroup T] (val : Ω → T) (Ψ : T → Ω ≃ Ω)
    (hv : ∀ e ω, val (Ψ e ω) = val ω + e) (Θ : T × Δ ≃ T × Δ) :
    ∃ Λ : Ω × Δ ≃ Ω × Δ, ∀ ω δ, (val (Λ (ω, δ)).1, (Λ (ω, δ)).2) = Θ (val ω, δ) ∧
      (Λ (ω, δ)).1 = Ψ ((Θ (val ω, δ)).1 - val ω) ω := by
  have hv' : ∀ e ω, val ((Ψ e).symm ω) = val ω - e := fun e ω => by
    have := hv e ((Ψ e).symm ω); rw [Equiv.apply_symm_apply] at this; rw [this]; abel
  let f (x : Ω × Δ) : Ω × Δ := (Ψ ((Θ (val x.1, x.2)).1 - val x.1) x.1, (Θ (val x.1, x.2)).2)
  let g (y : Ω × Δ) : Ω × Δ := ((Ψ (val y.1 - (Θ.symm (val y.1, y.2)).1)).symm y.1, (Θ.symm (val y.1, y.2)).2)
  have hf (x : Ω × Δ) : (val (f x).1, (f x).2) = Θ (val x.1, x.2) := by simp only [f, hv, add_sub_cancel]
  refine ⟨⟨f, g, fun x => ?_, fun y => ?_⟩, fun ω δ => ⟨hf (ω, δ), rfl⟩⟩
  · have h1 := hf x
    have h2 : Θ.symm (val (f x).1, (f x).2) = (val x.1, x.2) := by rw [h1, Θ.symm_apply_apply]
    simp only [g, h2]
    show ((Ψ (val (f x).1 - val x.1)).symm (f x).1, x.2) = x
    have h3 : val (f x).1 = (Θ (val x.1, x.2)).1 := congrArg Prod.fst h1
    rw [h3]
    simp only [f, Equiv.symm_apply_apply]
  · have e1 : val (g y).1 = (Θ.symm (val y.1, y.2)).1 := by simp only [g, hv', sub_sub_cancel]
    have e2 : Θ (val (g y).1, (g y).2) = (val y.1, y.2) := by rw [e1]; exact Θ.apply_symm_apply _
    simp only [f, e2]
    show (Ψ (val y.1 - val (g y).1) (g y).1, y.2) = y
    rw [e1]
    simp only [g, Equiv.apply_symm_apply]

/-- An equivalence of values that a map reads lifts to the larger values along an additive section: each value moves by the
section of the change that the equivalence makes of what it reads. -/
def liftEquiv {Ω S D : Type} [AddCommGroup Ω] [AddCommGroup S] [AddCommGroup D] (read : Ω → S) (δ : D →+ Ω)
    (toD : S → S → D) (hr : ∀ ω a b, read (ω + δ (toD a b)) = read ω + (b - a)) (hd : ∀ a b c, toD a b + toD b c = toD a c)
    (h0 : ∀ a, toD a a = 0) (Ψ : S ≃ S) : Ω ≃ Ω where
  toFun ω := ω + δ (toD (read ω) (Ψ (read ω)))
  invFun ω := ω + δ (toD (read ω) (Ψ.symm (read ω)))
  left_inv ω := by
    simp only [hr, add_sub_cancel, Equiv.symm_apply_apply, add_assoc, ← map_add, hd, h0, map_zero, add_zero]
  right_inv ω := by
    simp only [hr, add_sub_cancel, Equiv.apply_symm_apply, add_assoc, ← map_add, hd, h0, map_zero, add_zero]
theorem liftEquiv_read {Ω S D : Type} [AddCommGroup Ω] [AddCommGroup S] [AddCommGroup D] (read : Ω → S) (δ : D →+ Ω)
    (toD : S → S → D) (hr : ∀ ω a b, read (ω + δ (toD a b)) = read ω + (b - a)) (hd : ∀ a b c, toD a b + toD b c = toD a c)
    (h0 : ∀ a, toD a a = 0) (Ψ : S ≃ S) (ω : Ω) : read (liftEquiv read δ toD hr hd h0 Ψ ω) = Ψ (read ω) := by
  show read (ω + δ (toD (read ω) (Ψ (read ω)))) = _
  rw [hr, add_sub_cancel]

/-- Bijections that touch disjoint coordinates compose, and each keeps its fact (as in the proof of Gyre's engine). -/
theorem exists_compose {X I C : Type} {T : C → Type} (get : (c : C) → X → T c) (touch : I → C → Prop) (Fact : I → X → X → Prop)
    (Rel : X → X → Prop) (hrefl : ∀ x, Rel x x) (htrans : ∀ x y z, Rel x y → Rel y z → Rel x z) (Ls : List I) (hL : Ls.Nodup)
    (apart : ∀ i ∈ Ls, ∀ i' ∈ Ls, ∀ c, touch i c → touch i' c → i = i')
    (congr : ∀ i ∈ Ls, ∀ x x' y y', (∀ c, touch i c → get c x = get c y) → (∀ c, touch i c → get c x' = get c y') →
      Fact i x x' → Fact i y y')
    (one : ∀ i ∈ Ls, ∃ Λ : X ≃ X, ∀ x, (∀ c, ¬ touch i c → get c (Λ x) = get c x) ∧ Fact i x (Λ x) ∧ Rel x (Λ x)) :
    ∃ Θ : X ≃ X, ∀ x, (∀ c, (∀ i ∈ Ls, ¬ touch i c) → get c (Θ x) = get c x) ∧ (∀ i ∈ Ls, Fact i x (Θ x)) ∧ Rel x (Θ x) := by
  induction Ls with
  | nil => exact ⟨Equiv.refl X, fun x => ⟨fun _ _ => rfl, by simp, hrefl x⟩⟩
  | cons i Ls ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨Θ, hΘ⟩ := ih hL (fun j hj j' hj' => apart j (.tail _ hj) j' (.tail _ hj')) (fun j hj => congr j (.tail _ hj))
      fun j hj => one j (.tail _ hj)
    obtain ⟨Λ, hΛ⟩ := one i (.head _)
    refine ⟨Θ.trans Λ, fun x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΘ x
    obtain ⟨g1, g2, g3⟩ := hΛ (Θ x)
    have hd : ∀ j ∈ Ls, ∀ c, touch i c → ¬ touch j c := fun j hj c hc hc' => hi (apart i (.head _) j (.tail _ hj) c hc hc' ▸ hj)
    refine ⟨fun c hc => (g1 c (hc i (.head _))).trans (h1 c fun j hj => hc j (.tail _ hj)), fun j hj => ?_, htrans _ _ _ h3 g3⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact congr j (.head _) _ _ _ _ (fun c hc => h1 c fun j' hj' => hd j' hj' c hc) (fun _ _ => rfl) g2
    · exact congr j (.tail _ hj) _ _ _ _ (fun _ _ => rfl) (fun c hc => (g1 c fun hc' => hd j hj c hc' hc).symm) (h2 j hj)

/-! ## Twins with draws -/

/-- Two programs make the same calls and the same draws, in the same order, and their results on the same answers and draws are
related. -/
inductive TwinD {Z β β' : Type} {V : Z → Type} (P : β → β' → Prop) : Prog Z V β → Prog Z V β' → Prop
  | ret {a b} : P a b → TwinD P (.ret a) (.ret b)
  | draw {γ : Type} {l : PMF γ} {k : γ → Prog Z V β} {k' : γ → Prog Z V β'} :
      (∀ b, TwinD P (k b) (k' b)) → TwinD P (.draw l k) (.draw l k')
  | ask {x : Z} {k : V x → Prog Z V β} {k' : V x → Prog Z V β'} :
      (∀ r, TwinD P (k r) (k' r)) → TwinD P (.ask x k) (.ask x k')

section Twin
variable {Z β γ σ : Type} {V : Z → Type}
theorem TwinD.mono {P P' : β → γ → Prop} {t : Prog Z V β} {t' : Prog Z V γ} (h : TwinD P t t')
    (hP : ∀ a b, P a b → P' a b) : TwinD P' t t' := by
  induction h with
  | ret h => exact .ret (hP _ _ h)
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem TwinD.with_leaves {P P' : β → γ → Prop} {Q : β → Prop} {t : Prog Z V β} {t' : Prog Z V γ} (h : TwinD P t t')
    (hQ : Leaves Q t) (hP : ∀ a b, Q a → P a b → P' a b) : TwinD P' t t' := by
  induction h with
  | ret h => exact .ret (hP _ _ hQ h)
  | draw _ ih => exact .draw fun b => ih b (hQ b)
  | ask _ ih => exact .ask fun r => ih r (hQ r)
theorem TwinD.mean_le (g : (x : Z) → σ → PMF (V x × σ)) {P : β → γ → Prop}
    {t : Prog Z V β} {t' : Prog Z V γ} (h : TwinD P t t') {F : β × σ → ℝ≥0∞} {F' : γ × σ → ℝ≥0∞}
    (hF : ∀ a b T, P a b → F (a, T) ≤ F' (b, T)) (T : σ) : mean (lawWith g t T) F ≤ mean (lawWith g t' T) F' := by
  induction h generalizing T with
  | ret h => exact (mean_pure _ _).le.trans ((hF _ _ T h).trans (Eq.ge (mean_pure _ _)))
  | draw _ ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b T).trans (mean_bind _ _ _).ge)
  | ask _ ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r _ => ih r.1 r.2).trans (mean_bind _ _ _).ge)
end Twin

/-! ## One-sided simulation -/

/-- **One-sided simulation.** Two hosts of an adversary with private oracles: while the first stays in `Good`, which no state
outside it reaches again, both are twins with equal answers and related states. Then an event of the first run whose states are
good is at most as likely as its image under the second. -/
theorem oneSidedD {X Z' β σ σ' : Type} {Y : X → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z))
    (h : (x : X) → σ → Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') (Y x × σ))
    (h' : (x : X) → σ' → Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') (Y x × σ'))
    (Rel : σ → σ' → Prop) (Good : σ → Prop) (φ : β × σ → Prop) (φ' : β × σ' → Prop)
    (hbad : ∀ x s, ¬ Good s → Leaves (fun y => ¬ Good y.2) (h x s))
    (hstep : ∀ x s s', Good s → Rel s s' → TwinD (fun y y' => Good y.2 → y.1 = y'.1 ∧ Rel y.2 y'.2) (h x s) (h' x s'))
    (hend : ∀ b s, φ (b, s) → Good s ∧ ∀ s', Rel s s' → φ' (b, s'))
    (𝒜 : Prog X Y β) (s : σ) (s' : σ') (hs : Rel s s') :
    Env.closed.Pr (φ <$> aside ν (𝒜.serve h s)) ≤ Env.closed.Pr (φ' <$> aside ν (𝒜.serve h' s')) := by
  rw [Gyre.Engine.pr_aside, Gyre.Engine.pr_aside]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun r _ => ind_le_one _)) ?_
  have zero : ∀ (𝒜 : Prog X Y β) s T, ¬ Good s →
      mean (lawWith (Gyre.Engine.tableHost ν) (𝒜.serve h s) T) (fun r => ind (φ r.1)) ≤ 0 := by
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
end GyreHelped.Engine
