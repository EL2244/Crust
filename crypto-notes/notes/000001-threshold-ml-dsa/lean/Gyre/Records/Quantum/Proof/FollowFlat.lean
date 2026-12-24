import Gyre.Records.Quantum.Proof.FollowTop
import Gyre.Records.Proof.ServiceBase
import Gyre.Engine.Proof.Served
/-! # Step.Flattens: the late game under the simulator, as one run on both tables

The late game draws its own table and the simulator draws the private tables inside it. Read together, the two are one
table on both families of points, and the simulator with the late game below it is one host on that table. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid liftHost aside_serve aside_map)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

section General
variable {Z Z₁ Z₂ : Type} {V : Z → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}
/-- Two layers of private oracles as one, the outer family first. -/
def joint' : (x : (Empty ⊕ Z₁) ⊕ Z₂) → Prog (Z₁ ⊕ Z₂) (Two V₁ V₂) (Two (Two Nil V₁) V₂ x)
  | .inl (.inl e) => e.elim
  | .inl (.inr a) => call (R := Two V₁ V₂) (.inl a)
  | .inr a => call (R := Two V₁ V₂) (.inr a)
theorem flat' (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) (ν : (z : Z₁ ⊕ Z₂) → PMF (Two V₁ V₂ z))
    (h₁ : ∀ a, ν (.inl a) = ν₁ a) (h₂ : ∀ a, ν (.inr a) = ν₂ a) (c : Prog ((Empty ⊕ Z₁) ⊕ Z₂) (Two (Two Nil V₁) V₂) α)
    (T : Tab (Two V₁ V₂)) :
    fixed (fun _ => ()) ((fun y => y.1.1) <$> (c.serve (keeps ν₂) fun a => T (.inr a)).serve (keeps ν₁) fun a => T (.inl a)) =
      lazy ν (c.via joint') T := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    have up1 (a : Z₁) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inl a) (some v) (.inl b)) = update (fun b => T (.inl b)) a (some v) := by
      funext b; by_cases e : b = a
      · subst e; simp
      · rw [update_of_ne e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa)]
    have up1' (a : Z₁) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inl a) (some v) (.inr b)) = fun b => T (.inr b) := by
      funext b; rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp)]
    have up2 (a : Z₂) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inr a) (some v) (.inr b)) = update (fun b => T (.inr b)) a (some v) := by
      funext b; by_cases e : b = a
      · subst e; simp
      · rw [update_of_ne e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa)]
    have up2' (a : Z₂) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inr a) (some v) (.inl b)) = fun b => T (.inl b) := by
      funext b; rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp)]
    rcases x with (e | a) | a
    · exact e.elim
    · show _ = lazy ν (.ask (.inl a) fun r => (k r).via joint') T
      rw [lazy]
      cases h : T (.inl a) with
      | some v =>
        refine Eq.trans ?_ (ih v T)
        show fixed _ (_ <$> (keeps ν₁ (.inr a) fun a => T (.inl a)).bind _) = _
        simp only [keeps, h]; rfl
      | none =>
        show fixed _ (_ <$> (keeps ν₁ (.inr a) fun a => T (.inl a)).bind _) = _
        simp only [keeps, h, h₁]
        refine congrArg (ν₁ a).bind (funext fun v => ?_)
        refine Eq.trans ?_ (ih v _)
        exact (congrArg₂ (fun A B => fixed (fun _ => ()) ((fun y => y.1.1) <$> ((k v).serve (keeps ν₂) A).serve (keeps ν₁) B))
          (up1' a v) (up1 a v)).symm
    · show _ = lazy ν (.ask (.inr a) fun r => (k r).via joint') T
      rw [lazy]
      cases h : T (.inr a) with
      | some v =>
        refine Eq.trans ?_ (ih v T)
        show fixed _ (_ <$> Prog.serve _ ((keeps ν₂ (.inr a) fun a => T (.inr a)).bind _) _) = _
        simp only [keeps, h]; rfl
      | none =>
        show fixed _ (_ <$> Prog.serve _ ((keeps ν₂ (.inr a) fun a => T (.inr a)).bind _) _) = _
        simp only [keeps, h, h₂]
        refine congrArg (ν₂ a).bind (funext fun v => ?_)
        refine Eq.trans ?_ (ih v _)
        exact (congrArg₂ (fun A B => fixed (fun _ => ()) ((fun y => y.1.1) <$> ((k v).serve (keeps ν₂) A).serve (keeps ν₁) B))
          (up2 a v) (up2' a v)).symm
theorem lazy_map' (ν : (z : Z) → PMF (V z)) (f : α → β) (c : Prog Z V α) (T : Tab V) : lazy ν (f <$> c) T = (lazy ν c T).map f := by
  induction c generalizing T with
  | ret a => exact (PMF.pure_map f a).symm
  | draw l k ih => show l.bind (fun b => lazy ν (f <$> k b) T) = _; simp only [lazy, ih, PMF.map_bind]
  | ask x k ih =>
    show lazy ν (.ask x fun r => f <$> k r) T = _
    simp only [lazy]; cases T x <;> simp only [ih, PMF.map_bind]
theorem dist_aside_closed' (ν : (z : Z) → PMF (V z)) (c : Prog Empty Nil α) (f : α → Prog (Empty ⊕ Z) (Two Nil V) β) :
    dist (aside ν (closed c >>= f)) = (dist c).bind fun a => dist (aside ν (f a)) := by
  simp only [aside, serve_seq, closed_serve, bind_map_left, closed_self, dist_map, dist_bind, PMF.map_bind]
theorem sure' {c : Prog Empty Nil Prop} {P : Prop} : Common.ind (Env.closed.Pr c = 1 ∧ P) ≤ mean (dist c) fun b => Common.ind (b ∧ P) := by
  by_cases h : Env.closed.Pr c = 1 ∧ P
  · have := h.1
    rw [pr_closed, ENNReal.toReal_eq_one_iff] at this
    simp only [h.2, and_true]; exact (ind_le_one _).trans this.ge
  · rw [ind_neg h]; exact zero_le
theorem sure_or {c : Prog Empty Nil Prop} {I P D : Prop} :
    Common.ind (I ∧ (Env.closed.Pr c = 1 ∧ P ∨ D)) ≤ mean (dist c) fun b => Common.ind (I ∧ (b ∧ P ∨ D)) := by
  by_cases h : D
  · exact le_mean _ fun b _ => ind_mono fun q => ⟨q.1, .inr h⟩
  · exact ((ind_mono fun q => ⟨(q.2.resolve_right h).1, q.1, (q.2.resolve_right h).2⟩).trans (sure' (P := I ∧ P))).trans
      (mean_mono _ fun b _ => ind_mono fun q => ⟨q.2.1, .inl ⟨q.1, q.2.2⟩⟩)
end General

section
variable [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
  (z : Seeds p.N π) (ω : Late.Draws (kinds p π))
/-- The simulator over the late game is the flat run, up to the shape of its last state. -/
theorem flat_run (𝒜 : Adversary p π) :
    dist (aside Late.In.law ((aside Side.law (Prod.fst <$> (𝒜 z.public).serve (respond z enc mat Γ H E) .empty)).serve
      (Late.answer (format mat z.public) Γ H E (fun _ _ _ _ _ _ v u => pure (v, u)) ω) (lateStart, ()))) =
    (lazy law₂ ((𝒜 z.public).serve (simHost z ω enc mat Γ H E) (.empty, lateStart)) fun _ => none).map fun y => (y.1, y.2.2, ()) := by
  rw [aside_serve, ← lazy_map']
  unfold aside dist
  rw [serve_map, Functor.map_map]
  refine (flat' Late.In.law Side.law law₂ (fun _ => rfl) (fun _ => rfl) _ fun _ => none).trans (congrArg (lazy _ · _) ?_)
  have e₁ : ∀ (x : (Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) (t : Late.State (kinds p π) × Unit),
      (fun r => (r.1, r.2.1)) <$> (liftHost (Late.answer (format mat z.public) Γ H E (fun _ _ _ _ _ _ v u => pure (v, u)) ω) x t).via joint' =
        lateHost z ω mat Γ H E x t.1 := by
    rintro (x | x) ⟨t, ⟨⟩⟩
    · simp only [liftHost, via_via, via_call, lateHost]
      congr 2; funext a; rcases a with e | a
      · exact e.elim
      · rfl
    · simp only [liftHost, via_map, via_call, lateHost, joint', Functor.map_map]; rfl
  have e₂ : ∀ (x : In p π ⊕ Move p π) (u : Mem p π × Late.State (kinds p π) × Unit),
      (fun r => (r.1, (r.2.1, r.2.2.1))) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (respond z enc mat Γ H E x u.1).serve
        (fun x t => (liftHost (Late.answer (format mat z.public) Γ H E (fun _ _ _ _ _ _ v u => pure (v, u)) ω) x t).via joint') u.2) =
        simHost z ω enc mat Γ H E x (u.1, u.2.1) := by
    intro x u
    rw [Functor.map_map]
    unfold simHost
    rw [← serve_abs Prod.fst e₁, Functor.map_map]
  rw [via_serve, serve_map, serve_serve_pair, Functor.map_map,
    ← serve_abs (fun u : Mem p π × Late.State (kinds p π) × Unit => (u.1, u.2.1)) e₂ (𝒜 z.public) (Mem.empty, (lateStart, ())), Functor.map_map]

/-- The late game under the simulator runs flat. -/
theorem sim_dist (𝒜 : Adversary p π) : dist (aside Late.In.law ((simulator z enc mat Γ H E 𝒜).serve
      (Late.answer (format mat z.public) Γ H E (fun _ _ _ _ _ _ v u => pure (v, u)) ω) (⟨[], [], [], [], [], []⟩, ()))) =
    (lazy law₂ ((𝒜 z.public).serve (simHost z ω enc mat Γ H E) (.empty, lateStart)) fun _ => none).map fun y => (y.1, y.2.2, ()) := by
  unfold simulator
  rw [← aside_map]
  exact flat_run enc mat Γ H E z ω 𝒜
end

theorem step_flattens : Step.Flattens := fun p π _ enc mat Γ _ H E 𝒜 NG N => by
  rw [pr_closed]
  unfold simWins
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) ?_
  rw [show Env.closed.law (seeds (n := p.N) π) = dist (seeds π) from Env.law_fixed _ _]
  unfold Late.game Late.play
  simp only [dist_bind, dist_sample, dist_map, mean_bind, mean_map, sim_dist enc mat Γ H E]
  refine mean_mono _ fun z _ => mean_mono _ fun ω _ => ?_
  unfold simAt
  rw [← mean_mul]
  refine mean_mono _ fun y _ => ?_
  rcases y with ⟨⟨name, msg, σ⟩, mem, s⟩
  dsimp only
  have both : Common.ind (Injective ω.2) * Common.ind (LateWins H E NG N (name, msg, σ) s) ≤
      Common.ind (Injective ω.2 ∧ LateWins H E NG N (name, msg, σ) s) := by
    by_cases hI : Injective ω.2
    · rw [ind_pos hI, one_mul]; exact ind_mono fun q => ⟨hI, q⟩
    · rw [ind_neg hI, zero_mul]; exact zero_le
  refine both.trans ?_
  split
  · next k h =>
    simp only [dist_bind, dist_pure, mean_bind, mean_pure]
    refine le_trans (ind_mono fun q => ⟨q.1, q.2.imp_left ?_⟩) sure_or
    rintro ⟨k', hk, hv, hx⟩
    have e : k' = k := Option.some_inj.1 ((Option.mem_def.1 hk).symm.trans (by convert h))
    subst e
    exact ⟨hv, hx⟩
  · next h =>
    simp only [dist_pure, mean_pure]
    refine ind_mono fun q => ⟨q.1, q.2.resolve_left ?_⟩
    rintro ⟨k, hk, -⟩
    exact h k (by convert Option.mem_def.1 hk)
end Gyre.Records.Typed.Lifted
