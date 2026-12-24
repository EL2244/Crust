import Gyre.Records.Proof.Mimic
import Gyre.Engine.Proof.Served
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # The simulator inside the ideal game, as one program on all tables -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped BigOperators ENNReal

section General
variable {Z Z₁ Z₂ Q α β σ τ : Type} {V : Z → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {R : Q → Type}
/-- A bound for each whole table gives a bound for tables drawn as they are read. -/
theorem lazy_le_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (c' : Prog Z V β)
    (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞) (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F') :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  exact MeasureTheory.lintegral_mono h
/-- Two layers of private oracles as one. -/
def joint : (x : (Empty ⊕ Z₁) ⊕ Z₂) → Prog (Z₂ ⊕ Z₁) (Two V₂ V₁) (Two (Two Nil V₁) V₂ x)
  | .inl (.inl e) => e.elim
  | .inl (.inr a) => call (R := Two V₂ V₁) (.inr a)
  | .inr a => call (R := Two V₂ V₁) (.inl a)
theorem flat (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) (ν : (z : Z₂ ⊕ Z₁) → PMF (Two V₂ V₁ z))
    (h₁ : ∀ a, ν (.inr a) = ν₁ a) (h₂ : ∀ a, ν (.inl a) = ν₂ a) (c : Prog ((Empty ⊕ Z₁) ⊕ Z₂) (Two (Two Nil V₁) V₂) α)
    (T : Tab (Two V₂ V₁)) :
    fixed (fun _ => ()) ((fun y => y.1.1) <$> (c.serve (keeps ν₂) fun a => T (.inl a)).serve (keeps ν₁) fun a => T (.inr a)) =
      lazy ν (c.via joint) T := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    have up1 (a : Z₁) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inr a) (some v) (.inr b)) = update (fun b => T (.inr b)) a (some v) := by
      funext b; by_cases e : b = a
      · subst e; simp
      · rw [update_of_ne e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa)]
    have up1' (a : Z₁) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inr a) (some v) (.inl b)) = fun b => T (.inl b) := by
      funext b; rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp)]
    have up2 (a : Z₂) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inl a) (some v) (.inl b)) = update (fun b => T (.inl b)) a (some v) := by
      funext b; by_cases e : b = a
      · subst e; simp
      · rw [update_of_ne e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa)]
    have up2' (a : Z₂) (v) : (fun b => @update _ _ (fun _ _ => propDecidable _) T (.inl a) (some v) (.inr b)) = fun b => T (.inr b) := by
      funext b; rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp)]
    rcases x with (e | a) | a
    · exact e.elim
    · show _ = lazy ν (.ask (.inr a) fun r => (k r).via joint) T
      rw [lazy]
      cases h : T (.inr a) with
      | some v =>
        refine Eq.trans ?_ (ih v T)
        show fixed _ (_ <$> (keeps ν₁ (.inr a) fun a => T (.inr a)).bind _) = _
        simp only [keeps, h]; rfl
      | none =>
        show fixed _ (_ <$> (keeps ν₁ (.inr a) fun a => T (.inr a)).bind _) = _
        simp only [keeps, h, h₁]
        refine congrArg (ν₁ a).bind (funext fun v => ?_)
        refine Eq.trans ?_ (ih v _)
        exact (congrArg₂ (fun A B => fixed (fun _ => ()) ((fun y => y.1.1) <$> ((k v).serve (keeps ν₂) A).serve (keeps ν₁) B))
          (up1' a v) (up1 a v)).symm
    · show _ = lazy ν (.ask (.inl a) fun r => (k r).via joint) T
      rw [lazy]
      cases h : T (.inl a) with
      | some v =>
        refine Eq.trans ?_ (ih v T)
        show fixed _ (_ <$> Prog.serve _ ((keeps ν₂ (.inr a) fun a => T (.inl a)).bind _) _) = _
        simp only [keeps, h]; rfl
      | none =>
        show fixed _ (_ <$> Prog.serve _ ((keeps ν₂ (.inr a) fun a => T (.inl a)).bind _) _) = _
        simp only [keeps, h, h₂]
        refine congrArg (ν₂ a).bind (funext fun v => ?_)
        refine Eq.trans ?_ (ih v _)
        exact (congrArg₂ (fun A B => fixed (fun _ => ()) ((fun y => y.1.1) <$> ((k v).serve (keeps ν₂) A).serve (keeps ν₁) B))
          (up2 a v) (up2' a v)).symm
/-- Two hosts that agree until the first is bad. -/
theorem until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → ¬ Bad s → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Bad s ∨ Inv s t) :
    Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  have bad (c : Prog Q R α) {β : Type} (l : PMF β) (Rel : α × σ → β → Prop) (s) (hb : Bad s) :
      Coupled (fun r r' => Bad r.2 ∨ Rel r r') 1 0 (lawWith h c s) l := fun F F' _ hF => by
    rw [one_mul, add_zero]
    refine mean_le _ fun a ha => le_mean _ fun b _ => hF a b (.inl (lawWith_inv (Inv := Bad) stays c hb a ha))
  induction c generalizing s t with
  | ret a => exact Coupled.pure (hs.imp id fun i => ⟨rfl, i⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    by_cases hb : Bad s
    · exact bad _ _ _ s hb
    simpa [lawWith] using (hh x s t (hs.resolve_left hb) hb).bind (f := fun r => lawWith h (k r.1) r.2)
      (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact bad _ _ _ _ e
        · have := ih r.1 (.inr e2); rwa [e1] at this ⊢
end General

variable {p : Setup} {π : Primitives} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
/-- The ideal game's answer to a move. -/
def moveOn (mv : Reshare.Move p) (t : Reshare.State p) : Act p Empty Nil (List Fq × Reshare.State p × Unit) :=
  Reshare.answer Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω mv (t, ())
def low : (x : Reshare.Move p ⊕ In p π ⊕ In p π) → Reshare.State p →
    Deep p π (Two (fun _ => List Fq) (Two In.Out In.Out) x × Reshare.State p)
  | .inl mv, t => (fun y => (y.1, y.2.1)) <$> (moveOn Γ H E ω mv t).via fun a => joint (.inl a)
  | .inr x, t => (·, t) <$> call (R := Index.Out) (.inl x)
/-- Code of the simulator, run against the ideal game. -/
def right {α : Type} (c : Sim p π α) (u : Shadow p π × Reshare.State p) : Deep p π (α × Shadow p π × Reshare.State p) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (c u.1).serve (low Γ H E ω) u.2
def IdealWins (NG N : ℕ) (y : Name p × Bytes × Sig) (s : Reshare.State p) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (y.1.key.1, E y.1.key.1) y.1.key.2) y.2.1 y.2.2) = 1 ∧
    (∃ i, (s.stored i y.1).isSome) ∧ y.1.Fit ∧ s.Protects y.1.root ∧ ¬ s.Excused y.1.root y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N
variable (z : Seeds p.N π) (keys : ℕ → Party p → Key) (enc : Text p π → Bytes)
def rightRun (𝒜 : Adversary p π) : Deep p π ((Name p × Bytes × Sig) × Reshare.State p) := do
  let r ← (𝒜 z.public).serve (fun x => right Γ H E ω (respond z enc Γ H E keys x)) (Full.start.shadow, ⟨[], [], [], [], []⟩)
  let b ← right Γ H E ω (name r.1.1).run r.2
  pure ((b.1.getD r.1.1.bare, r.1.2), b.2.2)
/-- The ideal game with the simulator is one run on all tables. -/
def Flattens (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E (𝒜 : Adversary p π) NG N,
  (Env.closed.Pr do
    let z ← seeds π
    let keys ← sample (unif (Fin p.procs → Party p → Key)); let ω ← sample (unif (Coins p))
    let y ← sample ((Env.random Index.law).law (rightRun Γ H E ω z (nth keys) enc 𝒜))
    pure (IdealWins H E NG N y.1 y.2)) ≤ (World.plain H E).Pr (Reshare.game Γ H E NG N (simulator enc Γ H E 𝒜))
/-- On whole tables, a win of game 4 that is not bad is a win in the ideal game. -/
def Tracks (Γ : Suite) : Prop := Each fun p π enc H E 𝒜 NG N _ _ => ∀ (z : Seeds p.N π) keys ω (g : (x : Index p π) → x.Out), z.Apart →
  mean (fixed g ((𝒜 z.public).serve (hostDeep z keys ω enc Γ H E) .start))
      (fun y => ind (Wins H E NG N y.1 y.2.shadow.state ∧ ¬ y.2.Bad)) ≤
    mean (fixed g (rightRun Γ H E ω z keys enc 𝒜)) fun y => ind (IdealWins H E NG N y.1 y.2)
end Gyre.Records
