import Gyre.Late.Proof.ChainLaw
import Gyre.Late.Proof.Tables
/-! # A host on random oracles as a player of the game HashChain, for each fixed table of its other oracles

The oracles that the game does not serve may have infinitely many points. So their table is not drawn inside the game. The bound holds
for each fixed table, and so for the mean. -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Classical Function
open Gyre.Late (drawing fixedly fixed_drawing aside_lazy averaged')
open Gyre.Late.Chain
open scoped ENNReal
variable {I W X Y Z Q α σ : Type} {O : I → Type} {V : Z → Type} {R : Q → Type}
variable (e : I → X ⊕ Z) (m : (y : I) → Two (fun _ => Y) V (e y) → O y) [Fintype Y] [Nonempty Y] (o : Q → Bool)

theorem lazy_mean_map {β : Type} (ν : (z : Z) → PMF (V z)) (f : α → β) (c : Prog Z V α) (T) (φ : β → ℝ≥0∞) :
    mean (lazy ν (f <$> c) T) φ = mean (lazy ν c T) fun a => φ (f a) := by
  rw [lazy_ro, lazy_ro, mean_map, mean_map, mean_lawWith_map]
/-- A bad last state, which the record of the host's own calls shows, is at most as likely as a win on that record at the best table. -/
theorem bad_fixed [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (ν : (y : I) → PMF (O y)) (he : Injective e)
    (hm : ∀ y, (Late.Chain.laws (e y)).map (m y) = ν y) (μ : PMF W) (h : W → (x : Q) → σ → Code O (R x × σ)) (s₀ : σ) {bad : W → σ → Prop}
    {win : ((z : Z) → V z) → W → Finset (X × Y) → Prop} (J : W → (X → Y) → ((z : Z) → V z) → σ → Finset (X × Y) → Prop)
    (keep : ∀ w γ g x s D, J w γ g s D → ∀ r ∈ (lawWith (walk e m γ g (o x)) (h w x s) D).support, J w γ g r.1.2 r.2)
    (i : ∀ w γ g s D, J w γ g s D → bad w s → win g w D) (hs : ∀ w γ g, J w γ g s₀ ∅) (p : Prog Q R α) {c : ℝ≥0∞}
    (hc : ∀ g, (mean μ fun w => mean (lazy (fun _ => unif Y) (((fun _ => ()) <$> (relay e m o (h w) s₀ g).run p).serve HashChain.answer ∅)
      fun _ => none) fun r => ind (win g w r.2)) ≤ c) :
    (mean μ fun w => mean (Env.closed.law (aside ν (p.serve (h w) s₀))) fun y => ind (bad w y.2)) ≤ c := by
  let P (w : W) : Prog I O (α × σ) := (p.serve (h w) s₀).via fun | .inl a => a.elim | .inr y => call y
  have e₁ (w) : Env.closed.law (aside ν (p.serve (h w) s₀)) = lazy ν (P w) fun _ => none := by
    rw [Engine.law_aside, lazy_ro, lawWith_via]
    congr 2; funext y T
    rcases y with a | y
    exacts [a.elim, (lawWith_call (h := ro ν) y T).symm]
  let P' (w : W) : Prog (X ⊕ Z) (Two (fun _ => Y) V) (α × σ) := (P w).via fun y => m y <$> call (e y)
  have e₂ (w) : lazy ν (P w) (fun _ => none) = lazy (fun _ => unif Y) (aside (fun z => unif (V z)) (P' w)) fun _ => none := by
    rw [aside, moved, ← relabelled _ _ _ _ _ ν Late.Chain.laws e m (P w) he hm]
    congr 1
    · have := serve_still (fun y => m y <$> call (R := Two (fun _ => Y) V) (e y)) (P w) ()
      simp only [Functor.map_map] at this
      exact (congrArg (Prod.fst <$> ·) this).trans (by rw [Functor.map_map]; exact id_map _)
    · funext x; rcases x with _ | _ <;> rfl
  let A : Prog Z V (W × (α × σ) × Tab fun _ : X => Y) :=
    .draw μ fun w => (w, ·) <$> (P' w).serve (drawing (ro fun _ => unif Y)) fun _ => none
  refine le_trans (le_of_eq ?_) ((averaged' (fun z => unif (V z)) A (pure ()) (fun y => ind (bad y.1 y.2.1.2)) (fun _ => c) fun g => ?_).trans_eq
    (mean_pure () fun _ => c))
  · refine Eq.trans (congrArg _ (funext fun w => ?_)) (mean_bind _ _ _).symm
    rw [e₁, e₂, lazy_ro, mean_map, aside_lazy, lazy_mean_map]
  refine le_trans ?_ ((hc g).trans_eq (mean_pure () fun _ => c).symm)
  refine (mean_bind _ _ _).trans_le (mean_mono _ fun w _ => ?_)
  have e₃ : lawWith (fixedly g (ro fun _ => unif Y)) (P' w) (fun _ => none) =
      lawWith (ro fun _ => unif Y) ((p.serve (h w) s₀).via (plain e m g)) fun _ => none := by
    have : (P' w).via (fix g) = (p.serve (h w) s₀).via (plain e m g) := by
      simp only [P', P, via_via]
      congr 1; funext y
      rcases y with a | y
      · exact a.elim
      · simp only [via_call, via_map]; rfl
    rw [← this]
    refine Eq.trans ?_ (lawWith_via ..).symm
    refine congrArg (fun k => lawWith k (P' w) (fun _ => none : Tab fun _ : X => Y)) (funext₂ fun y T => ?_)
    rcases y with x | z
    exacts [(lawWith_call (h := ro fun _ => unif Y) x T).symm, rfl]
  rw [fixed_map, mean_map, fixed_drawing, e₃, ← mean_map (f := Prod.fst) (g := fun r : α × σ => ind (bad w r.2)), ← lazy_ro]
  refine averaged _ _ _ _ _ _ _ _ _ fun γ => ?_
  have := outer e m o (h w) γ g s₀ (keep w γ g) (i w γ g) p s₀ ∅ (fun _ => none) (hs w γ g)
  rw [Relay.run_eq, serve_map]
  refine this.trans_eq ?_
  show _ = mean _ _
  rw [fixed_map, mean_map]; rfl
end Gyre.Records.Late.Chain
