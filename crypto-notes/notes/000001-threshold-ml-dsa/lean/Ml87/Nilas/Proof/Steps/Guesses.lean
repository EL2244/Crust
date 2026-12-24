import Ml87.Nilas.Proof.Steps.Plan
import Ml87.Common.Tools.Law
import Ml87.Common.Tools.Mean
import Ml87.Common.Tools.Prog
-- A copy of `Nilas.Proof.Steps.Guesses` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The guess of the run, in the late world

The layer's runs for two sets of runs differ in the verdict alone, so a union bound gives the step. -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan
open scoped ENNReal

section General
variable {Q Z σ β γ : Type} {R : Q → Type} {V : Z → Type}
theorem aside_map (ν : (z : Z) → PMF (V z)) (f : β → γ) (p : Prog (Q ⊕ Z) (Two R V) β) :
    aside ν (f <$> p) = f <$> aside ν p := by
  simp only [aside, Common.serve_map, Functor.map_map]
/-- The chance of a caller whose verdict is a test of one program's result. -/
theorem box_map (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p : Prog Q R β)
    (F : β → Prop) : (Hop.box ν s h ok).chance (fun _ => (fun b => decide (F b)) <$> p) =
      (mean ((Env.random ν).law (p.serve h s)) fun r => ind (F r.1 ∧ ok r.2)).toReal := by
  have e : play (pure ((), s)) h (fun b s => pure (b && decide (ok s))) (fun _ => (fun b => decide (F b)) <$> p) =
      (fun r => decide (F r.1 ∧ ok r.2)) <$> p.serve h s := by
    simp only [play, LawfulMonad.pure_bind, Common.serve_map, bind_pure_comp, Functor.map_map, Bool.decide_and]
  rw [Hop.box, chance_on, e, ← Env.law_random, Env.law_map, ← mean_ind_eq, mean_map]
  simp
theorem box_union (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p : Prog Q R β)
    (t : Finset ℕ) (F : β → Prop) (G : ℕ → β → Prop) (cover : ∀ b, F b → ∃ u ∈ t, G u b) :
    (Hop.box ν s h ok).chance (fun _ => (fun b => decide (F b)) <$> p) ≤
      ∑ u ∈ t, (Hop.box ν s h ok).chance (fun _ => (fun b => decide (G u b)) <$> p) := by
  simp only [box_map]
  rw [← ENNReal.toReal_sum fun u _ => mean_ind_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun u _ => mean_ind_ne_top _ _)
    ((mean_ind_mono _ fun r _ e => ?_).trans (mean_ind_exists_le t _ fun u (r : β × σ) => G u r.1 ∧ ok r.2))
  obtain ⟨u, hu, g⟩ := cover _ e.1
  exact ⟨u, hu, g, e.2⟩
end General

variable {P : Params} {I : SigScheme Bytes fun _ => Out}
/-- What the verdict computes before it reads the set of runs. -/
def before (out : Output I) (s : Held P I) :
    Code I.PK P.b ((Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Prop) := do
  let ok ← tests P I s.1.1 out
  let v ← certVouch P I s.1.1 out
  let pts ← out.sigs.mapM fun x => (·.2.1) <$> recompute hashH (out.c.pk s.1.1) (formatted out.ctx out.M) x
  let d ← apart P I s.1.1 out s.2 v
  pure ((out, s), ok, v, pts, d)
/-- The verdict as a test of that. -/
def after (U : ℕ) (runs : Finset ℕ) (y : (Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Prop) : Prop :=
  y.2.1 ∧ y.1.1.sigs.Nodup ∧ y.2.2.2.2 ∧ y.2.2.2.1.Nodup ∧ y.1.2.2.next ≤ U ∧
    ∃ ℓ ∈ runs, WinningRun y.1.2.1.1 y.1.1 y.1.2.2 y.2.2.1 ℓ
theorem verdict_eq (U : ℕ) (runs : Finset ℕ) (out : Output I) (s : Held P I) :
    verdict P I U runs out s = (fun y => decide (after U runs y)) <$> before out s := by
  simp only [verdict, passesIf, among, before, after, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl
theorem toBox_eq (U n : ℕ) (runs : Finset ℕ) (𝒜 : Adversary P I) : (toBox P I U n runs).run 𝒜 = fun _ =>
    (fun y => decide (after U runs y)) <$> aside Point.law ((first P I n).via (routeOwn P I U) >>= fun y =>
      (𝒜 y.1).serve (boxHost P I U) y.2 >>= fun r => (before r.1 r.2).via (routeOwn P I U)) := by
  funext i
  rw [← aside_map]
  simp only [Layer.run, toBox, verdict_eq, Hop.via_map, _root_.map_bind]
  rfl

theorem guesses : Guesses := by
  intro P I n U 𝒜
  simp only [toBox_eq]
  refine box_union _ _ _ _ _ _ _ (fun u => after U {u}) fun y e => ?_
  obtain ⟨a, b, c, d, e, ℓ, hℓ, w⟩ := e
  exact ⟨ℓ, hℓ, a, b, c, d, e, ℓ, Finset.mem_singleton_self ℓ, w⟩
end Nilas.Steps
