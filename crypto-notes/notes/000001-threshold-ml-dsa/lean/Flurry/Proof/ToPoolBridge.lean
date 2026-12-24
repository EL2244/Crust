import Flurry.Proof.Base
import Common.Oracle
import Common.Basic
import Common.Prog
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
/-! # A reduction's player beside a game, read on the oracles of Plain -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ τ α β : Type} {R : Q → Type}

/-- The calls of a reduction's player: H, the game and the reduction's own oracles. -/
abbrev Three (G : Setting) (R : Q → Type) := Over G (Two (fun _ : Bytes => Out) R)
/-- The host that passes the calls of the hashes on and samples the calls of the game from h. -/
def passOwn (h : Kernel R τ) : (c : (Bytes ⊕ Q) ⊕ Own G) → τ → Prog (Bytes ⊕ Own G) (Plain G) (Three G R c × τ)
  | .inl (.inl y), t => (·, t) <$> call (Sum.inl y)
  | .inl (.inr x), t => sample (h x t)
  | .inr o, t => (·, t) <$> call (Sum.inr o)
theorem beside_aside' (h : Kernel R τ) (p : Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) α) (T) (t : τ) :
    (((p.serve (keeps Own.law) T).bind fun r => .ret r.1).serve (passing h) t).bind (fun r => .ret r.1) =
      (((p.serve (passOwn h) t).bind fun r => .ret r.1).serve (keeps Own.law) T).bind fun r => .ret r.1 := by
  induction p generalizing T t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T t)
  | ask c k ih =>
    rcases c with (y | x) | o
    · exact congrArg (Prog.ask y) (funext fun b => ih b T t)
    · exact congrArg (Prog.draw (h x t)) (funext fun b => ih b.1 T b.2)
    · cases e : T o with
      | some v =>
        have e1 : keeps (V := Two (fun _ : Bytes => Out) R) Own.law (.inr o) T = pure (v, T) := by rw [keeps, e]
        have e2 : keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T = pure (v, T) := by rw [keeps, e]
        rw [Prog.serve, e1]
        show _ = ((keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T).bind _).bind _
        rw [e2]; exact ih v T t
      | none =>
        have e1 : keeps (V := Two (fun _ : Bytes => Out) R) Own.law (.inr o) T =
          (fun v => (v, update T o (some v))) <$> sample (Own.law o) := by rw [keeps, e]
        have e2 : keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T =
          (fun v => (v, update T o (some v))) <$> sample (Own.law o) := by rw [keeps, e]
        rw [Prog.serve, e1]
        show _ = ((keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T).bind _).bind _
        rw [e2]; exact congrArg (Prog.draw (Own.law o)) (funext fun v => ih v _ t)
theorem beside_aside (h : Kernel R τ) (p : Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) α) (t : τ) :
    beside h (aside Own.law p) t = aside Own.law (Prod.fst <$> p.serve (passOwn h) t) := by
  rw [beside_eq]; exact beside_aside' h p _ t
/-- The program on the oracles of Plain that draws A and runs the player against h. -/
def hosted (h : Mat → Kernel R τ) (p : Mat → Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) Prop) (t : τ) :
    Prog (Bytes ⊕ Own G) (Plain G) Prop := do
  let A ← sample (unif Mat); Prod.fst <$> (p A).serve (passOwn (h A)) t
theorem Pr_beside (h : Mat → Kernel R τ) (p : Mat → Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) Prop) (t : τ) :
    Pr (do let A ← sample (unif Mat); beside (h A) (aside Own.law (p A)) t) = (chance (hosted h p t)).toReal := by
  rw [← Pr_aside]; simp only [beside_aside]; rfl
/-- The hashes at fixed values, beside the game h. -/
def under (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Kernel R τ) : Kernel (Three G R) τ :=
  fun c t => Common.fixed g (passOwn h c t)
section
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Kernel R τ) (t : τ)
@[simp] theorem under_hash (y : Bytes) : under g h (.inl (.inl y)) t = .pure (g (.inl y), t) := rfl
@[simp] theorem under_game (x : Q) : under g h (.inl (.inr x)) t = h x t := fx_sample g _
@[simp] theorem under_own (o : Own G) : under g h (.inr o) t = .pure (g (.inr o), t) := rfl
end
/-- Each call of the adversary is a run of step under the fixed hashes and the game. -/
def atUnder (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Kernel R τ) (c : Code G σ (Three G R)) (rho : Rho) (A : Mat) :
    Kernel (Call.Reply (G := G)) ((Mem G × σ) × τ) := served (under g h) fun x => (step c rho A x).run
def endsUnder (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Kernel R τ) (c : Code G σ (Three G R)) (A : Mat)
    (W : Forgery G → Prop → Read → Mem G → σ → Prop) (rho : Rho) (f : Forgery G) (s : (Mem G × σ) × τ) : ℝ≥0∞ :=
  mean (run (under g h) (reading c A W rho f s.1.2) s.2) fun r => ind (r.1.1 s.1.1 r.1.2)
theorem mean_hosted (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Mat → Kernel R τ) (c c' : Mat → Code G σ (Three G R))
    (s : σ) (t : τ) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (𝒜 : Attacker G) :
    mean (Common.fixed g (hosted h (fun A => play (c A) A s 𝒜 (reading (c' A) A W)) t)) ind =
      mean (unif Mat) fun A => mean (unif Rho) fun rho =>
        worth (atUnder g (h A) (c A) rho A) (endsUnder g (h A) (c' A) A W rho) (𝒜 rho A) ((.empty, s), t) := by
  simp only [hosted, fx_bind, fx_sample, mean_bind, fx_map, mean_map, fixed_serve]
  refine congrArg _ (funext fun A => ?_)
  show mean (run (under g (h A)) _ t) _ = _
  simp only [play, run_bind, run_sample, mean_bind, mean_map, run_pure, mean_pure]
  refine congrArg _ (funext fun rho => ?_)
  exact worth_serve (under g (h A)) _ (fun r t => endsUnder g (h A) (c' A) A W rho r.1 (r.2, t)) (𝒜 rho A) _ t
end Flurry
