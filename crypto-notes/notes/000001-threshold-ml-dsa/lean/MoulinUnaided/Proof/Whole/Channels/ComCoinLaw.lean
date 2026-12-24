import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinUnaided.Proof.Whole.Channels.ComCoinDefer
import MoulinUnaided.Whole.Commit.Toss
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazyT_bind lazyT_map lazy_bind)
open Common.Hop (val)
open _root_.Common (odds Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab nil avg_comm avg_const avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside)
variable {G : Setup} {F : Face G} {α β ι σ τ υ S Q Q₁ Q' Z : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R' : Q' → Type} {V : Z → Type}
attribute [local irreducible] crs

abbrev beside (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) := Shared.Gauss.Tool.Hyb.both h ν
section
variable (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (t : τ) (T : Tab V)
theorem val_below (x : Q) (g : R x → τ × Tab V → ℝ≥0∞) :
    val (α := R x) (beside h ν) g (call (Sum.inl x)) (t, T) = avg (h x t) fun r => g r.1 (r.2, T) :=
  (val_call (R := Two R V) (beside h ν) (Sum.inl x) g (t, T)).trans (avg_map ..)
theorem val_table (z : Z) (g : V z → τ × Tab V → ℝ≥0∞) :
    val (α := V z) (beside h ν) g (call (Sum.inr z)) (t, T) = avg (tab ν z T) fun r => g r.1 (t, r.2) :=
  (val_call (R := Two R V) (beside h ν) (Sum.inr z) g (t, T)).trans (avg_map ..)
theorem val_left (p : Prog Q R β) (g : β → τ × Tab V → ℝ≥0∞) :
    val (beside h ν) g (p.via fun x => call (Sum.inl x)) (t, T) = val h (fun b t => g b (t, T)) p t := by
  induction p generalizing t with
  | ret a => exact (val_ret ..).trans (val_ret h (fun b t => g b (t, T)) a t).symm
  | draw p k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b t)).trans (val_draw ..).symm)
  | ask x k ih =>
    exact (val_bind' ..).trans ((val_below h ν t T x _).trans ((congrArg _ (funext fun r : R x × τ => ih r.1 r.2)).trans (val_ask ..).symm))
end
theorem val_stack (g : (y : Q') → τ → PMF (R' y × τ)) (lay : (x : Q) → υ → Prog Q₁ R₁ (R x × υ))
    (srv : (y : Q₁) → σ → Prog Q' R' (R₁ y × σ)) (host : (x : Q) → S → Prog Q' R' (R x × S)) (pack : υ → σ → S)
    (hh : ∀ x u w, host x (pack u w) = (fun r => (r.1.1, pack r.1.2 r.2)) <$> (lay x u).serve srv w)
    (φ : α → S → τ → ℝ≥0∞) (ψ : α → σ × τ → ℝ≥0∞) (hφ : ∀ a u w t, φ a (pack u w) t = ψ a (w, t)) (B : Prog Q R α) (u w t) :
    val g (fun r t => φ r.1 r.2 t) (B.serve host (pack u w)) t = val (under g srv) (fun r z => ψ r.1 z) (B.serve lay u) (w, t) := by
  induction B generalizing u w t with
  | ret a => exact (val_ret ..).trans ((hφ ..).trans (val_ret (under g srv) (fun r z => ψ r.1 z) (a, u) (w, t)).symm)
  | draw p k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b u w t)).trans (val_draw ..).symm)
  | ask x k ih =>
    refine (val_bind' g _ (host x (pack u w)) _ t).trans (Eq.trans ?_ (val_bind' _ _ (lay x u) _ (w, t)).symm)
    rw [hh, val_map, ← val_under]
    exact congrArg (val g · _ t) (funext fun r => funext fun t => ih _ _ _ t)

variable (W : Keyed F α) (ρ : Rules G) (s : Crs G)
abbrev Low := Prog (Point G ⊕ W.K.Z) (Two (fun _ => Val G) W.K.V)
def moved (y : Move (face F)) (w : World G × W.K.σ) : Low W (y.Reply × World G × W.K.σ) :=
  (fun r : (y.Reply × World G) × W.K.σ => (r.1.1, r.1.2, r.2)) <$>
    W.K.beside ((ofCoins (answer ρ s (real ρ s) y w.1)).serve (W.on (pure 0)).around w.2)
def textT : (x : Tell (face F)) → World G × W.K.σ → Low W (x.Reply × World G × W.K.σ)
  | .move y, w => moved W ρ s y w
  | .ask p, w => (·, w) <$> call (Sum.inl p)
  | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
  | .last .., w => pure ((), w)
def seenOf (w : World G) : List (Party G × Digest G × Option Echo) := w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
end MoulinUnaided.Whole.LatticeCommit
