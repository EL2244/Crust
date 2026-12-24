import Common.Hops.Proof.Eval
import Graupel.Proof.UpPadSpec
import Graupel.Proof.UpTool
import Graupel.Statement.Reductions.Verdict
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Engine Top Caps)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {α β δ : Type} {E : Engine}
  (v : Ends E β)

theorem val_left {Q Z σ γ : Type} {V : Q → Type} {W : Z → Type} (t : (z : Z) → W z) (K : (x : Q) → σ → PMF (V x × σ))
    (p : Prog Q V γ) (fin s) : Hop.val (beside t K) fin (p.via fun q => call (Sum.inl q)) s = Hop.val K fin p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask q k ih => exact (val_ask ..).trans ((congrArg (avg (K q s)) (funext fun r => ih r.1 r.2)).trans (val_ask ..).symm)
theorem val_le_dead {Q σ τ γ : Type} {V : Q → Type} {K : (x : Q) → σ → PMF (V x × σ)} {K' : (x : Q) → τ → PMF (V x × τ)} {fin fin'}
    (Rel : σ → τ → Prop) (dead : σ → Prop) (stay : ∀ x s, dead s → ∀ r ∈ (K x s).support, dead r.2) (lost : ∀ a s, dead s → fin a s = 0)
    (step : ∀ x s s' (F : V x × σ → ℝ≥0∞) (F' : V x × τ → ℝ≥0∞), Rel s s' → (∀ v t t', Rel t t' → F (v, t) ≤ F' (v, t')) →
      (∀ v t, dead t → F (v, t) = 0) → avg (K x s) F ≤ avg (K' x s') F') (last : ∀ a s s', Rel s s' → fin a s ≤ fin' a s')
    (p : Prog Q V γ) (s s') (e : Rel s s') : Hop.val K fin p s ≤ Hop.val K' fin' p s' := by
  induction p generalizing s s' with
  | ret a => rw [val_ret, val_ret]; exact last a s s' e
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s s' e
  | ask x k ih =>
    rw [val_ask, val_ask]
    exact step x s s' _ _ e (fun v t t' => ih v t t') fun v t => val_lost dead stay lost (k v) t
end Graupel.Proof.Up.Held
