import Graupel.Proof.SignBase
import Graupel.Proof.UpPadSpec
import Graupel.Proof.UpTool
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Engine Top Caps Yields)
open scoped ENNReal
variable {Q Z σ α β δ : Type} {R : Q → Type} {V : Z → Type}

theorem val_route {H : (x : Q) → σ → PMF (R x × σ)} {r : (z : Z) → Prog Q R (V z)} {g : (z : Z) → V z}
    (h : ∀ z s, lawWith H (r z) s = .pure (g z, s)) (p : Prog Z V β) (fin : β → σ → ℝ≥0∞) (s : σ) :
    Hop.val H fin (p.via r) s = avg (fixed g p) fun b => fin b s := by
  induction p with
  | ret a => exact (val_pure ..).trans (avg_pure a fun b => fin b s).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (Hyb.avg_bind' ..).symm)
  | ask z k ih => exact (val_bind ..).trans ((congrArg (avg · _) (h z s)).trans ((avg_pure ..).trans (ih _)))
theorem law_side (g : (z : Z) → V z) (H : (x : Q) → σ → PMF (R x × σ)) (z : Z) (s : σ) :
    lawWith (beside g H) (call (Sum.inr z)) s = .pure (g z, s) := PMF.pure_bind ..
theorem yields_side (g : (z : Z) → V z) (H : (x : Q) → σ → PMF (R x × σ)) (z : Z) (fin : δ → σ → ℝ≥0∞) (s : σ) :
    Yields (Hop.val (beside g H) fin · s) (call (Sum.inr z)) (g z) := fun _ => (val_ask ..).trans (avg_pure ..)
theorem kept_law {H : (x : Q) → σ → PMF (R x × σ)} {P : σ → Prop} (h : ∀ x s, P s → ∀ r ∈ (H x s).support, P r.2)
    {P' : α → Prop} {p : Prog Q R α} (l : Leaves P' p) : ∀ s, P s → ∀ r ∈ (lawWith H p s).support, P r.2 ∧ P' r.1 := by
  induction p with
  | ret a => intro s e r m; obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨e, l⟩
  | draw q k ih => intro s e r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih b (l b) s e r m
  | ask x k ih => intro s e r m; obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih _ (l _) _ (h x s e b u) r m

end Graupel.Proof.Up
