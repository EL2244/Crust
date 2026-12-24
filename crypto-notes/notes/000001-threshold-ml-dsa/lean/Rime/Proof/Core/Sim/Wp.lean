import Common.Hops.Proof.LawVia
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop
noncomputable section
namespace Shared.Games.Roster.Core.Sim
open Classical Function Common
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg avg_const)
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
theorem avg_mono {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' := avg_le_avg fun a _ => h a
theorem avg_zero (p : PMF α) : avg p (fun _ => 0) = 0 := avg_const p 0

variable (h : (x : Q) → τ → PMF (R x × τ))
theorem lawWith_bind (p : Prog Q R β) (f : β → Prog Q R α) (t : τ) :
    lawWith h (p >>= f) t = (lawWith h p t).bind fun r => lawWith h (f r.1) r.2 := by
  show lawWith h (p.bind f) t = _
  induction p generalizing t with
  | ret a => exact (PMF.pure_bind (a, t) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b t)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x t).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem lawWith_map (p : Prog Q R β) (f : β → α) (t : τ) :
    lawWith h (f <$> p) t = (lawWith h p t).map fun r => (f r.1, r.2) := lawWith_bind h p _ t
theorem lawWith_call (x : Q) (t : τ) : lawWith h (call x) t = h x t := PMF.bind_pure _
theorem lawWith_via {a : (x : Q') → Prog Q R (R' x)} {g : (x : Q') → R' x} {t : τ} (e : ∀ x, lawWith h (a x) t = .pure (g x, t))
    (p : Prog Q' R' α) : lawWith h (p.via a) t = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (lawWith_bind h (a x) _ t).trans (by rw [e, PMF.pure_bind]; exact ih _)

theorem live (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) (fin : α → σ → ℝ≥0∞) (fin' : α → τ → ℝ≥0∞)
    (Rel : σ → τ → Prop) (Dead : σ → Prop) (dead : ∀ a s, Dead s → fin a s = 0)
    (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → (∀ r s', Dead s' → F (r, s') = 0) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero : ∀ (p : Prog Q R α) s, Dead s → val h fin p s = 0 := by
    intro p
    induction p with
    | ret a => exact fun s d => (avg_pure _ _).trans (dead a s d)
    | draw p k ih => exact fun s d => (avg_bind' ..).trans (le_antisymm ((avg_mono fun b => (ih b s d).le).trans (avg_zero _).le) zero_le)
    | ask x k ih =>
      exact fun s d => (avg_bind' ..).trans
        (le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stays x s d r hr)).le).trans (avg_zero _).le) zero_le)
  induction p with
  | ret a => exact fun s t r => (avg_pure _ _).trans_le ((last a s t r).trans_eq (avg_pure (a, t) fun r => fin' r.1 r.2).symm)
  | draw p k ih => exact fun s t r => (avg_bind' ..).trans_le ((avg_mono fun b => ih b s t r).trans_eq (avg_bind' ..).symm)
  | ask x k ih =>
    exact fun s t r => (avg_bind' ..).trans_le ((step x s t _ _ r (fun a s' t' e => ih a s' t' e)
      fun a s' d => zero (k a) s' d).trans_eq (avg_bind' ..).symm)
end Shared.Games.Roster.Core.Sim
