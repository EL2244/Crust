import MoulinMajority.Sealed.Adaptive.Moves.Tables.GamesLog
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Pins
/-! # The game with given readings, as one program -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem} {win : Goal (layered (gear K G)) α} {Z : Type} {V : Z → Type}
section Via
variable {Z' : Type} {V' : Z' → Type} {w : Pinned G} {r : (z : Mixed G) → Prog Z V (Mixed.Ans G z)} (s : (z : Z) → Prog Z' V' (V z))
theorem via_answering (x c) : (answering T K w r x c).via s = answering T K w (fun z => (r z).via s) x c := by
  cases x with
  | oracle z => exact Hop.via_map ..
  | corrupt i => rfl
  | ideal b j => rfl
  | step i run x =>
    rw [answering, answering]; split_ifs
    · rw [Hop.via_bind, Common.via_via]
      exact congrArg _ (funext fun o => by rw [Hop.via_map, Common.via_via])
    · rfl
theorem via_ending (a c) : (ending T K w r win a c).via s = ending T K w (fun z => (r z).via s) win a c := by
  rw [ending, ending, Hop.via_map]; exact congrArg _ (Common.via_via ..)
theorem via_parRun (A y) : (parRun T K w win r A y).via s = parRun T K w win (fun z => (r z).via s) A y := by
  simp only [parRun, Hop.via_bind, Hop.via_serve, via_answering, via_ending]
end Via
/-- Two hosts that answer alike while an invariant holds give the same runs. -/
theorem serve_same {Q σ : Type} {R : Q → Type} {g : (z : Z) → V z} {H H' : (x : Q) → σ → Prog Z V (R x × σ)} (Inv : σ → Prop)
    (same : ∀ x c, Inv c → fixed g (H x c) = fixed g (H' x c)) (keeps : ∀ x c, Inv c → Leaves (fun y => Inv y.2) (H' x c)) (p : Prog Q R β) (c) (h : Inv c) :
    fixed g (p.serve H c) = fixed g (p.serve H' c) := by
  induction p generalizing c with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b c h)
  | ask x k ih =>
    refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
    rw [same x c h]
    exact Common.bind_congr_support _ fun y m => ih y.1 y.2 (leaves_at (keeps x c h) y m)
theorem bind_le {p : PMF β} {f f' : β → PMF Prop} {ε : β → ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε b) : p.bind f True ≤ p.bind f' True + avg p ε := by
  rw [PMF.bind_apply, PMF.bind_apply, avg, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun b => (mul_le_mul_right (h b) _).trans_eq (mul_add ..)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
