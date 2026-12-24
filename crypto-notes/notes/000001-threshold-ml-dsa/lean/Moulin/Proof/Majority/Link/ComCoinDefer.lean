import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Layer.Prim.Law
open Common
noncomputable section
namespace Moulin.Engine.Maj.Com
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg ofCoins)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_comm avg_const avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project)
variable {α β σ τ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem val_call (h : (x : Q) → τ → PMF (R x × τ)) (x : Q) (g : R x → τ → ℝ≥0∞) (t : τ) :
    val h g (call x) t = avg (h x t) fun r => g r.1 r.2 := by simp [call]
def under (g : (y : Q') → τ → PMF (R' y × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (z : σ × τ) :
    PMF (R x × σ × τ) := (lawWith g (h x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
theorem avg_under (g : (y : Q') → τ → PMF (R' y × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s t)
    (φ : R x × σ × τ → ℝ≥0∞) : avg (under g h x (s, t)) φ = val g (fun r t => φ (r.1, r.2, t)) (h x s) t := avg_map ..
theorem val_under (g : (y : Q') → τ → PMF (R' y × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (φ : α → σ × τ → ℝ≥0∞)
    (p : Prog Q R α) (s t) : val g (fun r t => φ r.1 (r.2, t)) (p.serve h s) t = val (under g h) φ p (s, t) :=
  val_project Prod.mk (fun x s t φ => (avg_under g h x s t φ).symm) φ p s t
theorem lookup_map {γ δ : Type} [BEq γ] (l : List (γ × β)) (f : β → δ) (k : γ) :
    (l.map fun y => (y.1, f y.2)).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, List.lookup]; split <;> simp [ih]

end Moulin.Engine.Maj.Com
