import Refine.GlazeNamed.Statement.Forms
/-! # Two laws of bind for programs -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {Q Q' α β σ : Type} {A : Q → Type} {A' : Q' → Type} {a : (x : Q) → A x → Prop} {a' : (x : Q') → A' x → Prop}

theorem assoc {γ : Type} (p : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    p >>= f >>= g = p >>= fun x => f x >>= g := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
variable {h : (x : Q) → σ → Prog Q' A' (A x × σ)}
theorem serve_bind (p : Prog Q A α) (f : α → Prog Q A β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s >>= fun r => _) = (h x s >>= fun r => _) >>= _
    rw [assoc]; exact congrArg _ (funext fun r => ih _ _)
end Refine.Glaze.Play
