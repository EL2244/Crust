import Common.Hops.Proof.LawVal
import Quantum.Proof.BuiltOwn
import Moulin.Proof.Engine.Bridge
import MoulinUnaided.Proof.Whole.Channels.AfterBase
open Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Bound comKeys gap gaps)
open Common.Hop (val)
open _root_.Common (Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab val_pure val_bind val_map val_sample val_draw val_ask val_ret avg_add avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Box.Setup} {α γ δ σ σ' τ υ I Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
attribute [local irreducible] comKeys

def side (h : (x : Q') → σ → Prog Q R (R' x × σ)) : (x : Q' ⊕ Empty) → σ → Prog Q R (Two R' Nothing x × σ)
  | .inl x, s => h x s | .inr e, _ => e.elim
theorem serve_aside (h : (x : Q') → σ → Prog Q R (R' x × σ)) (ν) (p : Prog (Q' ⊕ Empty) (Two R' Nothing) γ) (T s) :
    (Prod.fst <$> p.serve (keeps ν) T).serve h s = p.serve (side h) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem serve_via (h : (x : Q') → σ → Prog Q R (R' x × σ)) (f : (x : Q'') → Prog Q' R' (R'' x)) (p : Prog Q'' R'' γ) (s : σ) :
    (p.via f).serve h s = p.serve (fun x s => (f x).serve h s) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem serve_both {a : (x : Q'') → σ → Prog Q' R' (R'' x × σ)} {b : (x : Q') → σ' → Prog Q R (R' x × σ')}
    {c : (x : Q'') → τ → Prog Q R (R'' x × τ)} (φ : σ → σ' → τ)
    (e : ∀ x s t, (fun r => (r.1.1, φ r.1.2 r.2)) <$> (a x s).serve b t = c x (φ s t)) (p : Prog Q'' R'' γ) (s t) :
    (fun r => (r.1.1, φ r.1.2 r.2)) <$> (p.serve a s).serve b t = p.serve c (φ s t) := by
  induction p generalizing s t with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    show _ <$> (a x s >>= _).serve b t = c x _ >>= _
    rw [← e, bind_map_left, Bridge.fserve_bind, _root_.map_bind]
    exact bind_congr fun r => ih ..
theorem val_draws (g : (x : Q) → υ → PMF (R x × υ)) (p : M γ) (F : γ → υ → ℝ≥0∞) (t : υ) :
    Hop.val g F (draws p) t = avg (distM 0 p) fun a => F a t := by
  induction p with
  | ret b => exact (Tool.Hyb.val_ret ..).trans (avg_pure b fun a => F a t).symm
  | coin n k ih => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind ..).symm)
  | ask x k ih =>
    cases x with
    | hash y => exact ih _
    | gauss s c => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind ..).symm)
    | pick μ => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind ..).symm)
theorem serve_draws (h : (x : Q') → σ → Prog Q R (R' x × σ)) (p : M γ) (s : σ) :
    (draws p : Prog Q' R' γ).serve h s = (·, s) <$> draws p := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih =>
    cases x with
    | hash y => exact ih _
    | gauss s c => exact congrArg (Prog.draw _) (funext ih)
    | pick μ => exact congrArg (Prog.draw _) (funext ih)

variable (g : (x : Q) → υ → PMF (R x × υ)) (h : Inner G τ R) (fin : α → τ → υ → ℝ≥0∞) (w : τ) (t : υ)
variable {g h fin w} (hh : h.Fits) (h1 : ∀ a w t, fin a w t ≤ 1) (h0 : h.get w = .init)
include hh h1 h0
omit hh h1 h0

theorem real_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (l : ENNReal.ofReal a ≤ .ofReal b + .ofReal c) : a ≤ b + c :=
  (ENNReal.ofReal_le_ofReal_iff (add_nonneg hb hc)).1 (l.trans_eq (ENNReal.ofReal_add hb hc).symm)
theorem ofReal_on {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f h) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    ENNReal.ofReal ((Game.on ν f h l).chance A) = Hop.val (tab ν) (fun b _ => indB b) (play f h l A) fun _ => none := by
  rw [Tool.Hyb.chance_on fixes, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Tool.Hyb.val_le_one _ _ (fun b _ => Tool.Hyb.ind_le b) _ _))]

theorem aside_below (ν) (p : Box.Boxed γ) (T) : Prod.fst <$> (Box.below p).serve (keeps (V' := Nothing) ν) T = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem below_bind (p : Box.Boxed γ) (f : γ → Box.Boxed δ) : Box.below (p >>= f) = Box.below p >>= fun a => Box.below (f a) := Hop.via_bind ..
theorem below_serve (a : (x : Q) → σ → Box.Boxed (R x × σ)) (p : Prog Q R γ) (s) :
    Box.below (p.serve a s) = p.serve (fun x s => Box.below (a x s)) s := Hop.via_serve ..
theorem below_draws (p : M γ) : Box.below (draws p) = draws p := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih =>
    cases x with
    | hash y => exact ih _
    | gauss s c => exact congrArg (Prog.draw _) (funext ih)
    | pick μ => exact congrArg (Prog.draw _) (funext ih)
theorem run_below (fin : α → Sim G → Box.Boxed Moulin.Proof.Box.Output) (A : Prog (Box.Call G) Box.Call.Reply α) (ν) :
    aside ν (A.serve (fun x m => Box.below (Sim.answer x m)) .init >>= fun r => Box.below (fin r.1 r.2)) =
      A.serve Sim.answer .init >>= fun r => fin r.1 r.2 := by
  rw [← below_serve, ← below_bind]; exact aside_below ..
end MoulinUnaided.Whole.CheckLayer
