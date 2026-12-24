import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Engine.TossCount
import MoulinUnaided.Proof.Majority.Field
open Common
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Finset
open Common (Two)
open Common.Law (Calls)
open Common (onBelow)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
variable
  {a b l z f : Bool}

theorem calls_serve_two {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {c d : Q → Bool} {c' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Calls c' (h x s) ((c x).toNat + (d x).toNat))
    {q : Prog Q R β} {n m : ℕ} (hq : Calls c q n) (hq' : Calls d q m) (s : σ) : Calls c' (q.serve h s) (n + m) := by
  induction q generalizing n m s with
  | ret a => trivial
  | draw μ k ih => exact fun i hi => ih i (hq i hi) (hq' i hi) s
  | ask x k ih =>
    exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (hh x s) fun r => ih r.1 (hq.2 r.1) (hq'.2 r.1) r.2) (by have := hq.1; have := hq'.1; omega)
end MoulinUnaided.Whole.KeyStore
