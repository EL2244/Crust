import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.TossCount
import MoulinUnaided.Proof.Majority.Field
open Common
noncomputable section
namespace Moulin.Engine.Maj.Com
open Classical Finset
open _root_.Common (Two)
open Common.Law (Calls)
open _root_.Common (onBelow)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
variable {α β σ Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type}

theorem calls_serve {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Calls c' (h x s) (c x).toNat) {q : Prog Q R β} {n : ℕ} (hq : Calls c q n) (s : σ) :
    Calls c' (q.serve h s) n := by
  induction q generalizing n s with
  | ret a => trivial
  | draw m k ih => exact fun i hi => ih i (hq i hi) s
  | ask x k ih => exact Toss.calls_mono (Toss.calls_bind (hh x s) fun r => ih r.1 (hq.2 r.1) r.2) (by have := hq.1; omega)
theorem calls_call {c : Q → Bool} (x : Q) {b : Bool} (h : c x = b) : Calls c (call (R := R) x) b.toNat :=
  ⟨by rw [h], fun _ => trivial⟩

end Moulin.Engine.Maj.Com
