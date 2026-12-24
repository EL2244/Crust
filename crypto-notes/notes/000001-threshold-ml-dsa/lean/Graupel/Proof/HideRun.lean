import Common.Hops.Proof.HiddenLate
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Quantum.Proof.BaseForm
import Quantum.Proof.BaseServe
import Quantum.Witness.ChainClaims
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hide
open Classical Function Common
open scoped ENNReal
variable {I Q Z α β σ N : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

def Ends (g : (z : Z) → V z) (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, Ends g P (k b)
  | .ask z k => Ends g P (k (g z))
theorem lazy_sure (b : α) (p : Prog Z V α) : ∀ T, (∀ g, Agrees T g → Ends g (· = b) p) → lazy ν p T = .pure b := by
  induction p with
  | ret a => exact fun T h => let ⟨g, a⟩ := exists_agrees ν T; congrArg PMF.pure (h g a)
  | draw q k ih =>
    exact fun T h => (bind_congr_on fun c hc => ih c T fun g a => h g a c hc).trans (PMF.bind_const ..)
  | ask z k ih =>
    intro T h
    cases e : T z with
    | some v => exact (lazy_ask_some k e).trans (ih v T fun g a => a z v e ▸ h g a)
    | none =>
      refine (lazy_ask_none k e).trans ((congrArg _ (funext fun v => ih v _ fun g a => ?_)).trans (PMF.bind_const ..))
      exact a z v (update_self ..) ▸ h g ((ext_update e v).agrees a)
theorem worth_sure {p : Prog Z V Bool} {T} (h : ∀ g, Ends g (· = true) p) : lazy ν p T true = 1 := by
  rw [lazy_sure true p T fun g _ => h g]; simp
theorem worth_ret (b : Bool) (T) : lazy ν (.ret b) T true = indB b := by cases b <;> simp [lazy_ret, indB]
theorem worth_draw (q : PMF β) (k : β → Prog Z V Bool) (T) :
    lazy ν (.draw q k) T true = avg q fun b => lazy ν (k b) T true := bind_true ..
theorem worth_new {z : Z} (k : V z → Prog Z V Bool) {T : Tab V} (h : T z = none) :
    lazy ν (.ask z k) T true = avg (ν z) fun v => lazy ν (k v) (update T z (some v)) true := by
  rw [lazy_ask_none k h, bind_true]
theorem still_new {T : Tab V} {z z' : Z} (v : V z) (e : z' ≠ z) (h : T z' = none) : update T z (some v) z' = none :=
  (update_of_ne e ..).trans h
theorem two_pow_le {m k n : ℕ} (h : 2 ≤ m) (l : k ≤ n) : 2 ^ k ≤ m ^ n :=
  (Nat.pow_le_pow_right two_pos l).trans (Nat.pow_le_pow_left h n)
theorem chance_alike (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    {A A' : I → Prog Q R α} (e : ∀ i, Alike (A i) (A' i)) : (Game.on ν f h l).chance A = (Game.on ν f h l).chance A' := by
  rw [chance_on, chance_on]
  exact congrArg (fun m : PMF Bool => (m true).toReal)
    (Alike.lazy_eq (Alike.bind_right f fun y => Alike.bind_left (Alike.serve_left (e y.1) _ _) _) _ _)

variable [Fintype N] [Nonempty N]
theorem avg_is (n : N) {P : N → Prop} [∀ m, Decidable (P m)] (h : ∀ m, P m ↔ m = n) :
    avg (unif N) (fun m => indB (decide (P m))) = (Fintype.card N : ℝ≥0∞)⁻¹ :=
  (congrArg _ (funext fun m => congrArg indB (decide_eq_decide.2 (h m)))).trans (Key.avg_point n)

open Quantum
def reading (v : ChainWit.Val) : Fin 2 := if v = 1 then 1 else 0
end Graupel.Proof.Hide
