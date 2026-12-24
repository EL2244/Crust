import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Circuit.Plan
open Common Common.Coin

noncomputable section
namespace Shared.Circuit
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type} {n : ℕ}

def run : Coin.P α → Table → PMF (α × Table)
  | .ret a, T => .pure (a, T)
  | .coin n k, T => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => run (k i) T
  | .ask x k, T => match T x with
    | some o => run (k o) T
    | none => (PMF.uniformOfFintype Out).bind fun o => run (k o) (Function.update T x (some o))

namespace Base
theorem law_coin (k : Fin (n + 1) → Coin.P α) (T : Table) :
    Coin.law (.coin n k) T = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => Coin.law (k i) T := rfl
theorem law_ask_some {x : Bytes} {o : Out} {T : Table} (h : T x = some o) (k : Out → Coin.P α) :
    Coin.law (.ask x k) T = Coin.law (k o) T := by simp only [Coin.law, h]
theorem law_ask_none {x : Bytes} {T : Table} (h : T x = none) (k : Out → Coin.P α) :
    Coin.law (.ask x k) T = (PMF.uniformOfFintype Out).bind fun o => Coin.law (k o) (Function.update T x (some o)) := by
  simp only [Coin.law, h]
theorem run_ret (a : α) (T : Table) : run (.ret a) T = .pure (a, T) := rfl
theorem run_coin (k : Fin (n + 1) → Coin.P α) (T : Table) :
    run (.coin n k) T = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => run (k i) T := rfl
theorem run_ask_some {x : Bytes} {o : Out} {T : Table} (h : T x = some o) (k : Out → Coin.P α) :
    run (.ask x k) T = run (k o) T := by simp only [run, h]
theorem run_ask_none {x : Bytes} {T : Table} (h : T x = none) (k : Out → Coin.P α) :
    run (.ask x k) T = (PMF.uniformOfFintype Out).bind fun o => run (k o) (Function.update T x (some o)) := by
  simp only [run, h]
theorem bind_congr {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · rw [ha, zero_mul, zero_mul]
  · rw [h a ha]
theorem uniform_map_equiv [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (e : β ≃ γ) :
    (PMF.uniformOfFintype β).map e = PMF.uniformOfFintype γ := by
  ext c
  rw [PMF.map_apply, tsum_eq_single (e.symm c) fun b hb => if_neg fun h => hb (by rw [h, e.symm_apply_apply]),
    if_pos (e.apply_symm_apply c).symm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem uniform_bind_equiv [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (e : β ≃ γ) (f : γ → PMF α) :
    (PMF.uniformOfFintype γ).bind f = (PMF.uniformOfFintype β).bind fun b => f (e b) := by
  rw [← uniform_map_equiv e, PMF.bind_map]; rfl
end Base
open Shared.Circuit.Base

theorem law_eq_run (p : Coin.P α) (T : Table) : Coin.law p T = (run p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => rw [run_ret, PMF.pure_map]; rfl
  | coin n k ih => simp only [law_coin, run_coin, PMF.map_bind, ih]
  | ask x k ih =>
    cases h : T x with
    | some o => rw [law_ask_some h, run_ask_some h, ih]
    | none => simp only [law_ask_none h, run_ask_none h, PMF.map_bind, ih]
theorem run_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P α) (T : Table) :
    run (Coin.unif β >>= f) T = (PMF.uniformOfFintype β).bind fun b => run (f b) T :=
  (uniform_bind_equiv (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm
    fun b => run (f b) T).symm
theorem law_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P α) (T : Table) :
    Coin.law (Coin.unif β >>= f) T = (PMF.uniformOfFintype β).bind fun b => Coin.law (f b) T := by
  simp only [law_eq_run, run_unif_bind, PMF.map_bind]

end Shared.Circuit
