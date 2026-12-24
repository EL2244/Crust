import Gyre.Unfiltered.Proof.Base1
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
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
theorem law_ret (a : α) (T : Table) : Coin.law (.ret a) T = .pure a := rfl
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
open Gyre.Unfiltered.Base

theorem law_eq_run (p : Coin.P α) (T : Table) : Coin.law p T = (run p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => rw [run_ret, PMF.pure_map]; rfl
  | coin n k ih => simp only [law_coin, run_coin, PMF.map_bind, ih]
  | ask x k ih =>
    cases h : T x with
    | some o => rw [law_ask_some h, run_ask_some h, ih]
    | none => simp only [law_ask_none h, run_ask_none h, PMF.map_bind, ih]
theorem run_bind (p : Coin.P α) (f : α → Coin.P β) (T : Table) : run (p >>= f) T = (run p T).bind fun r => run (f r.1) r.2 := by
  induction p generalizing T with
  | ret a => rw [run_ret, PMF.pure_bind]; rfl
  | coin n k ih => simp only [coin_bind, run_coin, PMF.bind_bind, ih]
  | ask x k ih =>
    cases h : T x with
    | some o => rw [ask_bind, run_ask_some h, run_ask_some h, ih]
    | none => simp only [ask_bind, run_ask_none h, PMF.bind_bind, ih]
theorem law_bind (p : Coin.P α) (f : α → Coin.P β) (T : Table) : Coin.law (p >>= f) T = (run p T).bind fun r => Coin.law (f r.1) r.2 := by
  simp only [law_eq_run, run_bind, PMF.map_bind]
theorem run_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P α) (T : Table) :
    run (Coin.unif β >>= f) T = (PMF.uniformOfFintype β).bind fun b => run (f b) T :=
  (uniform_bind_equiv (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm
    fun b => run (f b) T).symm
theorem law_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P α) (T : Table) :
    Coin.law (Coin.unif β >>= f) T = (PMF.uniformOfFintype β).bind fun b => Coin.law (f b) T := by
  simp only [law_eq_run, run_unif_bind, PMF.map_bind]
theorem leaf_of_run {p : Coin.P α} {T : Table} {r : α × Table} (h : r ∈ (run p T).support) : Leaf p r.1 := by
  induction p generalizing T with
  | ret a => rw [(PMF.mem_support_pure_iff _ _).1 h]; exact .ret a
  | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact .coin i (ih i h)
  | ask x k ih =>
    cases hx : T x with
    | some o => rw [run_ask_some hx] at h; exact .ask o (ih o h)
    | none =>
      rw [run_ask_none hx] at h
      obtain ⟨o, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      exact .ask o (ih o h)
theorem run_keeps {p : Coin.P α} {T : Table} {r : α × Table} (h : r ∈ (run p T).support) {x : Bytes} {o : Out}
    (hx : T x = some o) : r.2 x = some o := by
  induction p generalizing T with
  | ret a => rw [(PMF.mem_support_pure_iff _ _).1 h]; exact hx
  | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih i h hx
  | ask y k ih =>
    cases hy : T y with
    | some o' => rw [run_ask_some hy] at h; exact ih o' h hx
    | none =>
      rw [run_ask_none hy] at h
      obtain ⟨o', -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      refine ih o' h ?_
      rw [Function.update_of_ne (by rintro rfl; rw [hx] at hy; cases hy), hx]
theorem NoAsk.run {p : Coin.P α} (hp : NoAsk p) (T : Table) : Unfiltered.run p T = (Coin.law p fun _ => none).map fun a => (a, T) := by
  induction p with
  | ret a => rw [law_ret, PMF.pure_map]; rfl
  | coin n k ih =>
    rw [run_coin, law_coin, PMF.map_bind]
    exact congrArg _ (funext fun i => ih i (hp i))
  | ask x k ih => exact absurd hp.1 (by simp)
theorem NoAsk.law_bind {p : Coin.P α} (hp : NoAsk p) (f : α → Coin.P β) (T : Table) :
    Coin.law (p >>= f) T = (Coin.law p fun _ => none).bind fun a => Coin.law (f a) T := by
  rw [Unfiltered.law_bind, hp.run, PMF.bind_map]; rfl
theorem prob_le_one (p : Coin.P Bool) (T : Table) : prob p T ≤ 1 := PMF.coe_le_one _ _
theorem Pr_eq (p : Coin.P Bool) : Coin.Pr p = (prob p fun _ => none).toReal := rfl
theorem prob_bind (p : Coin.P α) (f : α → Coin.P Bool) (T : Table) :
    prob (p >>= f) T = ∑' r, run p T r * prob (f r.1) r.2 := by
  unfold prob; rw [law_bind, PMF.bind_apply]
theorem prob_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P Bool) (T : Table) :
    prob (Coin.unif β >>= f) T = ∑' b, PMF.uniformOfFintype β b * prob (f b) T := by
  unfold prob; rw [law_unif_bind, PMF.bind_apply]
theorem NoAsk.prob_bind {p : Coin.P α} (hp : NoAsk p) (f : α → Coin.P Bool) (T : Table) :
    prob (p >>= f) T = ∑' a, Coin.law p (fun _ => none) a * prob (f a) T := by
  unfold prob; rw [hp.law_bind, PMF.bind_apply]
theorem prob_bind_le {p : Coin.P α} {f g : α → Coin.P Bool} {T : Table} {ε : ℝ≥0∞}
    (h : ∀ r ∈ (run p T).support, prob (f r.1) r.2 ≤ prob (g r.1) r.2 + ε) :
    prob (p >>= f) T ≤ prob (p >>= g) T + ε := by
  rw [prob_bind, prob_bind]
  calc _ ≤ ∑' r, (run p T r * prob (g r.1) r.2 + run p T r * ε) := ENNReal.tsum_le_tsum fun r => by
        by_cases hr : run p T r = 0
        · simp only [hr, zero_mul, zero_le]
        · rw [← mul_add]; exact mul_le_mul_right (h r hr) _
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Gyre.Unfiltered
