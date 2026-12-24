import Quantum.Witness.Grover
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Deutsch's algorithm: one slot gives the sum of two bits -/
noncomputable section
namespace Quantum.Wit
open Classical Common Matrix Function
open scoped ENNReal

theorem born_signs (v : Fin 2 → ZMod 2) :
    born signs (shift (S := one 2) {0} v (first 2)) = PMF.pure (if v 0 + v 1 = 1 then 1 else 0) := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  ext i
  refine (born_eq signs (post 2 v) _ (mass_shift_first (by norm_num) v) (mass_signs v) (fun o => by positivity) ?_ i).trans ?_
  · rcases bit (v 0 + v 1) with h | h <;> simp [Fin.sum_univ_two, h, e, e.symm]
  · rcases bit (v 0 + v 1) with h | h <;> fin_cases i <;> simp [h, e, e.symm]
/-- The test after a program. -/
def test (b : ZMod 2) : Prog (Fin 2) (fun _ => ZMod 2) Bool := .ask 0 fun u => .ask 1 fun v => .ret (decide (b = u + v))
theorem fixed_deutsch (g : Fin 2 → ZMod 2) : fixed g ((deutsch.shadow ()).bind test) = .pure true := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  refine (val_every (S := one 2) (fun p => fixed g (p.bind test)) g (fun _ => True) (fun _ _ _ => rfl) id (fun _ r => r)
    (fun _ => trivial) _).trans ?_
  show (born signs (shift (S := one 2) {0} g (first 2))).bind (fun i => PMF.pure (decide ((if i = 1 then 1 else 0) = g 0 + g 1))) = _
  rw [born_signs, PMF.pure_bind]
  rcases bit (g 0 + g 1) with h | h <;> simp [h, e]
theorem avg_true (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by simp [avg, tsum_fintype]
theorem half (c : ZMod 2) (f : ZMod 2 → Bool) (h : ∀ y, f y = decide (c = y)) :
    ∑' y, unif (ZMod 2) y * (PMF.pure (f y) : PMF Bool) true = 1 / 2 := by
  rw [tsum_eq_single c fun y hy => by simp [h, hy.symm]]; simp [h]
/-- While one of the two values is not drawn, a guess of the sum holds with chance 1/2. -/
theorem test_half (b : ZMod 2) (T : Fin 2 → Option (ZMod 2)) (h : T 0 = none ∨ T 1 = none) :
    lazy (V := fun _ => ZMod 2) (fun _ => unif (ZMod 2)) (test b) T true = 1 / 2 := by
  have key (u : ZMod 2) (T : Fin 2 → Option (ZMod 2)) (h : T 1 = none) : lazy (V := fun _ => ZMod 2) (fun _ => unif (ZMod 2))
      (.ask 1 fun v => .ret (decide (b = u + v))) T true = 1 / 2 := by
    rw [lazy_ask_none _ h, PMF.bind_apply]
    exact half (b - u) _ fun y => decide_eq_decide.2 sub_eq_iff_eq_add'.symm
  cases h0 : T 0 with
  | some u => rw [test, lazy_ask_some _ h0]; exact key u T (h.resolve_left (by simp [h0]))
  | none =>
    rw [test, lazy_ask_none _ h0, PMF.bind_apply]
    cases h1 : T 1 with
    | none =>
      rw [tsum_congr fun u => congrArg _ (key u _ (by simp [h1])), ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | some v =>
      refine Eq.trans (tsum_congr fun u => ?_) (half (b - v) (fun u => decide (b = u + v)) fun y =>
        decide_eq_decide.2 sub_eq_iff_eq_add.symm)
      rw [lazy_ask_some (z := (1 : Fin 2)) (v := v) _ (by simp [h1])]; rfl
theorem draw_half {β : Type} (q : PMF β) (f : β → PMF Bool) (h : ∀ b ∈ q.support, f b true = 1 / 2) : q.bind f true = 1 / 2 := by
  rw [PMF.bind_apply, tsum_congr (g := fun b => q b * (1 / 2)) fun b => ?_, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  by_cases hb : b ∈ q.support
  · rw [h b hb]
  · simp [(PMF.apply_eq_zero_iff q b).2 hb]
theorem none_half (p : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2)) (hp : Law.Calls (fun _ => true) p 0) (T) (h : T 0 = none ∨ T 1 = none) :
    lazy (fun _ => unif (ZMod 2)) (p.bind test) T true = 1 / 2 := by
  induction p with
  | ret b => exact test_half b T h
  | draw q k ih => exact draw_half q _ fun b hb => ih b (hp b hb)
  | ask x k _ => exact absurd hp.1 (by simp)
theorem once_half (p : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2)) (hp : Law.Calls (fun _ => true) p 1) :
    lazy (fun _ => unif (ZMod 2)) (p.bind test) (fun _ => none) true = 1 / 2 := by
  induction p with
  | ret b => exact test_half b _ (.inl rfl)
  | draw q k ih => exact draw_half q _ fun b hb => ih b (hp b hb)
  | ask x k _ => exact draw_half _ _ fun y _ => none_half _ (hp.2 y) _ (by fin_cases x <;> simp)
theorem deutsch_holds : Deutsch := by
  refine ⟨⟨mass_first (by norm_num), fun _ => ⟨fun x => ⟨x, rfl, rfl⟩, (Finset.card_singleton _).le, le_rfl,
    signs_keeps.trans (one_any _ _), fun _ => trivial⟩⟩, ?_, once_half⟩
  refine (avg_true _).symm.trans ((avg_eq _ ((deutsch.shadow ()).bind test) (.ret true) _ (fun b => if b then 1 else 0)
    fun g => congrArg (avg · _) (fixed_deutsch g)).trans ?_)
  exact (avg_pure _ _).trans (if_pos rfl)
theorem witnesses : Finds ∧ Grover ∧ Deutsch := ⟨finds, grover_holds, deutsch_holds⟩
end Quantum.Wit
