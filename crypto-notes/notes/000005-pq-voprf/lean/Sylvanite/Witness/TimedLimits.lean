import Sylvanite.Witness.ServerTermsAll
import Sylvanite.Witness.Budgets
/-! The claim time at its limits: 2^60 - 1 keys and 2^64 - 1 requests, with a derived key, a corruption and upkeep. -/
open ENNReal Function
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Terms
open Final Final.Model Final.Scheme Timed Impl Impl.Code Claim Cost Budgets
open Sylvanite.Comp hiding pure

theorem wide_of {G α RG} {A : timed.Adv G RG α} {a b c d n t l} (e : Effort A a b c t l) (k : Calls A d (2 ^ 90))
    (h : n.eval < 2 ^ 64) : Wide A a b c d n t l := ⟨e, k, h⟩

theorem bite_time_limits (s : SuiteId) {r} (hr : r = s.row.rates ∨ r = s.row.rates.long) (Γ : Final.Play Rom (Option Bool))
    (h : s.D.Sharp r s.row.rust.id s.conf noAttempt Γ s.row.plain) :
    Γ.servers (s.row.spec.omu (untimed (calls plain (0, [], [])))) ≤ 1 / 2 ^ 30 := by
  obtain ⟨cx, e, h⟩ := h
  let n : Count := ⟨1, 2 ^ 60 - 1, 1, 2 ^ 64 - 1, 0, 0, 0, 0, 0, 0, 0⟩
  have a : AtServers (calls (M := timed) (RG := Srv.Ans (Option Bool)) plain ((0, [], []) : Forgery)) { n with check := 1 } := by
    constructor <;> exact cost_calls (M := timed) (by decide)
  have z : Checks (calls (RG := Srv.Ans (Option Bool)) plain ((0, [], []) : Forgery)) ⟨1, 5, 1⟩ 20 := by
    refine ⟨?_, ?_, ?_, bound_calls ?_ ?_⟩ <;> first | exact cost_calls (M := timed) (by decide) | decide
  have w : Wide (calls (RG := Srv.Ans (Option Bool)) plain ((0, [], []) : Forgery)) srvNums srvStrs forged (1 - ·.wCheck) n 0 50 := by
    refine ⟨⟨?_, bound_calls ?_ ?_⟩, ?_, ?_⟩ <;> first | exact cost_calls (M := timed) (by decide) | decide
  refine (h.omu _ n ⟨1, 5, 1⟩ (2 ^ 104) _ _ _ a z w (by decide) (by decide) rfl rfl rfl
    (by rcases hr with rfl | rfl <;> cases s <;> decide)).1.trans ?_
  obtain ⟨cx', e', -⟩ := Aeneas.Std.WP.spec_imp_exists s.new
  obtain rfl : cx' = cx := by simpa using (Chain.context_of (found s) e').symm.trans e
  have c : s.conf = confOf s.gauss s.gaussBits := by cases s <;> rfl
  have k := s.solves_zero e' (x := ⟨1, 5, 1⟩) (a.seeing (Srv.relabel noAttempt))
    ⟨z.tests.seeing _, z.bytes.seeing _, z.spare.seeing _, bound_seeing _ z.calls⟩ (w.seeing _) (by decide) rfl rfl rfl (by
      convert bound_seeing (Srv.relabel noAttempt) (bound_calls (M := timed) (RG := Srv.Ans (Option Bool)) (qs := plain)
        (a := ((0, [], []) : Forgery)) (w := Sum.elim (fun _ => 0) fun _ => 0) (n := 0) (P := (·.2 = ([], []))) (by decide) rfl) using 1
      funext q; cases q <;> rfl)
  have hK : (s.K : ℝ≥0∞) ≤ 16 := Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide)
  refine (Finset.sum_le_card_nsmul _ _ (1 / 2 ^ 90) fun i _ => ?_).trans ?_
  · simp only [c]
    erw [k i]
    grw [hK]
    rw [← toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one, toReal_zero]
    set_option exponentiation.threshold 600 in norm_num
  · rw [Finset.card_range, nsmul_eq_mul, ← toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one, n]
    norm_num

end Sylvanite.Witness.Terms
