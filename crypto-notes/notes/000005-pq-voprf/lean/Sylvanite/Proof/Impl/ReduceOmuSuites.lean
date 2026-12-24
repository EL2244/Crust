import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceOmuBase
import Sylvanite.Proof.Impl.ReduceOmuPhases
import Sylvanite.Proof.Impl.ReduceOmuLinks
import Sylvanite.Proof.Impl.ReduceConsts
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Math.Cost.Suites
import Sylvanite.Proof.Math.Live.Rates
import Sylvanite.Proof.Leak.Bounds.P192T.ReduceOmuFront
import Sylvanite.Proof.Leak.Bounds.V192.ReduceOmuFront
import Sylvanite.Proof.Leak.Bounds.V192T.ReduceOmuFront
import Sylvanite.Proof.Leak.Bounds.B192.ReduceOmuFront
/-! The code of the machines meets its bounds, for each suite. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal
set_option maxRecDepth 8000

namespace Sylvanite.Impl
open Cost Nizk Suites Seeding Leak Leak.Bound
variable {cx : params_ctx.Ctx} {Lk : Type} {t qH qE qV l T : ℕ}

theorem confOf_cs {n} (cs : Array U64 n) (b k col) : (confOf cs b k col).cs.val = cs.val := by simp [confOf]

theorem start_le {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
    [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
    {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {nc : Usize} {cs : Array U64 nc} {bits}
    (ok : ConfOk (kc := kc) (confOf cs bits 0 0)) :
    frontCost (2 ^ 20) (2 ^ 23) (2 ^ 33) (2 ^ 40) (2 ^ 33) (2 ^ 39) + omuBudget.start 1 697 2642 (pubCoins C c kc cs) +
      2 * (omuBudget.κ 1 697 2642 .light + 137) + omuBudget.κ 1 697 2642 .test +
      (omuBudget.κ 1 697 2642 .test + omuBudget.σ 1 697 2642 1 0) ≤ 2 ^ 58 := by
  have : pubCoins C c kc cs ≤ 2 ^ 33 := by
    have := ok.fit
    simp only [confOf_cs] at this
    simp only [pubCoins, partsOf, Consts.parts, confOf_cs, List.sum_cons, List.sum_nil]; omega
  simp only [frontCost, Budget.start, Budget.κ, Budget.σ, Budget.lin, omuBudget, Nat.zero_ne_one, if_false]
  omega

theorem factor_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 ≤ ENNReal.ofReal ((b / a : ℚ) : ℝ) * ((a : ℝ≥0∞) / b) := by
  have : ENNReal.ofReal ((b / a : ℚ) : ℝ) = (b : ℝ≥0∞) / a := by
    push_cast; rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp
  rw [this, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_comm (b : ℝ≥0∞), ← mul_mul_mul_comm,
    ENNReal.mul_inv_cancel (by simpa) (by simp), ENNReal.mul_inv_cancel (by simpa) (by simp), one_mul]

protected theorem _root_.Sylvanite.SuiteId.wf (s : SuiteId) (e : params_ctx.Ctx.new s.rust = .ok cx) : cx.s = s.rust ∧ Ctx.WF cx s.C :=
  of_spec (P := fun cx => cx.s = s.rust ∧ Ctx.WF cx s.C) s.new e

protected theorem _root_.Sylvanite.SuiteId.front (s : SuiteId) (e : params_ctx.Ctx.new s.rust = .ok cx) : TryOk cx (2 ^ 40) (2 ^ 33) (2 ^ 39) ∧
    ∀ {cf x n g}, KeyOk (s.wf e).2 cf x n g → x.length ≤ 2 ^ 20 → n ≤ 2 ^ 23 → FrontOk cx cf x n (2 ^ 33) := by
  have F := s.omuLinks cx (s.wf e).2 (s.wf e).1
  cases s
  · have hx := fun O => ((@Bounds.P192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
    exact ⟨tryOk_of F (fun O w => @Bounds.P192T.try_key Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx w (hx O)) (by decide),
      fun hK => frontOk_of hK (@Bounds.P192T.omu_key_words Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx (hx 0))
        (fun x w => @Bounds.P192T.omu_key Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx x w (hx 0)) (by decide)⟩
  · have hx := fun O => ((@Bounds.V192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
    exact ⟨tryOk_of F (fun O w => @Bounds.V192.try_key Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx w (hx O)) (by decide),
      fun hK => frontOk_of hK (@Bounds.V192.omu_key_words Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx (hx 0))
        (fun x w => @Bounds.V192.omu_key Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx x w (hx 0)) (by decide)⟩
  · have hx := fun O => ((@Bounds.V192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
    exact ⟨tryOk_of F (fun O w => @Bounds.V192T.try_key Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx w (hx O)) (by decide),
      fun hK => frontOk_of hK (@Bounds.V192T.omu_key_words Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx (hx 0))
        (fun x w => @Bounds.V192T.omu_key Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx x w (hx 0)) (by decide)⟩
  · have hx := fun O => ((@Bounds.B192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
    exact ⟨tryOk_of F (fun O w => @Bounds.B192.try_key Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx w (hx O)) (by decide),
      fun hK => frontOk_of hK (@Bounds.B192.omu_key_words Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx (hx 0))
        (fun x w => @Bounds.B192.omu_key Wt.steps (Hasher.oracle 0) _ (HB.oracle 0) _ cx x w (hx 0)) (by decide)⟩

protected theorem _root_.Sylvanite.SuiteId.codeOk (s : SuiteId) (e : params_ctx.Ctx.new s.rust = .ok cx) :
    CodeOk (s.omuLinks cx (s.wf e).2 (s.wf e).1) s.gauss s.gaussBits omuBudget :=
  have hl : ∀ k col, (confOf s.gauss s.gaussBits k col).cs.val.length = s.gaussC.length :=
    fun _ _ => by rw [confOf_cs, ← s.gauss_eq.1, List.length_map]
  have hb : 1 ≤ s.gaussBits.val ∧ s.gaussBits.val ≤ 28 := by rw [s.gauss_eq.2]; cases s <;> decide
  have ok : ∀ k col, ConfOk (kc := s.key) (confOf s.gauss s.gaussBits k col) :=
    fun _ _ => ⟨hb.1, hb.2, by rw [hl]; cases s <;> decide, by rw [hl]; cases s <;> decide +kernel⟩
  have ph : ∀ cf, Phases cx cf s.suite.P := by
    cases s; exacts [phases_P192T e, phases_V192 e, phases_V192T e, phases_B192 e]
  ⟨by cases s <;> decide +kernel, by cases s <;> decide +kernel, ok, (s.front e).1, (s.front e).2,
    fun k col => Links.within _ (ok k col) (ph _)⟩

end Sylvanite.Impl
