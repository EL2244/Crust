import Sylvanite.Proof.Math.Quantum.OneFine
import Sylvanite.Proof.Math.Leak.KeyRom
import Sylvanite.Proof.Math.Leak.KeyFail
import Sylvanite.Proof.Math.Quantum.KeyGenOmu
import Sylvanite.Proof.Math.Quantum.KeyHop
/-! The one-key core with leakage in the quantum random-oracle model. -/
open ENNReal
namespace Sylvanite.Leak
open Final Suite Seeding Scheme Quantum

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {L : N.Shows}
  {kept : Kept C N} {n : ℕ} {M : Reg Bytes}

theorem allFail_qmodel (M : Reg Bytes) {T₀ m a} (ha : (C.suite N).KeyRate T₀ a)
    (hm : m * (T.cpk + 1) ≤ T₀) :
    (T.qmodel M).run (allFail (T.qmodel M) m) true ≤ (1 - a + T.ε) ^ m := T.allFail_le_qrom M ha hm

/-- `Setting.q_one_closed` for the typed game. -/
theorem typed_q_closed (t₀) {A : OneAdv (T.qmodel M) ℕ} {qH qE qV n : ℕ} (h : A.Bounded qH qE qV)
    (hk : P.keyTries = 256) (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) (hc : T.cv + 1 ≤ 2 ^ 9)
    (hn : qH + 2 ^ 9 * qE + 260 ≤ n) :
    (T.qforger t₀ A).Bounded (qH + 2 ^ 9 * qE + 5) qE qV ∧ ∀ x,
      (C.suite N).omuAdv (T.qforger t₀ A).den ≤ x ^ 2 →
      (T.qmodel M).run (typedOmu (cache T.W t₀ A)) true ≤ (x + n / 2 ^ num(digestBits / 2 - 11) + 1 / 2 ^ 116) ^ 2 := by
  have a := (rt_mono (congrArg (· true) (typedOmu_apart ..)).le).trans (typedOmu_amp T.faithful
    (TypedForger.apart_bounded T.β (cache_bounded (W := T.W) T.costCl t₀ h)))
  have := Nat.mul_le_mul_right qE hc
  refine ⟨(T.q_one_closed t₀ h hk hε hc hn).1, fun x hx => le_sq_of_rt_le (a.trans ?_)⟩
  have e : (P.keyTries : ℝ≥0∞) * T.ε = (1 / 2 ^ 116) ^ 2 := by
    rw [hk, hε, one_div, ← ENNReal.inv_pow, ← pow_mul,
      show (2 : ℝ≥0∞) ^ 256 = 2 ^ 24 * 2 ^ (116 * 2) by rw [← pow_add],
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← mul_assoc,
      show ((256 : ℕ) : ℝ≥0∞) * (2 ^ 16 : ℕ) = 2 ^ 24 by norm_num,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  refine (add_le_add (rt_add_le _ _) (qKeyErr_le hk (n := n) (by omega))).trans ?_
  refine (add_le_add (add_le_add ((rt_mono hx).trans (rt_of_sq _).le)
    ((congrArg rt e).trans (rt_of_sq _)).le) le_rfl).trans (le_of_eq (by ring))

theorem div_pow_le {a b i j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ i) :
    (a : ℝ≥0∞) / 2 ^ i ≤ b / 2 ^ j := by
  rw [ENNReal.div_le_iff (by simp) (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem one_div_pow_le {b i j : ℕ} (h : 2 ^ j ≤ b * 2 ^ i) : (1 : ℝ≥0∞) / 2 ^ i ≤ b / 2 ^ j :=
  Nat.cast_one (R := ℝ≥0∞) ▸ div_pow_le (a := 1) (by omega)

/-! ### When an attempt succeeds with probability above one half -/

theorem one_q_add (h : KeyShows L kept n) (hk : P.keyTries = 256)
    (hf : (T.qmodel M).run (allFail (T.qmodel M) P.keyTries) true ≤ (1 / 2) ^ 256) (t₀)
    {A : OneAdv (T.qmodel M) Shown} {qH q qE qV U : ℕ} (hA : A.Bounded qH qE qV)
    (hb : (redKey L T.W kept A).Bounded q qE qV) (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹)
    (hc : T.cv + 1 ≤ 2 ^ 9) (hq : qH + 256 ≤ U) (hn : q + 2 ^ 9 * qE + 260 ≤ U) (hU : 2 ^ 41 ≤ U)
    {Y z : ℝ≥0∞} (hx : (C.suite N).omuAdv (T.qforger t₀ (redKey L T.W kept A)).den ≤ (rt Y + z) ^ 2) :
    (typed T.W (parties L T.W) T.Good).fresh.omuAdv (one A) ≤
      (rt (Y + 5 * (U / 2 ^ num(digestBits / 2 - 11))) + z + U / 2 ^ num(digestBits / 2 - 11) + 1 / 2 ^ 116) ^ 2 := by
  refine (one_le_fail h T.W_ok T.ctFirst T.pk_inj (T.qpointwise M)
    (ε := fun q => 2 * (C.seeding N).qKeyErr 0 q) (fun K _ h => keyTapes_qromT T.β M K h) t₀
    fun k => (hA k).1).trans ?_
  have a : ((1 : ℝ≥0∞) / 2) ^ 256 ≤ U / 2 ^ num(digestBits / 2 - 11) := by
    rw [one_div, ← ENNReal.inv_pow, ← one_div]; exact one_div_pow_le (by omega)
  grw [(typed_q_closed T t₀ hb hk hε hc hn).2 _ hx, hf, a, qKeyErr_le hk hq]
  rw [add_assoc (rt _), add_assoc (rt _), add_assoc (rt _), add_assoc (rt _)]
  generalize z + (U : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 11) + 1 / 2 ^ 116 = w
  rw [add_sq, add_sq, rt_sq, rt_sq]
  calc _ = Y + 5 * (U / 2 ^ num(digestBits / 2 - 11)) + 2 * rt Y * w + w ^ 2 := by ring
    _ ≤ _ := by gcongr; exact rt_mono le_self_add

open Sylvanite.Comp in
theorem redKey_hot (h : L.Ok) {c : (C.suite N).cl.Q → ℕ} (hk : ∀ pk π p, (kept pk π p).Cost (heat c) 0)
    {M : Model (TQ C N) (TR C N)} (W) {A : OneAdv M Shown} {e H} (hA : A.Hot (heatT c) e H) :
    (redKey L W kept A).Hot (heatT c) e H := fun k => by
  have q {α} {p : (C.suite N).M α} (h : p.Cost (heat c) 0) : (up p : M.Adv One
      (fun q => q.srv.Ans ℕ) α).Cost (wt M (heatT c) fun q => e * q.wEval) 0 :=
    wt_hon (Cost.liftR (heat_lift h))
  unfold redKey told
  split
  swap; · exact .pure ..
  refine Cost.bind0 (q ((cost_own h heat_attempt hk ..).mono (by simp))) fun g =>
    Cost.bind0 (q ((heat_hash _).map _)) fun ld => Cost.map ?_ _
  rw [Model.wrap_eq]
  refine Cost.sim ?_ (hA _) _
  rintro (x | x) s
  · exact Cost.map (Cost.ask ..) _
  · refine calls_cost (c := 0) (v := fun q => e * q.wEval) g ld _ (fun t x y b => q ?_) (by simp) x s
    unfold checkShown; split
    exacts [(heat_hash _).map _, .pure ..]

end Sylvanite.Leak
