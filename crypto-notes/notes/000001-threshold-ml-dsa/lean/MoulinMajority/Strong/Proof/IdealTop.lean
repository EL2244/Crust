import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.Top
import MoulinMajority.Strong.Proof.Hidden
import MoulinMajority.Strong.Proof.Ends
import MoulinMajority.Strong.Ideal.Statement
import MoulinMajority.Proof.Forms
/-! # The bound at the ideal signer, for classical and quantum callers -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Finset MoulinMajority.Reduction Real
open Moulin.Proof.Box (Caps)
open Moulin.Proof.Chain (eCell)
open Common.Hop (tools)
open IdealSigner (Call)
set_option exponentiation.threshold 6000

theorem cell_le {ε : ℝ} (h : ε ∈ [eCell, 2 * eCell]) {n m : ℕ} (hn : n ≤ 2 ^ 265) (hm : m ≤ 2 ^ 64) :
    0 ≤ (n : ℝ) * m * ε ∧ (n : ℝ) * m * ε ≤ 1 / 2 ^ 4996 := by
  have a : (n : ℝ) ≤ 2 ^ 265 := by exact_mod_cast hn
  have b : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hm
  have c : 0 ≤ ε ∧ ε ≤ 2 / 2 ^ 5360 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, eCell] at h
    rcases h with rfl | rfl <;> norm_num
  exact ⟨mul_nonneg (by positivity) c.1, (mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c.2 c.1 (by positivity)).trans (by norm_num)⟩
/-- The condition of the bound on the gains, for classical and for quantum callers. -/
theorem fresh_counted {n j m : ℕ} {ε : ℝ} (hn : n ≤ 2 ^ 262) (hj : j ≤ 2 ^ 262) (hm : m ≤ 2 ^ 64) (h : ε ∈ [eCell, 2 * eCell]) :
    let E := (Gains.counted n).freshE 1 j m ε; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ (Gains.counted n).freshX 1 j m ε ≤ √E := by
  have := cell_le h (n := 1 * n + j) (by omega) hm
  push_cast at this
  exact ⟨by simpa [Gains.counted] using this.1, by simpa [Gains.counted] using this.2, sqrt_nonneg _⟩
theorem fresh_quantum {n d h j m : ℕ} {ε : ℝ} (hn : n + d + h ≤ 2 ^ 262) (hj : j ≤ 2 ^ 262) (hm : m ≤ 2 ^ 64) (hε : ε ∈ [eCell, 2 * eCell]) :
    let E := (Gains.quantum n d h).freshE 1 j m ε; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ (Gains.quantum n d h).freshX 1 j m ε ≤ √E := by
  have := cell_le hε (n := 1 * n + (j + 1 * h)) (by omega) hm
  push_cast at this
  exact ⟨by simpa [Gains.quantum] using this.1, by simpa [Gains.quantum] using this.2, le_rfl⟩
/-- The bound with no step left as a hypothesis. -/
theorem ideal_bound (C : Caps) (hh : C.resharings = 0) (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 64) (B : Caller) (v : Gains) (M : ℕ)
    (hv : v.Bounds Call.isOra B) (hM : Common.Sends Call.isOra B M) {r e : ℝ} (r0 : 0 ≤ r) (hr : r ≤ 1.001)
    (he : ∀ j ≤ 9 * 2 ^ 64 * (M + 8), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 9 * 2 ^ 64 * (M + 12), ∀ ε ∈ [eCell, 2 * eCell], let E := v.freshE 1 j C.opens ε
      0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j C.opens ε ≤ √E) : r * (idealGame C).chance B ≤ Ideal.bound C B e := by
  refine (ideal_le C Spare.spares Spare.rate Spare.ends hh hb ho B v M hv hM r0 hr he small).trans_eq (sum_congr rfl fun κ _ => ?_)
  exact congrArg (fun x => keyLoss (x + e) _) (Forms.nma_eq _)
theorem ideal_classical : Ideal.Classical := fun C B n M ⟨hh, hb, ho, hM⟩ hn hB hS => by
  refine (one_mul _).ge.trans (ideal_bound C hh hb ho B _ M ((tools.meets ..).1 B n hB) hS zero_le_one (by norm_num) (fun j hj => ?_)
    fun j hj ε h => fresh_counted (by omega) (by omega) ho h)
  have : (j : ℝ) ≤ 2 ^ 68 * (M + 8) := by exact_mod_cast (show j ≤ 2 ^ 68 * (M + 8) by omega)
  refine max_le (by positivity) ?_
  simp only [Gains.counted, Nat.cast_one, one_mul, mul_one_div]
  gcongr
theorem ideal_quantum : Ideal.Quantum := fun C B n d h M ⟨hh, hb, ho, hM⟩ hn hB hS => by
  refine (one_mul _).ge.trans (ideal_bound C hh hb ho _ _ M ((tools.meets ..).2 B n d h hB) hS zero_le_one (by norm_num) (fun j hj => ?_)
    fun j hj ε h => fresh_quantum (by omega) (by omega) ho h)
  replace hj : j ≤ 2 ^ 68 * (M + 8) := by omega
  refine max_le (sq_nonneg _) ?_
  simp only [Gains.quantum]
  gcongr
end MoulinMajority.Strong
