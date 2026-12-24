import MoulinMajority.Model.Task
import MoulinMajority.Adaptive.Static.Model.Task
/-! # The searches for the dither of one rounding party succeed

Three searches find the sampler of one rounding party, over the number of weights among 1 to 20, over bit lengths below 64 and over
factors up to 1,024. Wider searches return the same sampler with the dithers of both parameter sets and with each f. -/
open Moulin MoulinMajority.Check
namespace MoulinMajority
/-- The sum of the squared weights of a sampler. -/
def squaredWeights (d : ℕ × ℕ) : ℕ := ((Sampler.weights d.1 d.2).map (· ^ 2)).sum
/-- `narrowChain` with the ranges of its three searches as arguments. -/
def narrowUnder (N B A f : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  let share := ceilDiv (squaredWeights d) (f + 1)
  let n := ((List.range' 1 N).filter fun k => squaredWeights (k, 0) ≤ share).getLastD 0
  let rest := share - squaredWeights (n, 0); let e := ((List.range B).find? fun b => rest ≤ (2 ^ b - 1) ^ 2).getD 0 - 10
  (n, ((List.range A).find? fun a => rest ≤ (a * 2 ^ e) ^ 2).getD 0 * 2 ^ e)

/-- A search that succeeds below n finds the same number in each longer range, and the number passes the test. -/
theorem find_wider {p : ℕ → Bool} {n m : ℕ} (hm : m < n) (h : p m) (k : ℕ) :
    (List.range (n + k)).find? p = (List.range n).find? p ∧ p (((List.range n).find? p).getD 0) := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨m, List.mem_range.2 hm, h⟩)
  exact ⟨by rw [List.range_add, List.find?_append, e, Option.some_or], by rw [e]; exact List.find?_some e⟩
theorem squaredWeights_le (n k : ℕ) : squaredWeights (n, 0) ≤ squaredWeights (n + k, 0) := by
  simp only [squaredWeights, Sampler.weights, if_true, List.append_nil]
  rw [← List.range'_append_1, List.map_append, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _
theorem narrowUnder_same (a b c f : ℕ) (d : ℕ × ℕ) (h : squaredWeights d < squaredWeights (21, 0)) :
    narrowUnder (20 + a) (64 + b) (1025 + c) f d = narrowUnder 20 64 1025 f d := by
  have hs : ceilDiv (squaredWeights d) (f + 1) ≤ squaredWeights d := by
    unfold ceilDiv
    rcases squaredWeights d with _ | n
    · simp
    · exact Nat.div_le_of_le_mul (by rw [show n + 1 + (f + 1) - 1 = n + 1 + f by omega]; nlinarith)
  have top : squaredWeights (21, 0) ≤ (2 ^ 63 - 1) ^ 2 := by decide +kernel
  unfold narrowUnder
  generalize ceilDiv (squaredWeights d) (f + 1) = share at hs
  have e : ((List.range' 1 (20 + a)).filter fun k => squaredWeights (k, 0) ≤ share) =
      (List.range' 1 20).filter fun k => squaredWeights (k, 0) ≤ share := by
    rw [← List.range'_append_1, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (List.mem_range'_1.1 hk).1
    have := squaredWeights_le 21 j
    simp only [decide_eq_true_eq]
    show ¬ squaredWeights (21 + j, 0) ≤ share
    omega
  simp only [e]
  generalize ((List.range' 1 20).filter fun k => squaredWeights (k, 0) ≤ share).getLastD 0 = n
  have hr : share - squaredWeights (n, 0) ≤ (2 ^ 63 - 1) ^ 2 := by omega
  generalize share - squaredWeights (n, 0) = rest at hr
  obtain ⟨e₁, p₁⟩ := find_wider (p := fun b => rest ≤ (2 ^ b - 1) ^ 2) (n := 64) (m := 63) (by norm_num) (decide_eq_true hr) b
  rw [e₁]
  generalize ((List.range 64).find? fun b => rest ≤ (2 ^ b - 1) ^ 2).getD 0 = g at p₁
  have le : 2 ^ g - 1 ≤ 1024 * 2 ^ (g - 10) :=
    (Nat.sub_le _ _).trans (by rw [show 1024 = 2 ^ 10 by norm_num, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [(find_wider (p := fun a => rest ≤ (a * 2 ^ (g - 10)) ^ 2) (n := 1025) (m := 1024) (by norm_num)
    (decide_eq_true ((of_decide_eq_true p₁).trans (Nat.pow_le_pow_left le 2))) c).1]
theorem rows_narrow (c : Proof.Class) : ∀ d ∈ [c.row.d1, c.row.d2], squaredWeights d < squaredWeights (21, 0) := by
  cases c <;> decide +kernel

/-- **Wider searches.** On both dithers of each parameter set, and for each f, wider searches give the same sampler. -/
theorem narrowChain_same (c : Proof.Class) (a b k f : ℕ) :
    ∀ d ∈ [c.row.d1, c.row.d2], narrowUnder (20 + a) (64 + b) (1025 + k) f d = narrowChain f d :=
  fun d h => narrowUnder_same a b k f d (rows_narrow c d h)
/-- The same in the model for adaptive corruption. -/
theorem Adaptive.narrowChain_same (c : Proof.Class) (a b k f : ℕ) :
    ∀ d ∈ [c.row.d1, c.row.d2], narrowUnder (20 + a) (64 + b) (1025 + k) f d = Adaptive.narrowChain f d :=
  fun d h => narrowUnder_same a b k f d (rows_narrow c d h)
end MoulinMajority
