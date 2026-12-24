import Spec.Shrincs
import Proof.Shrincs.Moments
/-! A few-time key that is drawn `n` times covers at most `n^10 / 2^175` of all digests. -/
open Finset BigOperators Classical
namespace Upgrade.Shrincs
open ManyKeys

/-- The few-time key that a digest selects. -/
def sel (d : Digest) : Tree × Pair := (fin _ (digestTree d), fin _ (digestPair d))
/-- The secret that it opens in each group. -/
def pick (d : Digest) (j : Fin 10) : Fin 8192 := fin _ (base2b (d / 2 ^ 120) 136 13 j)
/-- The bits that are not read. -/
def rest (d : Digest) : Fin (2 ^ 10) × Fin (2 ^ 7) × Fin (2 ^ 64) := (fin _ (d / 2 ^ 116), fin _ (d / 2 ^ 73), fin _ d)

theorem glue {x y : ℕ} (a b : ℕ) (h : x / 2 ^ (a + b) = y / 2 ^ (a + b)) (k : x / 2 ^ a % 2 ^ b = y / 2 ^ a % 2 ^ b) :
    x / 2 ^ a = y / 2 ^ a := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
  rw [← Nat.div_add_mod (x / 2 ^ a) (2 ^ b), h, k, Nat.div_add_mod]

theorem parts_inj : Function.Injective fun d => (sel d, pick d, rest d) := by
  intro d d' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  have top : ∀ k ≤ 10, d.val / 2 ^ (256 - 13 * k) = d'.val / 2 ^ (256 - 13 * k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.div_eq_of_lt d.2, Nat.div_eq_of_lt d'.2]
    | succ k ih =>
      refine glue _ 13 (by rw [show 256 - 13 * (k + 1) + 13 = 256 - 13 * k by omega]; exact ih (by omega)) ?_
      have := congrArg Fin.val (congrFun b ⟨k, by omega⟩)
      simp only [pick, Fin.val_ofNat, base2b, Nat.div_div_eq_div_mul, ← pow_add] at this
      rw [show 120 + (136 - 13 * (k + 1)) = 256 - 13 * (k + 1) by omega] at this
      omega
  have a1 : digestTree d % 2 ^ 36 = digestTree d' % 2 ^ 36 := congrArg (·.1.val) a
  have a2 : digestPair d % 512 = digestPair d' % 512 := congrArg (·.2.val) a
  unfold digestTree digestPair at *
  have e1 := glue 116 10 (top 10 le_rfl) (congrArg (·.1.val) c)
  have e2 := glue 80 36 e1 (by omega)
  have e3 := glue 73 7 e2 (congrArg (·.2.1.val) c)
  have e4 := glue 64 9 e3 (by omega)
  exact Fin.ext (by simpa using glue 0 64 e4 (by simpa [rest] using congrArg (·.2.2.val) c))

theorem parts_bij : Function.Bijective fun d => (sel d, pick d, rest d) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨parts_inj, by simp⟩

theorem expect_parts (g : (Tree × Pair) × (Fin 10 → Fin 8192) → ℝ) : 𝔼 d, g (sel d, pick d) = 𝔼 x, g x := by
  rw [Fintype.expect_bijective _ parts_bij _ (fun x => g (x.1, x.2.1)) fun _ => rfl]
  simp only [← univ_product_univ, expect_product, Fintype.expect_const]

theorem sel_uniform (i) : 𝔼 d, (if sel d = i then 1 else 0 : ℝ) = (1 / 2 ^ 45 : ℚ) := by
  rw [expect_parts fun x => if x.1 = i then 1 else 0, expect_fst fun x => if x = i then 1 else 0,
    Fintype.expect_eq_sum_div_card]
  simp; norm_num

theorem expect_grid {T K : Type} [Fintype T] [Fintype K] [DecidableEq K] (s : T → K) (p : T → Fin 10 → Fin 8192) :
    ∑ i : K, 𝔼 y : Fin 10 → Fin 8192, ∏ j, ∑ t, (if s t = i then if y j = p t j then 1 else 0 else 0 : ℝ) =
      (∑ i, ((∑ t, if s t = i then 1 else 0 : ℕ) : ℝ) ^ 10) / 2 ^ 130 := by
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.piFinset_univ,
    ← prod_univ_sum (f := fun j y => ∑ t, if s t = i then if y = p t j then (1 : ℝ) else 0 else 0)]
  simp only [sum_comm (t := (univ : Finset T)), sum_ite_irrel, sum_ite_eq', mem_univ, ite_true]
  simp [-sum_boole]; norm_num

variable {n : ℕ} {tree} (D : (shrincs n tree).Draw)

theorem covered_picks {d} (h : Key.Covered D d) (j : Fin 10) : ∃ t, sel (D t).1 = sel d ∧ pick (D t).1 j = pick d j := by
  have := h.2 (.forsSk (sel d).1 (sel d).2 (fin _ (forsIndex d j))) (List.mem_flatMap.2 ⟨j, by simp, .head _⟩)
  rcases this with (k | ⟨t, k⟩) | k | k
  · exact (k.2 trivial).elim
  · simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range, reduceCtorEq, and_false, exists_false,
      or_false, Pos.forsSk.injEq] at k
    obtain ⟨j', hj, a, b, c⟩ := k
    refine ⟨t, Prod.ext a.symm b.symm, ?_⟩
    have := base2b_lt (d.val / 2 ^ 120) 136 13 j
    have := base2b_lt ((D t).1.val / 2 ^ 120) 136 13 j'
    simp only [Fin.ext_iff, Fin.val_ofNat, forsIndex, pick] at c ⊢
    obtain rfl : j' = j := by omega
    omega
  · cases k
  · cases k

theorem cover_le : 𝔼 d, (if Key.Covered D d then 1 else 0 : ℝ) ≤ (∑ i, (cnt (fun x => sel x.1) D i : ℝ) ^ 10) / 2 ^ 175 := by
  let g : (Tree × Pair) × (Fin 10 → Fin 8192) → ℝ := fun x =>
    ∏ j, ∑ t, if sel (D t).1 = x.1 then if x.2 j = pick (D t).1 j then 1 else 0 else 0
  refine (expect_le_expect (g := fun d => g (sel d, pick d)) fun d _ => ?_).trans (le_of_eq ?_)
  · split_ifs with h
    · refine one_le_prod₀ fun j _ => ?_
      obtain ⟨t, a, b⟩ := covered_picks D h j
      exact le_trans (by simp [a, b]) (single_le_sum (fun t _ => by positivity) (mem_univ t))
    · positivity
  · rw [expect_parts, ← univ_product_univ, expect_product, Fintype.expect_eq_sum_div_card]
    simp only [g]
    rw [expect_grid (fun t => sel (D t).1) fun t => pick (D t).1, div_div]
    refine congrArg₂ _ rfl ?_
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num

end Upgrade.Shrincs
