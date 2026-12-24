import SeedEngine.Proof.LinkTreeList
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The tree of the link: the premises can be met, and no claim can be dropped

The field with `2²⁵⁶` elements meets the premises of both claims on a step, and one step reaches the bound. With all own claims
in place, a dealer passes from a false first claim with chance at most `2 / |K|` for each part. Each control drops one rule, and
a dealer whose parts read earlier coins only then passes on all coins. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Stage Proof Proof.LinkTree
open scoped ENNReal

/-- The field of the tree. -/
abbrev TreeField := GaloisField 2 256

instance treeFintype : Fintype TreeField := Fintype.ofFinite _

theorem card_treeField : Fintype.card TreeField = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)

/-- If all leaves are one, each true value is one. -/
theorem truth_ones {K : Type} [CommRing K] [CharP K 2] (t : Stage K) (d : ℕ) : t.truth (fun _ => 1) d = 1 := by
  have b : ∀ h, below (fun _ => (1 : K)) h = fun _ => 1 := fun h => funext fun x => by simp [below_eq_prod]
  simp [truth, child, b, LinkTree.extend_const]

/-- **An honest list.** For any leaves, depth and coins in the field with `2²⁵⁶` elements, the honest list passes, and each of
its states meets the premises of the claim on honest dealers. From depth 2 on, steps of both kinds occur. -/
theorem tree_honest (V : List Bool → TreeField) (d : ℕ) (z : ℕ → TreeField) :
    let t := after (∏ x : List.Vector Bool d, V x.toList) (honest V d z) z
    Accepts V d (∏ x : List.Vector Bool d, V x.toList) (honest V d z) z ∧
    (∀ i < parts d, (t i).u.length < d ∧ (t i).s.length ≤ (t i).u.length ∧ (t i).c = (t i).truth V d) ∧
    (2 ≤ d → 1 < parts d ∧ (t 0).Ends ∧ ¬ (t 1).Ends) :=
  ⟨accepts_honest V d z, fun i hi => ⟨after_lt _ _ _ hi, after_le _ _ _ i,
      true_from (n := 0) (truth_zero V d _).symm (fun _ _ _ => rfl) (Nat.zero_le i) hi.le⟩,
    fun h => ⟨lt_of_lt_of_le (by decide) (parts_mono h), le_rfl, fun e => by
      have := after_lengths (∏ x : List.Vector Bool d, V x.toList) (honest V d z) z (Nat.zero_le 1)
      exact absurd (this.1.ge.trans (le_trans e this.2.le)) (by decide)⟩⟩

/-- **The bound on a step is reached.** In the field with `2²⁵⁶` elements a false state and a part meet the premises, and the
coin makes the next value true with chance exactly `2 / 2²⁵⁶`. -/
theorem tree_step_tight : ∃ (V : List Bool → TreeField) (d : ℕ) (t : Stage TreeField) (p : TreeField × TreeField),
    t.u.length < d ∧ t.s.length ≤ t.u.length ∧ t.c ≠ t.truth V d ∧ (t.Ends → p.1 * p.2 = t.c) ∧
      mean (unif TreeField) (fun z => ind ((t.step p z).c = (t.step p z).truth V d)) = 2 / 2 ^ 256 := by
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset TreeField)) (t := univ)
    (card_le_two.trans_lt (by rw [card_univ, card_treeField]; norm_num))
  simp only [mem_insert, mem_singleton, not_or] at ha
  have e : ¬ (⟨[0], [], 1 + a + a ^ 2⟩ : Stage TreeField).Ends := by simp [Ends]
  refine ⟨fun _ => 1, 2, ⟨[0], [], 1 + a + a ^ 2⟩, (1, 1), by simp, by simp, fun h => ?_, fun h => absurd h e, ?_⟩
  · rw [truth_ones] at h
    have : a * (a - 1) = 0 := by linear_combination h - a * two (K := TreeField)
    exact (mul_eq_zero.1 this).elim ha.1 fun k => ha.2 (sub_eq_zero.1 k)
  · have r : ∀ z : TreeField, 1 + a + a ^ 2 + z + z ^ 2 = 1 ↔ z ∈ ({a, a + 1} : Finset TreeField) := fun z => by
      rw [mem_insert, mem_singleton, ← sub_eq_zero (a := z), ← sub_eq_zero (a := z), ← mul_eq_zero]
      constructor <;> intro h
      · linear_combination h - (a * z + z) * two (K := TreeField)
      · linear_combination h + (a * z + z) * two (K := TreeField)
    simp only [truth_ones, step_inside e, List.length_nil, List.getD_cons_zero, zero_mul, add_zero, mul_one, r, mean_unif,
      card_treeField, ind, sum_boole, filter_mem_eq_inter, univ_inter]
    rw [card_pair (by simp)]
    norm_num

/-- **All claims together.** In the field with `2²⁵⁶` elements, under fresh uniform coins, a dealer whose parts read earlier
coins only passes a tree of depth up to 26 from a false first claim with chance at most `702 / 2²⁵⁶`. -/
theorem tree_fresh {V : List Bool → TreeField} {d : ℕ} (hd : d ≤ 26) {c₀ : TreeField}
    (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList) {part : (ℕ → TreeField) → ℕ → TreeField × TreeField} (hp : Causal part) :
    mean (unif (Fin (parts d) → TreeField)) (fun v => ind (Accepts V d c₀ (part (coins v)) (coins v))) ≤ 702 / 2 ^ 256 := by
  refine (accepts_fresh h₀ hp).trans ?_
  have : (parts d : ℝ≥0∞) ≤ 351 := by exact_mod_cast (parts_mono hd).trans (by decide)
  rw [card_treeField, ← mul_div_assoc, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right ((mul_le_mul_left this _).trans (by norm_num)) _

section
variable {K : Type} [CommRing K]

/-- The states of a dealer that always inputs the pair `(c, 1)`. -/
def carry (c₀ : K) (z : ℕ → K) : ℕ → Stage K
  | 0 => ⟨[], [], c₀⟩
  | i + 1 => (carry c₀ z i).step ((carry c₀ z i).c, 1) (z i)

/-- The dealer that inputs `(c, 1)` before part `n` and honest parts from there on. -/
def lie (V : List Bool → K) (d : ℕ) (c₀ : K) (n : ℕ) (z : ℕ → K) (i : ℕ) : K × K :=
  if i < n then ((carry c₀ z i).c, 1) else honest V d z i

theorem carry_congr (c₀ : K) {z z' : ℕ → K} {i : ℕ} (h : ∀ j < i, z j = z' j) : carry c₀ z i = carry c₀ z' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [carry, carry, ih fun j hj => h j (by omega), h i (by omega)]

theorem causal_lie (V : List Bool → K) (d : ℕ) (c₀ : K) (n : ℕ) : Causal (lie V d c₀ n) := fun _ _ _ h => by
  rw [lie, lie, carry_congr c₀ h, honest_congr V d h]

theorem after_lie (V : List Bool → K) (d : ℕ) (c₀ : K) {n : ℕ} (z : ℕ → K) {i : ℕ} (h : i ≤ n) :
    after c₀ (lie V d c₀ n z) z i = carry c₀ z i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [after_succ, ih (by omega), carry, lie, if_pos (by omega)]

theorem claim_lie (V : List Bool → K) (d : ℕ) (c₀ : K) {n : ℕ} (z : ℕ → K) {i : ℕ} (h : i < n) :
    (lie V d c₀ n z i).1 * (lie V d c₀ n z i).2 = (after c₀ (lie V d c₀ n z) z i).c := by
  rw [after_lie V d c₀ z h.le, lie, if_pos h, mul_one]
end

/-- **No claim `A B = c` can be dropped.** For any leaves, any first claim, true or false, and any layer `k`, a dealer whose
parts read earlier coins only meets, on all coins, the last claim and the claims `A B = c` of all layers but `k`. -/
theorem tree_needs_product {K : Type} [CommRing K] [CharP K 2] (V : List Bool → K) (d : ℕ) (c₀ : K) (k : ℕ) (hk : k < d) :
    ∃ part : (ℕ → K) → ℕ → K × K, Causal part ∧ ∀ z,
      (∀ i < parts d, (after c₀ (part z) z i).Ends → (after c₀ (part z) z i).u.length ≠ k →
        (part z i).1 * (part z i).2 = (after c₀ (part z) z i).c) ∧
      (after c₀ (part z) z (parts d)).c = extend (after c₀ (part z) z (parts d)).u V := by
  refine ⟨lie V d c₀ (parts k + k), causal_lie V d c₀ _, fun z => ?_⟩
  have hn : parts k + k < parts d := by have := parts_mono (Nat.succ_le_of_lt hk); rw [parts_succ] at this; omega
  have l := after_lengths c₀ (lie V d c₀ (parts k + k) z) z (le_refl k)
  have ho : ∀ i, parts k + k ≤ i → lie V d c₀ (parts k + k) z i = honest V d z i := fun i h => if_neg (by omega)
  have tr : ∀ i, parts k + k < i → i ≤ parts d → (after c₀ (lie V d c₀ (parts k + k) z) z i).c =
      (after c₀ (lie V d c₀ (parts k + k) z) z i).truth V d := fun i h =>
    true_from (true_succ hn (ho _ le_rfl) (.inl (l.1.trans l.2.symm).le)) (fun j hj _ => ho j (by omega)) h
  refine ⟨fun i hi e ne => ?_, (tr _ hn le_rfl).trans (truth_last ..)⟩
  rcases lt_trichotomy i (parts k + k) with h | rfl | h
  · exact claim_lie V d c₀ z h
  · exact absurd l.1 ne
  · exact claim_of_true hi (ho i h.le) (tr i h hi.le) e

/-- **The last claim cannot be dropped.** For any first claim, true or false, a dealer whose parts read earlier coins only meets
all claims `A B = c` on all coins. -/
theorem tree_needs_last {K : Type} [CommRing K] (d : ℕ) (c₀ : K) :
    ∃ part : (ℕ → K) → ℕ → K × K, Causal part ∧ ∀ z, ∀ i < parts d, (after c₀ (part z) z i).Ends →
      (part z i).1 * (part z i).2 = (after c₀ (part z) z i).c :=
  ⟨lie 0 d c₀ (parts d), causal_lie 0 d c₀ _, fun z _ hi _ => claim_lie 0 d c₀ z hi⟩

/-- **The bound on a step needs `A B = c`.** Without this premise the bound fails in the field with `2²⁵⁶` elements. -/
theorem tree_step_needs_product : ¬ ∀ (V : List Bool → TreeField) (d : ℕ) (t : Stage TreeField) (p : TreeField × TreeField),
    t.u.length < d → t.s.length ≤ t.u.length → t.c ≠ t.truth V d →
      mean (unif TreeField) (fun z => ind ((t.step p z).c = (t.step p z).truth V d)) ≤ 2 / Fintype.card TreeField := fun h => by
  have e : (⟨[], [], 0⟩ : Stage TreeField).Ends := le_rfl
  have := h (fun _ => 1) 1 ⟨[], [], 0⟩ (1, 1) (by simp) (by simp) (by simp [truth_ones])
  simp only [truth_ones, step_ends e, CharTwo.add_self_eq_zero, mul_zero, add_zero, ind_true, mean_const, card_treeField] at this
  rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (ENNReal.natCast_ne_top _)), one_mul] at this
  exact absurd (show 2 ^ 256 ≤ 2 by exact_mod_cast this) (by norm_num)

/-- **A coin must follow its part.** Inside a layer, for each coin other than `u_i` and any value `c`, true or false, a part
that is fitted to this coin makes the next value true. -/
theorem tree_fitted {K : Type} [Field K] [CharP K 2] (V : List Bool → K) (d : ℕ) (t : Stage K) (e : ¬ t.Ends) (z : K)
    (hz : z ≠ t.u.getD t.s.length 0) : ∃ p : K × K, (t.step p z).c = (t.step p z).truth V d := by
  have n : t.u.getD t.s.length 0 + z ≠ 0 := fun h => hz (by linear_combination h - t.u.getD t.s.length 0 * two (K := K))
  obtain ⟨w, hw⟩ : ∃ w, ∀ p, (t.step p z).truth V d = w :=
    ⟨(t.step 0 z).truth V d, fun p => truth_congr (by simp only [step_inside e]) (by simp only [step_inside e])⟩
  refine ⟨((w - t.c) / (t.u.getD t.s.length 0 + z), 0), ?_⟩
  rw [hw, step_inside e]
  field_simp
  ring

end SeedEngine.Witness
