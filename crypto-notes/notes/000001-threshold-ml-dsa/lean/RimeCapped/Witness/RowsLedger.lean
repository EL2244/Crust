import RimeCapped.Witness.Ledger
import RimeCapped.Witness.RowsAdmit
/-! # The ledger is needed at each of the eight rows -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row Relation Negacyclic

/-- **The ledger is needed at each row.** Without its test at Open and within both caps, the books answer Q times on one pair that the widest tests admit,
and the ledger then fails with no open slot. With the test the books keep it (BooksKeep). No caller is shown that steers the challenges of the game. -/
def RowsOverdrawn : Prop := ∀ r ∈ rows, let ρ := r.row (widest r)
  ρ.Ledgered ∧ ∃ I c, ρ.admits I c ∧ ∃ b : Books ρ, ReflTransGen Unledgered .empty b ∧ b.charged = .replicate ρ.Q (I, c) ∧ b.slots = ∅ ∧ ¬ b.Holds 0

set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
/-- The conjugate of flat in each of the five polynomials. -/
def along : Vec 5 ℤ := fun p => conj flat p.modNat
theorem elt_along (j : Fin 5) : elt along j = conj flat := funext fun k => by simp only [elt, along, modNat_pair]
theorem conj_sum : ∑ k, conj flat k ^ 2 = 49 := by decide +kernel
theorem energy_int (u : Vec 5 ℤ) (a : Fin 256 → ℤ) (h : ∀ j, elt u j = a) : energy (fun p => (u p : ℝ)) = 5 * ((∑ k, a k ^ 2 : ℤ) : ℝ) := by
  have e (j k) : u (finProdFinEquiv (j, k)) = a k := congrFun (h j) k
  rw [energy_pairs]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_sum, Int.cast_pow, Nat.cast_ofNat]
theorem energy_along : energy (fun p => (along p : ℝ)) = 245 := by rw [energy_int _ _ elt_along, conj_sum]; norm_num
theorem energy_scale_along : energy (scale flat fun p => (along p : ℝ)) = 14375 := by
  have a := auto_sums.2
  simp only [sq_abs] at a
  rw [← funext (cast_scale (F := ℝ) flat along), energy_int _ auto fun j => by rw [elt_scale_int, elt_along, flat_auto], a]; norm_num
theorem rows_over : ∀ r ∈ rows, r.m ≤ 256 ∧ 1 ≤ r.ns ∧ r.Q * r.K ≤ r.Qa ∧ r.B1 * 245 < r.Q * 14375 * 2 ^ 8 ∧ r.f1 < 2 ^ 10 ∧ 0 < r.b1 := by decide
theorem rows_ledgered : ∀ r ∈ rows, (r.row (widest r)).Ledgered := fun r hr => by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Ledgered]
theorem rowsOverdrawn : RowsOverdrawn := fun r hr => by
  have L := rows_ledgered r hr
  obtain ⟨m, ns, a, big, f, b⟩ := rows_over r hr
  refine ⟨L, first m, flat, rowsAdmit r hr m, overdrawn _ _ _ _ (fun p => (along p : ℝ)) flat_peak L ns a le_rfl ?_⟩
  rw [energy_along, energy_scale_along]
  have big : (r.B1 : ℝ) * 245 < r.Q * 14375 * 2 ^ 8 := by exact_mod_cast big
  have f : (r.f1 : ℝ) < 2 ^ 10 := by exact_mod_cast f
  have b : (r.b1 : ℝ) ≠ 0 := by exact_mod_cast b.ne'
  have u : 0 < (1 - (r.f1 : ℝ) / 2 ^ 10) ^ 2 := pow_pos (by linarith) 2
  show (1 - (r.f1 : ℝ) / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48 * (2 ^ 40 / r.b1) * 245 < r.Q * (1 - (r.f1 : ℝ) / 2 ^ 10) ^ 2 * 14375
  generalize (1 - (r.f1 : ℝ) / 2 ^ 10) ^ 2 = y at u ⊢
  rw [show y * r.b1 * r.B1 / 2 ^ 48 * (2 ^ 40 / r.b1) = y * r.B1 / 2 ^ 8 by field_simp]
  nlinarith [mul_lt_mul_of_pos_left big u]
end RimeCapped.Wit
