import Aggregate.Decoder.Statement.Coordinates

/-! # The change of basis: proof -/

open Polynomial Finset

namespace Aggregate.Decode
open Aggregate.Iop Aggregate.Iop.RootSearch

variable {K : Type} [Field K]

theorem ofPath_nil : ofPath ([] : List K) = 0 := by simp [ofPath]
theorem ofPath_cons (a : K) (p : List K) : ofPath (a :: p) = C a + X * ofPath p := by
  simp only [ofPath, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, monomial_zero_left,
    mul_sum, X_mul_monomial, add_comm]

theorem length_sums (p : List K) : (sums p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [sums, ih]

theorem head_tail (s : List K) : ofPath s = C (s.headD 0) + X * ofPath s.tail := by
  cases s with
  | nil => simp [ofPath_nil]
  | cons a s => simp [ofPath_cons]

theorem sums_eq [CharP K 2] (p : List K) : ofPath p = C ((sums p).headD 0) + (X + 1) * ofPath (sums p).tail := by
  induction p with
  | nil => simp [sums, ofPath_nil]
  | cons a p ih =>
    have two : (2 : K[X]) = 0 := CharTwo.two_eq_zero
    simp only [sums, List.headD_cons, List.tail_cons, ofPath_cons, map_add]
    rw [ih, head_tail (sums p)]
    linear_combination (-C ((sums p).headD 0)) * two

theorem halves_eq [CharP K 2] (n : ℕ) (p : List K) (h : p.length ≤ n) :
    ofPath p = (ofPath (halves n p).1).comp (X ^ 2 + X) + X * (ofPath (halves n p).2).comp (X ^ 2 + X) ∧
      2 * (halves n p).1.length ≤ p.length + 1 ∧ 2 * (halves n p).2.length ≤ p.length + 1 := by
  induction n generalizing p with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h); simp [halves, ofPath_nil]
  | succ n ih =>
    cases p with
    | nil => simp [halves, ofPath_nil]
    | cons a p =>
      have hl : (sums p).tail.length = p.length - 1 := by rw [List.length_tail, length_sums]
      obtain ⟨e, l1, l2⟩ := ih (sums p).tail (by simp at h; omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [halves, ofPath_cons, add_comp, mul_comp, C_comp, X_comp]
        rw [sums_eq p, e]
        ring
      all_goals
        simp only [halves, List.length_cons]
        cases p with
        | nil => cases n <;> simp [sums, halves]
        | cons b p => simp only [List.length_cons] at hl ⊢; omega

theorem sbP_succ (b : ℕ) : sbP K (b + 1) = (sbP K b).comp (X ^ 2 + X) := by
  induction b with
  | zero => simp [sbP]
  | succ b ih =>
    show sbP K (b + 1) ^ 2 + sbP K (b + 1) = (sbP K b ^ 2 + sbP K b).comp _
    rw [add_comp, pow_comp, ← ih]

theorem basP_even (j : ℕ) : basP K (2 * j) = (basP K j).comp (X ^ 2 + X) := by
  rw [basP, basP, Nat.bitIndices_two_mul, List.map_map, list_prod_comp, List.map_map]
  exact congrArg _ (List.map_congr_left fun b _ => sbP_succ b)
theorem basP_odd (j : ℕ) : basP K (2 * j + 1) = X * (basP K j).comp (X ^ 2 + X) := by
  rw [← basP_even, basP, basP, Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul, List.map_cons, List.prod_cons]
  rfl

theorem coord_comp (j : ℕ) (p : K[X]) :
    (coord (2 * j) (p.comp (X ^ 2 + X)) = coord j p ∧ coord (2 * j + 1) (p.comp (X ^ 2 + X)) = 0) ∧
      coord (2 * j) (X * p.comp (X ^ 2 + X)) = 0 ∧ coord (2 * j + 1) (X * p.comp (X ^ 2 + X)) = coord j p := by
  have hp : p ∈ Submodule.span K (Set.range ((basSeq K).basis OpBasis.basSeq_unit)) := by
    rw [Module.Basis.span_eq]; trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [OpBasis.basis_apply, ← basP_odd, ← basP_even]
    simp only [coord_basP]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega
  | zero => simp
  | add x y _ _ hx hy => simp [add_comp, mul_add, hx, hy]
  | smul a x _ hx => simp [smul_comp, hx]

theorem length_coords (n : ℕ) (p : List K) : (coords n p).length = 2 ^ n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [coords, List.length_flatMap, ih, pow_succ]

theorem getD_pairs (l : List (K × K)) (j : ℕ) :
    (l.flatMap fun c => [c.1, c.2]).getD (2 * j) 0 = (l.getD j (0, 0)).1 ∧
      (l.flatMap fun c => [c.1, c.2]).getD (2 * j + 1) 0 = (l.getD j (0, 0)).2 := by
  induction l generalizing j with
  | nil => simp
  | cons c l ih =>
    cases j with
    | zero => simp
    | succ j => simpa [mul_add] using ih j

theorem getD_zip {u v : List K} (h : u.length = v.length) (j : ℕ) :
    (u.zip v).getD j (0, 0) = (u.getD j 0, v.getD j 0) := by
  induction u generalizing v j with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v => cases j with
      | zero => simp
      | succ j => simpa using ih (by simpa using h) j

theorem coords_eq : CoordsStmt := by
  intro K _ _ n
  induction n with
  | zero =>
    intro p hp j
    have e : ofPath p = C (p.headD 0) * basP K 0 := by
      rcases p with _ | ⟨a, _ | _⟩
      · simp [ofPath_nil]
      · simp [ofPath_cons, ofPath_nil, basP]
      · simp at hp
    rw [e, OpBasis.coord_C_mul, coord_basP]
    cases j <;> simp [coords]
  | succ n ih =>
    intro p hp j
    obtain ⟨e, l1, l2⟩ := halves_eq p.length p le_rfl
    rw [pow_succ] at hp
    have z := getD_zip ((length_coords n (halves p.length p).1).trans (length_coords n (halves p.length p).2).symm)
    rw [e, map_add]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [coords, (getD_pairs _ i).1, z, (coord_comp i _).1.1, (coord_comp i _).2.1, add_zero, ih _ (by omega)]
    · rw [coords, (getD_pairs _ i).2, z, (coord_comp i _).1.2, (coord_comp i _).2.2, zero_add, ih (halves p.length p).2 (by omega)]

end Aggregate.Decode
