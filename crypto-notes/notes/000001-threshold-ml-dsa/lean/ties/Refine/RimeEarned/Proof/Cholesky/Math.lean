import Refine.RimeEarned.Proof.Base
/-! # The certified factor on integers -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Chol
/-- One entry of a row, and the row so far. -/
def entryStep (A : ℕ → ℕ → ℤ) (L : List (List ℤ)) (x : List ℤ) (j : ℕ) : Option (List ℤ) :=
  let v := (A L.length j - ∑ l ∈ range j, x[l]! * (L[j]!)[l]!).tdiv (L[j]!)[j]!
  if |v| ≤ 2 ^ 30 ∧ squares (x ++ [v]) ≤ 2 ^ 60 then some (x ++ [v]) else none
def rowTo (A : ℕ → ℕ → ℤ) (L : List (List ℤ)) (j : ℕ) : Option (List ℤ) := (List.range j).foldlM (entryStep A L) []
def rowsTo (A : ℕ → ℕ → ℤ) (i : ℕ) : Option (List (List ℤ)) :=
  (List.range i).foldlM (fun L _ => (nextRow A L).map (L ++ [·])) []
theorem nextRow_eq (A L) : nextRow A L = (rowTo A L L.length).bind fun x =>
    if A L.length L.length - squares x < 2 ^ 40 then none else some (x ++ [(A L.length L.length - squares x).sqrt]) := rfl
theorem factor_eq (A n) : factor A n = (rowsTo A n).map fun L => (List.range n).map fun i => (L[i]!)[i]!.toNat := by
  unfold factor rowsTo; cases List.foldlM (m := Option) _ _ _ <;> rfl
theorem rowTo_succ (A L j) : rowTo A L (j + 1) = (rowTo A L j).bind (entryStep A L · j) := by
  simp [rowTo, List.range_succ, List.foldlM_append]
theorem rowsTo_succ (A i) : rowsTo A (i + 1) = (rowsTo A i).bind fun L => (nextRow A L).map (L ++ [·]) := by
  simp [rowsTo, List.range_succ, List.foldlM_append]
theorem rowTo_none {A L j k} (h : rowTo A L j = none) (hk : j ≤ k) : rowTo A L k = none := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [rowTo_succ, ih]; rfl
theorem rowsTo_none {A j k} (h : rowsTo A j = none) (hk : j ≤ k) : rowsTo A k = none := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [rowsTo_succ, ih]; rfl
theorem squares_append (x : List ℤ) (v : ℤ) : squares (x ++ [v]) = squares x + v ^ 2 := by simp [squares]
theorem squares_nonneg (x : List ℤ) : 0 ≤ squares x := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; positivity)
theorem squares_eq (x : List ℤ) : squares x = ∑ l ∈ range x.length, x[l]! ^ 2 := by
  induction x using List.reverseRecOn with
  | nil => simp [squares]
  | append_singleton x v ih =>
    rw [squares_append, List.length_append, List.length_singleton, sum_range_succ, ih]
    congr 1
    · exact sum_congr rfl fun l hl => by rw [mem_range] at hl; simp [List.getElem?_append_left hl]
    · simp
theorem rowTo_facts {A L j x} (h : rowTo A L j = some x) : x.length = j ∧ squares x ≤ 2 ^ 60 := by
  induction j generalizing x with
  | zero => cases h; simp [squares]
  | succ j ih =>
    rw [rowTo_succ] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    unfold entryStep at h
    dsimp only at h
    split at h
    · next c => cases h; exact ⟨by simp [(ih hy).1], c.2⟩
    · cases h
/-- Each row has its length, squares below the diagonal that sum to at most 2^60, and a diagonal entry from 2^20 to 2^30. -/
def Triangle (L : List (List ℤ)) : Prop := ∀ j < L.length, (L[j]!).length = j + 1 ∧ ∑ l ∈ range j, (L[j]!)[l]! ^ 2 ≤ 2 ^ 60 ∧
  2 ^ 20 ≤ (L[j]!)[j]! ∧ (L[j]!)[j]! ≤ 2 ^ 30
theorem sqrt_range {z : ℤ} (h0 : 2 ^ 40 ≤ z) (h1 : z ≤ 2 ^ 60) : 2 ^ 20 ≤ z.sqrt ∧ z.sqrt ≤ 2 ^ 30 := by
  unfold Int.sqrt
  have a : 2 ^ 20 ≤ z.toNat.sqrt := Nat.le_sqrt.2 (by omega)
  have b : z.toNat.sqrt < 2 ^ 30 + 1 := Nat.sqrt_lt.2 (by omega)
  omega
theorem nextRow_facts {A L x} (h : nextRow A L = some x) (hA : A L.length L.length ≤ 2 ^ 60) : x.length = L.length + 1 ∧
    ∑ l ∈ range L.length, x[l]! ^ 2 ≤ 2 ^ 60 ∧ 2 ^ 20 ≤ x[L.length]! ∧ x[L.length]! ≤ 2 ^ 30 := by
  rw [nextRow_eq] at h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := rowTo_facts hy
  split at h
  · cases h
  · next c =>
    cases h
    have := squares_nonneg y
    refine ⟨by simp [h1], ?_, by simpa [← h1] using sqrt_range (z := A y.length y.length - squares y) (by rw [h1]; omega) (by rw [h1]; omega)⟩
    rw [squares_eq, h1] at h2
    exact le_of_eq_of_le (sum_congr rfl fun l hl => by rw [mem_range, ← h1] at hl; simp [List.getElem?_append_left hl]) h2
theorem rowsTo_facts {A i L} (h : rowsTo A i = some L) (hA : ∀ j < i, A j j ≤ 2 ^ 60) : L.length = i ∧ Triangle L := by
  induction i generalizing L with
  | zero => cases h; exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | succ i ih =>
    rw [rowsTo_succ] at h
    obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := ih hM fun j hj => hA j (by omega)
    refine ⟨by simp [h1], fun j hj => ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · simpa [List.getElem?_append_left c] using h2 j c
    · simpa using nextRow_facts hx (hA _ (by omega))
theorem inner_le (k : ℕ) (f h : ℕ → ℤ) (hf : ∑ l ∈ range k, f l ^ 2 ≤ 2 ^ 60) (hh : ∑ l ∈ range k, h l ^ 2 ≤ 2 ^ 60) {j} (hj : j ≤ k) :
    |∑ l ∈ range j, f l * h l| ≤ 2 ^ 60 := by
  have a := sum_le_sum_of_subset_of_nonneg (range_mono hj) (f := fun l => f l ^ 2) fun _ _ _ => by positivity
  have b := sum_le_sum_of_subset_of_nonneg (range_mono hj) (f := fun l => h l ^ 2) fun _ _ _ => by positivity
  have c : 2 * ∑ l ∈ range j, |f l * h l| ≤ ∑ l ∈ range j, f l ^ 2 + ∑ l ∈ range j, h l ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun l _ => by rw [abs_mul, ← sq_abs (f l), ← sq_abs (h l)]; nlinarith [sq_nonneg (|f l| - |h l|)]
  have d := abs_sum_le_sum_abs (fun l => f l * h l) (range j)
  omega
theorem exact_word {z : ℤ} (h : |z| < 2 ^ 63) : z.bmod (2 ^ 64) = z := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wadd64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact exact_word h
theorem wmul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact exact_word h
theorem abs64_spec (x : I64) : core.num.I64.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold core.num.I64.unsigned_abs
  rw [spec_ok]
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)
end Chol
end Refine.RimeEarned
