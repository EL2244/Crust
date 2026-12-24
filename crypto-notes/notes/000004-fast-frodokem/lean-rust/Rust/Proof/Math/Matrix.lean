import Rust.Proof.Math.Bits
import Rust.Proof.Math.Sums

/-! The lemmas of the Verus module frodo::math::matrix. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem matrix_lemma_dimensions (set : ParamSet) :
    (
    let p : Params := params set
    p.n_hat = 8 ∧ p.n * p.n_hat = 8 * p.n ∧ p.n_hat * p.n = 8 * p.n ∧ p.n * 8 = 8 * p.n ∧ p.n_hat * p.n_hat = 64 ∧ 2 * p.n_hat * p.n = 16 * p.n ∧ 2 * p.n * p.n_hat = 16 * p.n ∧ 16 * p.n_hat * p.n = 128 * p.n ∧ 32 * p.n * p.n_hat = 256 * p.n) := by
  let n : Nat := (params set).n
  let h : Nat := (params set).n_hat
  have h1 : (n * h = 8 * n ∧ h * n = 8 * n ∧ h * h = 64 ∧ 2 * h * n = 16 * n ∧ 2 * n * h = 16 * n ∧ 16 * h * n = 128 * n ∧ 32 * n * h = 256 * n) := by
    have h2 : h = 8 := by simp only [h, params, column]; split <;> rfl
    grind
  have h2 : h = 8 := by simp only [h, params, column]; split <;> rfl
  grind

theorem lemma_matrix_eq (a b : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : shaped a n1 n2)
    (h2 : shaped b n1 n2)
    (h3 : ∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index a i) j = Seq.index (Seq.index b i) j) :
    a = b := by
  have h5 : ∀ (i : Int), 0 ≤ i ∧ i < (n1 : Int) → Seq.index a i = Seq.index b i := by
    intro i h4
    have h6 : Seq.index a i = Seq.index b i := by (apply Seq.ext <;> grind [vd])
    assumption
  have h7 : a = b := by (apply Seq.ext <;> grind [vd])
  assumption

theorem lemma_transpose (c : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : 0 < n1)
    (h2 : shaped c n1 n2) :
    shaped (transpose c) n2 n1 ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n2 : Int) ∧ 0 ≤ j ∧ j < (n1 : Int) → Seq.index (Seq.index (transpose c) i) j = Seq.index (Seq.index c j) i) := by
  refine ⟨?_, ?_⟩
  · grind [vd, transpose]
  · grind [vd, transpose]

theorem lemma_mat_add (p : Params) (x y : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : 0 < n1)
    (h2 : shaped x n1 n2) :
    shaped (mat_add p x y) n1 n2 ∧
    shaped (mat_sub p x y) n1 n2 ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (mat_add p x y) i) j = mod (Seq.index (Seq.index x i) j + Seq.index (Seq.index y i) j) (q p)) ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (mat_sub p x y) i) j = mod (Seq.index (Seq.index x i) j - Seq.index (Seq.index y i) j) (q p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind [vd, mat_add, mat_sub]
  · grind [vd, mat_add, mat_sub]
  · grind [vd, mat_add, mat_sub]
  · grind [vd, mat_add, mat_sub]

theorem lemma_mat_mul (p : Params) (x y : Seq (Seq Int)) (n1 n n2 : Nat)
    (h1 : 0 < n1)
    (h2 : 0 < n)
    (h3 : shaped x n1 n)
    (h4 : shaped y n n2) :
    shaped (mat_mul p x y) n1 n2 ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (mat_mul p x y) i) j = mod (dot n (row_of x i) (column_of y j)) (q p)) := by
  have h6 : ∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (mat_mul p x y) i) j = mod (dot n (row_of x i) (column_of y j)) (q p) := by
    intro i j h5
    let r : Int → Int := row_of x i
    let c : Int → Int := column_of y j
    have h7 := lemma_sum_ext n (fun (k : Int) => Seq.index (Seq.index x i) k * Seq.index (Seq.index y k) j) (fun (k : Int) => r k * c k) (by grind [vd, mat_mul])
    grind [vd, mat_mul]
  refine ⟨?_, ?_⟩
  · grind [vd, mat_mul]
  · assumption

theorem lemma_mul_entry (p : Params) (x y : Seq (Seq Int)) (n1 n n2 : Nat) (i j : Int) (f g : Int → Int)
    (h1 : 0 < q p)
    (h2 : 0 < n)
    (h3 : shaped x n1 n)
    (h4 : shaped y n n2)
    (h5 : 0 ≤ i ∧ i < (n1 : Int))
    (h6 : 0 ≤ j ∧ j < (n2 : Int))
    (h7 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (Seq.index (Seq.index x i) k) (q p) = mod (f k) (q p))
    (h8 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (Seq.index (Seq.index y k) j) (q p) = mod (g k) (q p)) :
    Seq.index (Seq.index (mat_mul p x y) i) j = mod (dot n f g) (q p) := by
  have h9 := lemma_mat_mul p x y n1 n n2 (by omega) (by assumption) (by assumption) (by assumption)
  have h10 := lemma_dot_cong n f (row_of x i) g (column_of y j) (q p) (by assumption) (by grind [vd]) (by grind [vd])
  grind

theorem lemma_sample_bound (p : Params) (r : Seq Int) :
    (0 - (p.d : Int) ≤ sample p r ∧ sample p r ≤ (p.d : Int)) := by
  let t : Int := sum 15 (fun (k : Int) => Seq.index r (k + 1) * (pow2 (asNat k) : Int))
  have h1 := lemma_sum_count p.d (fun (i : Int) => if t > Seq.index p.t_x i then 1 else 0) (by omega)
  grind [vd]

theorem lemma_sample_matrix (p : Params) (r : Seq (Seq Int)) (n1 n2 : Nat) :
    shaped (sample_matrix p r n1 n2) n1 n2 ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (sample_matrix p r n1 n2) i) j = sample p (Seq.index r (i * (n2 : Int) + j))) ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → 0 - (p.d : Int) ≤ Seq.index (Seq.index (sample_matrix p r n1 n2) i) j ∧ Seq.index (Seq.index (sample_matrix p r n1 n2) i) j ≤ (p.d : Int)) := by
  have h2 : ∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → 0 - (p.d : Int) ≤ Seq.index (Seq.index (sample_matrix p r n1 n2) i) j ∧ Seq.index (Seq.index (sample_matrix p r n1 n2) i) j ≤ (p.d : Int) := by
    intro i j h1
    have h3 := lemma_sample_bound p (Seq.index r (i * (n2 : Int) + j))
    grind [vd, sample_matrix]
  refine ⟨?_, ?_, ?_⟩
  · grind [vd, sample_matrix]
  · grind [vd, sample_matrix]
  · assumption

theorem lemma_generate_shape (p : Params) (seed_a : Seq u8) :
    shaped (generate p seed_a) p.n p.n := by
  match h1 : p.prg with
  | .Aes =>
    grind [vd, generate]
  | .Shake =>
    grind [vd, generate]

end FrodoAsm.Verus.Kem
