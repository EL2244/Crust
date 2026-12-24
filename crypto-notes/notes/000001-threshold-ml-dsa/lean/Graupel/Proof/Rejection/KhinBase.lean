import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open Matrix Finset

namespace Mldsa.LawG.Khin

variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure Sp (M : Matrix κ κ ℝ) where
  V : Matrix κ κ ℝ
  lam : κ → ℝ
  VtV : Vᵀ * V = 1
  VVt : V * Vᵀ = 1
  eq : M = V * diagonal lam * Vᵀ

theorem exists_sp (M : Matrix κ κ ℝ) (hM : Mᵀ = M) : Nonempty (Sp M) := by
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hM
  have h1 := hH.spectral_theorem
  have hu := hH.eigenvectorUnitary.2
  rw [Unitary.mem_iff] at hu
  refine ⟨⟨(hH.eigenvectorUnitary : Matrix κ κ ℝ), hH.eigenvalues, ?_, ?_, ?_⟩⟩
  · have := hu.1; rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hu.2; rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · rw [Unitary.conjStarAlgAut_apply] at h1
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1

namespace Sp

variable {M : Matrix κ κ ℝ} (D : Sp M)

def co (u : κ → ℝ) : κ → ℝ := D.Vᵀ *ᵥ u

theorem shift (c : ℝ) : M + c • (1 : Matrix κ κ ℝ) = D.V * diagonal (fun i => D.lam i + c) * D.Vᵀ := by
  have : diagonal (fun i => D.lam i + c) = diagonal D.lam + c • (1 : Matrix κ κ ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h, diagonal, one_apply]
  rw [this, Matrix.mul_add, Matrix.add_mul, ← D.eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    D.VVt]

theorem conj_pow (l : κ → ℝ) (k : ℕ) :
    (D.V * diagonal l * D.Vᵀ) ^ k = D.V * diagonal (fun i => l i ^ k) * D.Vᵀ := by
  induction k with
  | zero => simp [D.VVt]
  | succ k ih =>
    rw [pow_succ, ih]
    calc D.V * diagonal (fun i => l i ^ k) * D.Vᵀ * (D.V * diagonal l * D.Vᵀ)
        = D.V * (diagonal (fun i => l i ^ k) * (D.Vᵀ * D.V) * diagonal l) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [D.VtV, Matrix.mul_one, diagonal_mul_diagonal]; simp [pow_succ]

theorem quad_conj (l u : κ → ℝ) :
    u ⬝ᵥ ((D.V * diagonal l * D.Vᵀ) *ᵥ u) = ∑ i, D.co u i ^ 2 * l i := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [co, dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem quad_shift (c : ℝ) (k : ℕ) (u : κ → ℝ) :
    u ⬝ᵥ ((M + c • (1 : Matrix κ κ ℝ)) ^ k *ᵥ u) = ∑ i, D.co u i ^ 2 * (D.lam i + c) ^ k := by
  rw [D.shift, D.conj_pow, D.quad_conj]

theorem quad (k : ℕ) (u : κ → ℝ) : u ⬝ᵥ (M ^ k *ᵥ u) = ∑ i, D.co u i ^ 2 * D.lam i ^ k := by
  simpa using D.quad_shift 0 k u

theorem sum_co (u : κ → ℝ) : ∑ i, D.co u i ^ 2 = u ⬝ᵥ u := by
  simpa using (D.quad 0 u).symm

theorem diag_eq : D.Vᵀ * M * D.V = diagonal D.lam := by
  calc D.Vᵀ * M * D.V = D.Vᵀ * (D.V * diagonal D.lam * D.Vᵀ) * D.V := by rw [← D.eq]
    _ = (D.Vᵀ * D.V) * diagonal D.lam * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [D.VtV]; simp

include D in
theorem symm : Mᵀ = M := by
  calc Mᵀ = (D.V * diagonal D.lam * D.Vᵀ)ᵀ := by rw [← D.eq]
    _ = M := by
      rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc,
        ← D.eq]

theorem opn_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |D.lam i| ≤ b) : opn M ≤ b := by
  unfold opn
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hy : ‖toEuclideanCLM (n := κ) (𝕜 := ℝ) M x‖ ^ 2 = x.ofLp ⬝ᵥ (M ^ 2 *ᵥ x.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq, ofLp_toEuclideanCLM, sq M, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, D.symm]
    simp [dotProduct, sq]
  have hle : ‖toEuclideanCLM (n := κ) (𝕜 := ℝ) M x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by
    rw [hy, mul_pow, hx, D.quad, ← D.sum_co, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2) (sq_nonneg _)
  exact le_of_sq_le_sq hle (by positivity) |>.trans le_rfl

theorem opn_pow_le {K : ℕ} (hK : 1 ≤ K) : opn M ^ K ≤ ∑ i, |D.lam i| ^ K := by
  have h0 : 0 ≤ opn M := norm_nonneg _
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : opn M ≤ 0 := D.opn_le le_rfl fun i => hκ.elim i
    have h00 : opn M = 0 := le_antisymm this h0
    rw [h00, zero_pow (by omega)]; simp
  · obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |D.lam i|) univ_nonempty
    calc opn M ^ K ≤ |D.lam i| ^ K :=
          pow_le_pow_left₀ h0 (D.opn_le (abs_nonneg _) fun j => hi j (mem_univ _)) K
      _ ≤ ∑ i, |D.lam i| ^ K :=
          single_le_sum (f := fun i => |D.lam i| ^ K) (fun j _ => by positivity) (mem_univ i)

end Sp

variable {α : Type} [Fintype α] [DecidableEq α]

def X (u : α → κ → ℝ) (s : α → ℝ) : Matrix κ κ ℝ := Matrix.of fun i j => ∑ a, s a * u a i * u a j

def Frame (u : α → κ → ℝ) : Prop := X u (fun _ => 1) = 1

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] in
theorem X_symm (u : α → κ → ℝ) (s : α → ℝ) : (X u s)ᵀ = X u s := by
  ext i j; simp only [X, transpose_apply, of_apply]; exact sum_congr rfl fun a _ => by ring

omit [DecidableEq κ] [DecidableEq α] in
theorem conj_X (V : Matrix κ κ ℝ) (u : α → κ → ℝ) (s : α → ℝ) (i : κ) :
    (Vᵀ * X u s * V) i i = ∑ a, s a * (Vᵀ *ᵥ u a) i ^ 2 := by
  simp only [mul_apply, X, of_apply, transpose_apply, mulVec, dotProduct, sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc ∑ y, ∑ x, ∑ a, V y i * (s a * u a y * u a x) * V x i
      = ∑ a, ∑ y, ∑ x, V y i * (s a * u a y * u a x) * V x i := by
        rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

omit [DecidableEq α] in
theorem frame_co {u : α → κ → ℝ} (hu : Frame u) {M : Matrix κ κ ℝ} (D : Sp M) (i : κ) :
    ∑ a, D.co (u a) i ^ 2 = 1 := by
  have := conj_X D.V u (fun _ => 1) i
  rw [hu, Matrix.mul_one, D.VtV] at this
  simpa [Sp.co] using this.symm

omit [DecidableEq α] in
theorem lam_eq {u : α → κ → ℝ} {s : α → ℝ} (D : Sp (X u s)) (i : κ) :
    D.lam i = ∑ a, s a * D.co (u a) i ^ 2 := by
  have := conj_X D.V u s i
  rw [D.diag_eq] at this
  simpa [Sp.co] using this

omit [DecidableEq α] in
theorem tr_eq {u : α → κ → ℝ} (hu : Frame u) {M : Matrix κ κ ℝ} (D : Sp M) (φ : κ → ℝ) :
    ∑ i, φ i = ∑ a, ∑ i, D.co (u a) i ^ 2 * φ i := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_mul, frame_co hu, one_mul]

omit [DecidableEq α] in
theorem tr_mul_eq {u : α → κ → ℝ} {s : α → ℝ} (D : Sp (X u s)) (φ : κ → ℝ) :
    ∑ i, D.lam i * φ i = ∑ a, s a * ∑ i, D.co (u a) i ^ 2 * φ i := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [lam_eq D i, sum_mul]
  exact sum_congr rfl fun a _ => by ring

omit [Fintype α] [DecidableEq α] in
theorem abs_sgn (η : α → Bool) (a : α) : |sign η a| = 1 := by
  unfold sign; split <;> simp

theorem abs_lam_le {u : α → κ → ℝ} (hu : Frame u) (η : α → Bool) (D : Sp (X u (sign η))) (i : κ) :
    |D.lam i| ≤ 1 := by
  rw [lam_eq D i, ← frame_co hu D i]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg (sq_nonneg _)]

omit [Fintype κ] [DecidableEq κ] in
theorem X_update (u : α → κ → ℝ) (η : α → Bool) (a : α) :
    X u (sign (Function.update η a true)) =
      X u (sign (Function.update η a false)) + (2 : ℝ) • vecMulVec (u a) (u a) := by
  ext i j
  simp only [X, of_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (fun b => sign (Function.update η a false) b * u b i * u b j) (mem_univ a)]
  have : ∑ b ∈ univ.erase a, sign (Function.update η a true) b * u b i * u b j =
      ∑ b ∈ univ.erase a, sign (Function.update η a false) b * u b i * u b j :=
    sum_congr rfl fun b hb => by simp [sign, Function.update_of_ne (ne_of_mem_erase hb)]
  rw [this]; simp [sign]; ring

theorem avg_mono {f g : (α → Bool) → ℝ} (h : ∀ η, f η ≤ g η) : average f ≤ average g :=
  div_le_div_of_nonneg_right (sum_le_sum fun η _ => h η) (by positivity)

theorem avg_sum {β : Type} (s : Finset β) (f : β → (α → Bool) → ℝ) :
    average (fun η => ∑ b ∈ s, f b η) = ∑ b ∈ s, average (f b) := by
  unfold average; rw [sum_comm, sum_div]

theorem avg_mul (c : ℝ) (f : (α → Bool) → ℝ) : average (fun η => c * f η) = c * average f := by
  unfold average; rw [← mul_sum, mul_div_assoc]

theorem avg_add (f g : (α → Bool) → ℝ) : average (fun η => f η + g η) = average f + average g := by
  unfold average; rw [sum_add_distrib, add_div]

theorem avg_const (c : ℝ) : average (fun _ : α → Bool => c) = c := by
  unfold average; simp

theorem avg_equiv (e : (α → Bool) ≃ (α → Bool)) (f : (α → Bool) → ℝ) :
    average (fun η => f (e η)) = average f := by
  unfold average; rw [e.sum_comp]

def flipAt (a : α) : (α → Bool) ≃ (α → Bool) :=
  Function.Involutive.toPerm (fun η => Function.update η a (!η a)) fun η => by
    funext b; by_cases h : b = a <;> simp [h]

theorem avg_sgn_le (a : α) (c : ℝ) (g h : (α → Bool) → ℝ)
    (H : ∀ η, g (Function.update η a true) - g (Function.update η a false) ≤
      c * (h (Function.update η a true) + h (Function.update η a false))) :
    average (fun η => sign η a * g η) ≤ c * average h := by
  have h1 := avg_equiv (flipAt a) fun η => sign η a * g η
  have h2 := avg_equiv (flipAt a) h
  have key : average (fun η => sign η a * g η + sign (flipAt a η) a * g (flipAt a η)) ≤
      average (fun η => c * (h η + h (flipAt a η))) := by
    refine avg_mono fun η => ?_
    have := H η
    have hf : flipAt a η = Function.update η a (!η a) := rfl
    rw [hf]
    cases hη : η a with
    | true =>
      have e : Function.update η a true = η := by rw [← hη]; simp
      rw [e] at this; simp [sign, hη]; linarith
    | false =>
      have e : Function.update η a false = η := by rw [← hη]; simp
      rw [e] at this; simp [sign, hη]; linarith
  rw [avg_add, avg_mul, avg_add, h1, h2] at key
  linarith

theorem pow_add_telescope (M D : Matrix κ κ ℝ) (k : ℕ) :
    (M + D) ^ k = M ^ k + ∑ j ∈ range k, (M + D) ^ j * D * M ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : ∑ j ∈ range k, (M + D) ^ j * D * M ^ (k + 1 - 1 - j) =
        (∑ j ∈ range k, (M + D) ^ j * D * M ^ (k - 1 - j)) * M := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have : k + 1 - 1 - j = (k - 1 - j) + 1 := by have := mem_range.1 hj; omega
      rw [this, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [sum_range_succ, this, pow_succ, Matrix.mul_add]
    have e : k + 1 - 1 - k = 0 := by omega
    rw [e, pow_zero, Matrix.mul_one]
    nth_rewrite 1 [ih]
    rw [Matrix.add_mul, ← pow_succ, add_assoc]

theorem renewal (M : Matrix κ κ ℝ) (u : κ → ℝ) (s : ℝ) (k : ℕ) :
    u ⬝ᵥ ((M + s • vecMulVec u u) ^ k *ᵥ u) = u ⬝ᵥ (M ^ k *ᵥ u) +
      s * ∑ j ∈ range k, (u ⬝ᵥ ((M + s • vecMulVec u u) ^ j *ᵥ u)) * (u ⬝ᵥ (M ^ (k - 1 - j) *ᵥ u)) := by
  nth_rewrite 1 [pow_add_telescope]
  rw [add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_smul, mulVec_smul,
    dotProduct_smul, dotProduct_smul]
  simp

end Mldsa.LawG.Khin
