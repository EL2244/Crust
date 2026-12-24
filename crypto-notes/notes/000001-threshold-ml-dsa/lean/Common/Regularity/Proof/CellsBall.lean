import Common.Regularity.Proof.CellsRound
/-! # The challenge is short, and so are its products with short vectors

The absolute values of the coefficients that SampleInBall gives sum to at most 49. So each coefficient of the product
with a vector of norm at most `η` has size at most `49 η`. -/
noncomputable section
namespace Common.Regularity
open Classical Finset
variable {n : ℕ}

/-- What the loop of SampleInBall keeps: the places from `i` on hold 0, and the absolute values sum to at most
`i - 207`. -/
def BallInv (s : (ℕ → ℤ) × ℕ) : Prop :=
  207 ≤ s.2 ∧ s.2 ≤ 256 ∧ (∀ k, s.2 ≤ k → s.1 k = 0) ∧ ∑ k ∈ range 256, |s.1 k| ≤ (s.2 : ℤ) - 207 ∧ ∀ k, |s.1 k| ≤ 1

theorem sum_abs_update (c : ℕ → ℤ) {i : ℕ} (hi : i < 256) (x : ℤ) :
    ∑ k ∈ range 256, |Function.update c i x k| = ∑ k ∈ range 256, |c k| - |c i| + |x| := by
  have hm : i ∈ range 256 := mem_range.2 hi
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun k => |c k|) hm, Function.update_self,
    sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
  ring

theorem BallInv.step {c : ℕ → ℤ} {i j : ℕ} {x : ℤ} (h : BallInv (c, i)) (hi : i < 256) (hj : j ≤ i) (hx : |x| = 1) :
    BallInv (Function.update (Function.update c i (c j)) j x, i + 1) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  simp only at h1 h3 h4 h5
  refine ⟨by simp only; omega, by simp only; omega, fun k hk => ?_, ?_, fun k => ?_⟩
  · simp only at hk ⊢
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h3 k (by omega)
  · have hc : Function.update c i (c j) j = c j := by
      by_cases hji : j = i
      · subst hji; exact Function.update_self ..
      · exact Function.update_of_ne hji ..
    simp only
    rw [sum_abs_update _ (by omega), sum_abs_update _ hi, hc, h3 i le_rfl, hx]
    push_cast
    simp only [abs_zero]
    omega
  · simp only [Function.update_apply]
    split_ifs
    · exact hx.le
    · exact h5 _
    · exact h5 _

theorem foldl_inv {σ β : Type} (I : σ → Prop) (f : σ → β → σ) (hf : ∀ s b, I s → I (f s b)) (l : List β) (s : σ)
    (hs : I s) : I (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons b l ih => exact ih _ (hf s b hs)

/-- One step of the loop of SampleInBall. -/
def ballStep (o : Out) : (ℕ → ℤ) × ℕ → Fin 256 → (ℕ → ℤ) × ℕ := fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (Function.update (Function.update c i (c j)) j
    (if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1), i + 1) else (c, i)
/-- The state in which the loop of SampleInBall ends. -/
def ball (o : Out) : (ℕ → ℤ) × ℕ := ((List.ofFn o).drop 8).foldl (ballStep o) (fun _ => 0, 207)

theorem sampleInBall_eq (o : Out) (k : Fin 256) : sampleInBall o k = (ball o).1 k := by
  unfold sampleInBall ball
  generalize (List.ofFn o).drop 8 = l
  rfl

theorem ballStep_inv (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) (hs : BallInv s) : BallInv (ballStep o s j) := by
  obtain ⟨c, i⟩ := s
  simp only [ballStep]
  split_ifs with h1 h2
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs

theorem ball_inv (o : Out) : BallInv (ball o) :=
  foldl_inv BallInv (ballStep o) (ballStep_inv o) _ _ ⟨le_rfl, by simp, fun _ _ => rfl, by simp, by simp⟩

/-- The absolute values of the challenge's coefficients sum to at most 49. -/
theorem sum_abs_sampleInBall (o : Out) : ∑ k, |sampleInBall o k| ≤ 49 := by
  obtain ⟨-, h2, -, h4, -⟩ := ball_inv o
  rw [sum_range] at h4
  simp only [sampleInBall_eq]
  refine h4.trans ?_
  omega

/-- Each coefficient of the challenge is `-1`, 0 or 1. -/
theorem abs_sampleInBall_le (o : Out) (k : Fin 256) : |sampleInBall o k| ≤ 1 := by
  rw [sampleInBall_eq]; exact (ball_inv o).2.2.2.2 _

/-- Reduction modulo `q` commutes with the product by a challenge. -/
theorem scale_modq (c : Fin 256 → ℤ) (v : Vec n ℤ) : scale c (modq v) = modq (scale c v) := by
  funext i
  simp only [scale, ringMul, modq, Int.cast_sum, Int.cast_id]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem abs_scale_le (c : Fin 256 → ℤ) {v : Vec n ℤ} {η : ℤ} (hv : ∀ i, |v i| ≤ η) (i : Fin (n * 256)) :
    |scale c v i| ≤ (∑ e, |c e|) * η := by
  simp only [scale, ringMul, Int.cast_id]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← (Equiv.subLeft i.modNat).sum_comp fun e => |c e|, sum_mul]
  refine sum_le_sum fun e _ => ?_
  have : |if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)| = |c (i.modNat - e)| := by split_ifs <;> simp
  rw [abs_mul, this]
  exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)

/-- Each coefficient of `c v` has size at most `49 η`, if the entries of `v` have size at most `η`. -/
theorem abs_scale_ball (o : Out) {v : Vec n ℤ} {η : ℤ} (hv : ∀ i, |v i| ≤ η) (i : Fin (n * 256)) :
    |scale (sampleInBall o) v i| ≤ 49 * η :=
  (abs_scale_le _ hv i).trans (mul_le_mul_of_nonneg_right (sum_abs_sampleInBall o) ((abs_nonneg _).trans (hv i)))

theorem size_le_iff {m η : ℕ} {v : Fin m → ℤ} : size v ≤ η ↔ ∀ i, |v i| ≤ η := by
  simp only [size, Finset.sup_le_iff, mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  rw [Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl

theorem size_lt_iff {m η : ℕ} {v : Fin m → ℤ} (h : 0 < η) : size v < η ↔ ∀ i, (v i).natAbs < η := by
  simp only [size, Finset.sup_lt_iff h, mem_univ, forall_const]

theorem abs_scale_key (o : Out) {v : Vec n ℤ} (hv : size v ≤ 4) (i : Fin (n * 256)) :
    |scale (sampleInBall o) v i| ≤ 196 := abs_scale_ball o (η := 4) (size_le_iff.1 hv) i

theorem abs_scale_low (o : Out) (t : Vec 6 Fq) (k : Fin (6 * 256)) : |scale (sampleInBall o) (low t) k| ≤ 200704 :=
  abs_scale_ball o (η := 4096) (abs_low_le t) k

end Common.Regularity
