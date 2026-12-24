import Moulin.Engine.Party
import Moulin.Proof.Engine.FactsCong
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {ι : Type} {u : O} (D : Scene G)

theorem sum_dot (s : Finset ι) (f : ι → O) (y : O) : dot (∑ i ∈ s, f i) y = ∑ i ∈ s, dot (f i) y := sum_mul _ _ _

theorem co_lift_zero (φ : ℕ → ℤ) (y : O) : co (lift φ y) 0 = ∑ n ∈ range 16384, φ n * co y n := by
  have h (j : ℕ) : co (poly 128 (fun k => if k = 0 then φ j else -φ (128 * (128 - k) + j)) * strand 128 j y) 0 =
      ∑ k ∈ range 128, φ (128 * ((128 - k) % 128) + j) * co y (128 * ((128 - k) % 128) + j) := by
    rw [poly, show 16384 / 128 = 128 by norm_num, sum_mul, co_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [smul_mul_assoc, co_smul, co_Z_pow_mul (by omega) _ (by omega), co_strand (by norm_num), co_strand (by norm_num)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_neg hk.ne', if_neg (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega), neg_mul_neg]
      congr 2; omega
  rw [lift, co_sum, sum_congr rfl fun j _ => h j, ← sum_product']
  refine sum_nbij' (fun p => 128 * ((128 - p.2) % 128) + p.1) (fun n => (n % 128, (128 - n / 128) % 128)) ?_ ?_ ?_ ?_
    fun _ _ => rfl
  all_goals simp only [mem_product, mem_range, Prod.ext_iff]; omega
theorem lift_add (φ : ℕ → ℤ) (x y : O) : lift φ (x + y) = lift φ x + lift φ y := by
  simp only [lift, strand_add, mul_add, sum_add_distrib]
theorem lift_mul (φ : ℕ → ℤ) (hu : In 128 u) (y : O) : lift φ (u * y) = u * lift φ y := by
  rw [lift, lift, mul_sum]
  exact sum_congr rfl fun j hj => by rw [strand_mul (by norm_num) (mem_range.1 hj) hu, mul_left_comm]
theorem In_lift (φ : ℕ → ℤ) (y : O) : In 128 (lift φ y) :=
  have h : 128 ∣ 16384 := by norm_num
  In_sum h _ _ fun j _ => (In_poly h _).mul h (In_strand h j y)
theorem In_six (y : Fin 3 → Fin 256 → ℤ) (g : Fin 6) : In 128 (six y g) := In_poly (by norm_num) _
theorem co_six (y : Fin 3 → Fin 256 → ℤ) (g : Fin 6) {e : ℕ} (he : e < 128) :
    co (six y g) (128 * e) = nth (nth y (g / 2)) (128 * (g % 2) + e) := by
  rw [six, co_poly, if_pos (by omega), Nat.mul_div_cancel_left e (by norm_num)]
theorem nth_add {α : Type} [AddZeroClass α] {n : ℕ} (v w : Fin n → α) (i : ℕ) : nth (v + w) i = nth v i + nth w i := by
  unfold nth; split_ifs <;> simp

theorem quad_add (p : Fin 192) (w w' : Fin 1 → O) : D.quad p (w + w') = D.quad p w + D.quad p w' := by
  simp only [Scene.quad, Pi.add_apply, mul_add]
theorem quad_neg (p : Fin 192) (w : Fin 1 → O) : D.quad p (-w) = -D.quad p w := by
  simp only [Scene.quad, Pi.neg_apply, mul_neg]
theorem quad_mul (_ : In 1 u) (p : Fin 192) (w : Fin 1 → O) : D.quad p (u • w) = u * D.quad p w := by
  simp only [Scene.quad, Pi.smul_apply, smul_eq_mul]; ring
theorem quad_congr {N : ℕ} (p : Fin 192) {w w' : Fin 1 → O} (h : ∀ r, Cong N (w r) (w' r)) :
    Cong N (D.quad p w) (D.quad p w') := (Cong.refl _ _).mul (h 0)
theorem quad_sq (p : Fin 192) (sk : O) :
    Cong Q (D.quad p fun _ => sk * sk) (D.dot p (D.s.a · * sk) (D.s.a · * sk)) := by
  rw [show D.quad p (fun _ => sk * sk) = D.dot p (D.s.a · * sk) (D.s.a · * sk) by simp only [Scene.quad, Scene.dot]; ring]
  exact .refl _ _
theorem J_add (p : Fin 192) (sk sk' : O) (lk lk' : Fin 1 → O) :
    D.J (sk + sk') (lk + lk') p = D.J sk lk p + D.J sk' lk' p := by
  simp only [Scene.J, Scene.dot, quad_add]; ring
theorem J_mul (hu : In 1 u) (p : Fin 192) (sk : O) (lk : Fin 1 → O) : D.J (u * sk) (u • lk) p = u * D.J sk lk p := by
  simp only [Scene.J, Scene.dot, quad_mul D hu]; ring
theorem J_ph (p : Fin 192) (sk : O) {ph : Fin 176 → O}
    (h : ∀ k, k = (D.pair p).1 ∨ k = (D.pair p).2 → Cong Q (ph k) (D.ct k - D.s.a k * sk)) :
    Cong Q (D.dot p ph ph) (D.dot p D.ct D.ct + D.J sk (fun _ => -(sk * sk)) p) := by
  refine ((h _ (.inl rfl)).dot (h _ (.inr rfl))).trans ?_
  have e := ((Cong.refl Q (D.dot p D.ct D.ct - D.dot p D.ct (D.s.a · * sk) - D.dot p (D.s.a · * sk) D.ct)).add
    (quad_sq D p sk)).symm
  rw [Scene.J, show (fun _ : Fin 1 => -(sk * sk)) = -fun _ : Fin 1 => sk * sk from rfl, quad_neg]
  convert e using 1
  · simp only [Scene.dot]; ring
  · ring
theorem J0_add_J (p : Fin 192) (sk : O) {ph : Fin 176 → O}
    (h : ∀ k, k = (D.pair p).1 ∨ k = (D.pair p).2 → Cong Q (ph k) (D.ct k - D.s.a k * sk)) :
    Cong Q (D.J0 p + D.J sk (fun r => D.Ω r - sk * sk) p) (D.dot p ph ph) := by
  convert (J_ph D p sk h).symm using 1
  rw [show (fun r : Fin 1 => D.Ω r - sk * sk) = D.Ω + fun r : Fin 1 => -(sk * sk) from
    funext fun _ => sub_eq_add_neg _ _, Scene.J0, Scene.J, Scene.J, quad_add]
  ring
end Moulin.Engine
