import Block.Engine.Proof.FactsMaps
import Block.Engine.Proof.SoundLaneSize
import MoulinUnaided.Proof.EngineWitness.SumLane
open MoulinBlock.Engine
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.const_cong Sound.lenSq_le_of_size Sound.modEq_sum co_cen size_digit55 size_eq_zero)
export MoulinUnaided.Engine (Witness.Sum.valMinAbs_small)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Sum
open Classical Finset
variable {G : Setup} {ι : Type}
def tOf (D : Scene G) (l d : ℕ) : ℤ :=
  co (cen Q (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) + D.weigh l d D.J0 D.ct)) 0
theorem weigh_const_congr (D : Scene G) (l d : ℕ) {N : ℕ} {J J' : Fin 728 → O} {ph ph' : Fin 656 → O}
    (hJ : ∀ p ∈ D.pairs, Cong N (J p) (J' p)) (hph : ∀ k ∈ D.cts, Cong N (ph k) (ph' k)) :
    co (D.weigh l d J ph) 0 ≡ co (D.weigh l d J' ph') 0 [ZMOD N] := by
  rw [Sound.co_weigh, Sound.co_weigh]
  refine (Sound.modEq_sum _ fun p hp => Sound.const_cong ((Cong.refl _ _).mul (hJ p hp))).add ?_
  split_ifs
  · exact Sound.modEq_sum _ fun k hk => Sound.const_cong ((Cong.refl _ _).mul (hph k hk))
  · rfl
theorem t20_of (D : Scene G) {S : Finset ι} (sk : O) (lk : Fin 1 → O) (ph : Fin 656 → O) (W : Fin 728 → O)
    (ln : ι → ℕ → ℕ → ℤ) (hph : ∀ k ∈ D.cts, Cong Q (D.ct k - D.s.a k * sk) (ph k))
    (hW : ∀ p ∈ D.pairs, Cong Q (D.J0 p + D.J sk lk p) (W p))
    (hcl : ∀ (l : Fin 3) d, d < 8 → co (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d)) 0 ≡
      co (D.weigh l d (D.J sk lk) fun i => -(D.s.a i * sk)) 0 + ∑ j ∈ S, ln j l d [ZMOD Q])
    (hb : ∀ (l : Fin 3) d, d < 8 → |co (D.weigh l d W ph) 0| + ∑ j ∈ S, |ln j l d| ≤ 19 * 2 ^ 151 * D.T)
    (hT : D.T ≤ 128)
    (hr : ∀ l : Fin 3, ((∑ d ∈ range 8, 45 ^ d * (co (D.weigh l d W ph) 0 + ∑ j ∈ S, ln j l d) : ℤ) : Fq) =
      (D.lane l).2 - (D.lane l).1.2) : D.E7 := by
  intro l
  have ht (d : ℕ) (hd : d < 8) : tOf D l d = co (D.weigh l d W ph) 0 + ∑ j ∈ S, ln j l d ∧
      |co (D.weigh l d W ph) 0 + ∑ j ∈ S, ln j l d| ≤ 19 * 2 ^ 151 * D.T := by
    have hs : |co (D.weigh l d W ph) 0 + ∑ j ∈ S, ln j l d| ≤ 19 * 2 ^ 151 * D.T :=
      (abs_add_le _ _).trans ((add_le_add le_rfl (abs_sum_le_sum_abs _ _)).trans (hb l d hd))
    refine ⟨?_, hs⟩
    have h1 : co (D.weigh l d (D.J sk lk) fun i => -(D.s.a i * sk)) 0 + co (D.weigh l d D.J0 D.ct) 0 ≡
        co (D.weigh l d W ph) 0 [ZMOD Q] := by
      rw [← co_add, ← weigh_add]
      refine weigh_const_congr D l d (fun p hp => ?_) fun k hk => ?_
      · rw [Pi.add_apply, add_comm]; exact hW p hp
      · rw [Pi.add_apply, add_comm, ← sub_eq_add_neg]; exact hph k hk
    have h2 : co (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) + D.weigh l d D.J0 D.ct) 0 ≡
        co (D.weigh l d W ph) 0 + ∑ j ∈ S, ln j l d [ZMOD Q] := by
      rw [co_add]
      refine ((hcl l d hd).add_right _).trans ?_
      rw [add_right_comm]; exact h1.add_right _
    have hT' : (D.T : ℤ) ≤ 128 := by exact_mod_cast hT
    rw [tOf, co_cen, (ZMod.intCast_eq_intCast_iff _ _ _).2 h2]
    refine valMinAbs_small (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by norm_num)) ?_)
    have : (2 : ℤ) * (19 * 2 ^ 151 * 128) < (Q : ℕ) := by norm_num
    linarith
  refine ⟨fun d hd => ?_, ?_⟩
  · exact (congrArg abs (ht d hd).1).trans_le (ht d hd).2
  · rw [← hr l]
    exact congrArg Int.cast (sum_congr rfl fun d hd => congrArg (45 ^ d * ·) (ht d (mem_range.1 hd)).1)
theorem weights_small (v : Cell → Fq) {x : O} (hx : size x ≤ 2 ^ 59) : |Sound.const (uncell v * x)| ≤ 2 ^ 116 := by
  have h1 := size_mul_le (uncell v) x
  have h2 := len1_le (uncell v)
  have h3 : size (uncell v) ≤ 2 ^ 43 := by have : _ < 16476570255361 := size_uncell v; omega
  have h4 : len1 (uncell v) * size x ≤ (16384 * 2 ^ 43) * 2 ^ 59 := Nat.mul_le_mul (by omega) hx
  have := Sound.abs_const_le (uncell v * x)
  omega
theorem lane_small (D : Scene G) (hL : D.L.Fits D.t) {ph : Fin 656 → O} {T : ℕ} (hT : T ≤ 128)
    (hs : ∀ k ∈ D.cts, size (ph k) ≤ 9 * 2 ^ 48 * T) (l d : ℕ) :
    |co (D.weigh l d (fun p => D.dot p ph ph) ph) 0| ≤ 7 * 2 ^ 141 * T ^ 2 := by
  have hq (k : Fin 656) (hk : k ∈ D.cts) : √(lenSq (ph k)) ≤ 128 * (9 * 2 ^ 48) * (T : ℝ) := by
    have : (lenSq (ph k) : ℝ) ≤ 16384 * ((9 * 2 ^ 48 * T : ℕ) : ℝ) ^ 2 := by exact_mod_cast Sound.lenSq_le_of_size (hs k hk)
    refine Real.sqrt_le_iff.2 ⟨by positivity, this.trans (le_of_eq ?_)⟩
    push_cast; ring
  have hT2 : (0 : ℤ) ≤ (T : ℤ) ^ 2 := sq_nonneg _
  have h1 : |∑ p ∈ D.pairs, Sound.const (onCo (digit55 d) (Sound.weight D l fun c => .inr (p, c)) * D.dot p ph ph)| ≤
      728 * (11586 * 22 * (16384 * (9 * 2 ^ 48) ^ 2 * (T : ℤ) ^ 2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (11586 * 22 * (16384 * (9 * 2 ^ 48) ^ 2 * (T : ℤ) ^ 2))
      fun p hp => ?_).trans ?_)
    · have := Sound.const_digits_le (size_digit55 d (Sound.weight D l fun c => .inr (p, c))) (ph (D.pair p).1) (ph (D.pair p).2)
      have h1 := mul_le_mul (hq _ (Sound.pair_cts hL hp).1) (hq _ (Sound.pair_cts hL hp).2) (Real.sqrt_nonneg _) (by positivity)
      have h2 : (|(Sound.const (onCo (digit55 d) (Sound.weight D l fun c => .inr (p, c)) * D.dot p ph ph) : ℝ)|) ≤
          11586 * 22 * (16384 * (9 * 2 ^ 48) ^ 2 * (T : ℝ) ^ 2) := by
        rw [Scene.dot]; nlinarith
      exact_mod_cast h2
    · have : #D.pairs ≤ 728 := (card_le_univ _).trans (by simp)
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h2 : |∑ k ∈ D.cts, Sound.const ((Sound.weight D l fun c => .inl (k, c)) * ph k)| ≤ 656 * (2 ^ 116 * (T : ℤ) ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 116 * (T : ℤ) ^ 2) fun k hk => ?_).trans ?_)
    · rcases Nat.eq_zero_or_pos T with rfl | h0
      · have : ph k = 0 := size_eq_zero.1 (by have := hs k hk; omega)
        rw [this, mul_zero, Sound.const_zero]; simp
      · have : (1 : ℤ) ≤ (T : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast h0)
        have h := weights_small (fun c => 16384 * (nth D.lane l).1.1 (.inl (k, c))) (x := ph k) (by have := hs k hk; omega)
        exact h.trans (by linarith)
    · have : #D.cts ≤ 656 := (card_le_univ _).trans (by simp)
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  rw [Sound.co_weigh]
  refine (abs_add_le _ _).trans ?_
  split_ifs
  · linarith
  · rw [abs_zero]; linarith

end MoulinBlock.Engine.Witness.Sum
