import MoulinUnaided.Proof.Box.GadgetHot
import MoulinUnaided.Proof.Box.GadgetRows
open Moulin Moulin.Proof Moulin.Proof.Nonce
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal

theorem th_lt : ∀ k, th k < 4 ^ 23 := by decide
theorem noise_weights (L : Fin 12 → Fin 13 → Fp) : ∑ k : Fin 13, (2 : Fp) ^ (31 + min k.val 11) • L (.ofNat 12 (min k.val 11)) k =
    ∑ i : Fin 11, 2 ^ (31 + i.val) * L i.castSucc (i.castLE (by decide)) + 2 ^ 42 * (L 11 11 + L 11 12) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc, mul_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
  have := i.2
  rw [show min i.castSucc.castSucc.val 11 = i.val from min_eq_left (by simp only [Fin.val_castSucc]; omega),
    show Fin.ofNat 12 i.val = i.castSucc from Fin.ext (Nat.mod_eq_of_lt (by omega))]
  rfl
theorem total_noise (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    noise.total view w F = N * ∑' u : Coin, F (u.gn : Fp) w' := by
  obtain ⟨-, N, w1, h1⟩ := total_each (view := view) (A := Unit) (T := Unit) (X := Fin (2 ^ 46)) 12 (fun _ _ => num 23)
    (fun _ _ _ n => .of 23 n) (fun _ w => (total_num 23 view w).elim fun N h => h.elim fun w' h => ⟨(), N, w', fun _ => h⟩) w
  obtain ⟨N', w2, h2⟩ := total_bits (Fin 124) view w1
  refine ⟨N * N', w2, fun F => ?_⟩
  simp only [noise, total_bind, h1 (), h2, ENNReal.tsum_mul_left, total_pure, mul_assoc, tsum_pair]
  refine congrArg _ (congrArg _ (tsum_congr fun U => tsum_congr fun nb => ?_))
  rw [total_each_plain 13 _ (fun k => if (U (.ofNat 12 (min k.val 11))).val < th k then 1 else 0) fun k w F =>
    total_less (by norm_num) (U _).2 (th_lt k) F]
  refine congrFun (congrArg F ?_) w2
  rw [noise_weights fun i k => if (U i).val < th k then 1 else 0, Coin.gn]
  push_cast
  rfl

theorem coordinate (ω : Om) : (2 : Fp)⁻¹ • ∑ i, (Nonce.M i : Fp) • (sign (ω.1 i) : Fp) +
    ((2 : Fp)⁻¹ • ∑ i, (V i : Fp) • (sign (ω.1 i) : Fp)) * ∑ i, ((ω.2 i).toNat : Fp) = tv ω := by
  have half (v : Fin 14 → ℤ) (z : ℤ) (h : 2 * z = dot v ω.1) :
      (2 : Fp)⁻¹ • ∑ i, (v i : Fp) • (sign (ω.1 i) : Fp) = z := by
    have := congrArg (Int.cast : ℤ → Fp) h
    simp only [dot, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at this
    exact (congrArg ((2 : Fp)⁻¹ * ·) this.symm).trans (inv_mul_cancel_left₀ two_ne _)
  have bit (b : Bool) : (b.toNat : Fp) = bt b := by cases b <;> simp [bt]
  simp only [half _ _ (two_la ω), half _ _ (two_lb ω), bit, tv, lc, Int.cast_add, Int.cast_mul,
    Int.cast_sum]
theorem total_block (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    block.total view w F = N * ∑' b : Block, F (fun g => (b.nonce g : Fp)) w' := by
  obtain ⟨N1, w1, h1⟩ := total_signs (Fin 11264 × Fin 14) view w
  obtain ⟨N2, w2, h2⟩ := total_bits (Fin 11264 × Fin 7) view w1
  obtain ⟨N3, w3, h3⟩ := total_signs (Fin 11264) view w2
  refine ⟨N1 * (N2 * N3), w3, fun F => ?_⟩
  simp only [block, total_bind, h1, h2, h3, total_mul, ENNReal.tsum_mul_left, mul_assoc, tsum_pair]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  rw [tsum_curry]
  refine Eq.trans ?_ (tsum_congr fun sg => (tsum_split _).symm)
  refine Eq.trans (tsum_congr fun e => ?_) ENNReal.tsum_comm
  rw [tsum_curry]
  refine Eq.trans (tsum_congr fun b => tsum_congr fun sg => congrFun (congrArg F (funext fun g => ?_)) w3) ENNReal.tsum_comm
  simp only [Block.nonce, Int.cast_mul, Int.cast_sum, ← coordinate]
  rfl

abbrev TryFree := (Fin 256 → Fin 3 → Fp) × Keys
theorem total_tied_one (ι : Type) [Fintype ι] (view : ℕ → Fp) (w : ℕ) : ∃ (t : ι → Fp) (w' : ℕ), ∀ v F,
    (tied fun _ : Unit => v).total view w F = ∑' α : Moulin.F, F (fun _ => (Row.blank t).plus v α) w' := by
  obtain ⟨t, w', h⟩ := total_tied Unit ι view w
  exact ⟨t (), w', fun v F => (h _ F).trans ((Equiv.funUnique Unit Moulin.F).symm.tsum_eq _).symm⟩
theorem tsum_tryFree (G : Moulin.F → Moulin.F → (Fin 256 → Fin 3 → Fp) → (Fin 256 → Moulin.F) → Moulin.F → (Fin 429 → Moulin.F) → ℝ≥0∞) :
    ∑' α, ∑' β, ∑' mw, ∑' γ, ∑' vl, ∑' δ, G α β mw γ vl δ =
      ∑' z : TryFree, G z.2.1 z.2.2.1 z.1 z.2.2.2.1 z.2.2.2.2.2 z.2.2.2.2.1 := by
  simp only [tsum_pair]
  refine Eq.trans (tsum_congr fun α => ?_) ENNReal.tsum_comm
  refine Eq.trans (tsum_congr fun β => ?_) ENNReal.tsum_comm
  exact tsum_congr fun mw => tsum_congr fun γ => ENNReal.tsum_comm
theorem total_trying (r : Proof.Row) (view : ℕ → Fp) (w : ℕ) : ∃ (t : Option (Attempt Fp)) (N : ℝ≥0∞) (w' : ℕ),
    ∀ m x F, (attempt r m (modP x)).total view w F = N * ∑' z : (Coin × Fp) × TryFree,
      F (t.map fun y => (y.map fun _ => 0).plus r m x z.1.1.gn z.1.2 z.2.1 z.2.2) w' := by
  obtain ⟨N1, w1, h1⟩ := total_noise view w
  obtain ⟨g2, N2, w2, h2⟩ := total_candidate view w1
  obtain ⟨g3, N3, w3, h3⟩ := total_candidate view w2
  obtain ⟨t4, w4, h4⟩ := total_tied_one TestMask view w3
  obtain ⟨t5, w5, h5⟩ := total_tied_one (Fin 120) view w4
  obtain ⟨t6, w6, h6⟩ := total_covering view w5
  by_cases hg : g2 = true ∨ g3 = true
  · refine ⟨some ⟨.blank t4, .blank t5, fun _ => .blank 0, fun i => .blank (t6 i)⟩, N1 * (N2 * (N3 * ENat.card Fp)), w6,
      fun m x F => ?_⟩
    rw [tsum_pair, tsum_pair]
    cases g2
    · obtain rfl : g3 = true := hg.resolve_left (by simp)
      simp only [attempt, total_bind, h1, h2, h3, Bool.false_eq_true, if_true, if_false, Option.none_or, total_pairing, h4,
        total_hot, h5, total_untied, h6, total_pure, val_of_val, ENNReal.tsum_const, ENNReal.tsum_mul_left, mul_assoc]
      rw [mul_left_comm N3]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (tsum_congr fun u => tsum_congr fun gr => tsum_tryFree _))))
    · simp only [attempt, total_bind, h1, h2, h3, if_true, Option.some_or, total_pairing, h4,
        total_hot, h5, total_untied, h6, total_pure, val_of_val, ENNReal.tsum_const, ENNReal.tsum_mul_left, mul_assoc]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (tsum_congr fun u => tsum_congr fun gr => tsum_tryFree _))))
  · obtain ⟨M, hM⟩ := tsum_void ((Coin × Fp) × TryFree)
    obtain ⟨rfl, rfl⟩ : g2 = false ∧ g3 = false := by simpa using hg
    refine ⟨none, N1 * (ENat.card Coin * (N2 * (ENat.card Fp * (N3 * (ENat.card Fp * M))))), w3, fun m x F => ?_⟩
    simp only [attempt, total_bind, h1, h2, h3, Bool.false_eq_true, if_false, Option.none_or, total_pure, Option.map_none,
      mul_assoc, ← hM]
    simp only [ENNReal.tsum_const]
end MoulinUnaided.Box
