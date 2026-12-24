import LowerBounds.Exact.Proof.Seldom
/-! # Control: the side of a failure shows the key

A coefficient of `z = y + e` fails on the high side for `197 + e` of the `2^20` values of `y`, where `e` is a
coefficient of `c s₁`. So an attempt that showed the side of a failure would lie `|e| / 2^20` from the draw that reads no
key, for every matrix, which is far above `fine A / 2` at a regular matrix. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- The chance that coefficient `i` of the response fails on the high side, when the nonce `y` is shifted by `e y`. -/
def highChance (e : Vec 5 Fq → Vec 5 Fq) (i : Fin (5 * 256)) : ℝ :=
  (((boxInt 5 (-524287) 1048575).map fun b => centred (modq b + e (modq b)) i).toOuterMeasure
    {x | 524288 - 196 ≤ x}).toReal

theorem card_ge (n a : ℕ) : #{j : Fin n | a ≤ j.val} = n - a := by
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  refine congrArg card (Finset.ext fun x => ?_)
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  exact ⟨fun ⟨j, h, e⟩ => e ▸ ⟨h, j.2⟩, fun ⟨h, h'⟩ => ⟨⟨x, h'⟩, h, rfl⟩⟩

theorem expect_coord {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (g : β → ℝ) :
    𝔼 v : ι → β, g (v i) = 𝔼 b, g b := by
  rw [Fintype.expect_equiv (Equiv.piSplitAt i fun _ => β) (fun v : ι → β => g (v i)) (fun p => g p.1) fun _ => rfl,
    ← univ_product_univ, expect_product]
  simp only [expect_const univ_nonempty]

theorem high_chance {e : Vec 5 Fq} {i : Fin (5 * 256)} {m : ℤ} (he : e i = m) (hm : |m| ≤ 196) :
    highChance (fun _ => e) i = (197 + m) / 2 ^ 20 := by
  obtain ⟨m0, m1⟩ := abs_le.1 hm
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = 1048379 - m := ⟨(1048379 - m).toNat, by omega⟩
  have point : ∀ j : Fin (1048575 + 1), (524288 - 196 ≤ (nonceAt j + e i).valMinAbs) ↔ a ≤ j.val := fun j => by
    have hj := j.2
    rw [centred_of (m := -524287 + j.val + m) (by rw [he, nonceAt]; push_cast; ring) (by omega) (by omega)]
    omega
  rw [highChance, boxInt, PMF.monad_map_eq_map, PMF.map_comp, measure_map_unif]
  simp only [Function.comp, modq_box, Set.mem_ofPred_eq, centred, Pi.add_apply, point]
  rw [expect_coord i fun j : Fin (1048575 + 1) => if a ≤ j.val then (1 : ℝ) else 0, expect_ite, card_ge, card_univ,
    Fintype.card_fin, Nat.cast_sub (by omega)]
  have : (a : ℝ) = 1048379 - m := by exact_mod_cast ha
  rw [this]
  push_cast
  ring

/-- Under a constant hash and the key part `s₁ = 1`, the chance of a failure on the high side at the first coefficient
differs by `2^-20` from the chance with no key, for every matrix. -/
theorem side_gap : ∃ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ ∀ (A : Mat) (mu : Bytes),
    |highChance (fun y => scale (cAt (fun _ => 0) mu (highBits (A.app y))) (modq s.1)) 0 - highChance (fun _ => 0) 0| =
      1 / 2 ^ 20 := by
  refine ⟨(Pi.single 0 1, 0), size_le_iff.2 fun i => ?_, size_le_iff.2 fun i => by simp, fun A mu => ?_⟩
  · by_cases h : i = 0 <;> simp [h]
  have hc : |sampleInBall 0 0| = 1 := by decide +kernel
  have he : scale (sampleInBall 0) (modq (Pi.single 0 1 : Vec 5 ℤ)) 0 = ((sampleInBall 0 0 : ℤ) : Fq) := by
    have d : (0 : Fin (5 * 256)).divNat = 0 := rfl
    have r : (0 : Fin (5 * 256)).modNat = 0 := rfl
    rw [scale, ringMul, d, r, sum_eq_single 0 (fun e _ h => ?_) fun h => absurd (mem_univ _) h]
    · have z : finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)) = 0 := rfl
      rw [z, if_pos le_rfl, sub_self, modq, Pi.single_eq_same, Int.cast_one, mul_one]
    · have z : finProdFinEquiv ((0 : Fin 5), e) ≠ 0 := fun z =>
        h (congrArg Prod.snd (finProdFinEquiv.injective (z.trans (show _ = finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)) from rfl))))
      rw [modq, Pi.single_eq_of_ne z, Int.cast_zero, mul_zero]
  show |highChance (fun _ => scale (sampleInBall 0) (modq (Pi.single 0 1 : Vec 5 ℤ))) 0 - _| = _
  rw [high_chance he (by omega), high_chance (m := 0) (by simp) (by simp), ← sub_div, abs_div]
  have : |(197 + ((sampleInBall 0 0 : ℤ) : ℝ)) - (197 + ((0 : ℤ) : ℝ))| = 1 := by
    rw [Int.cast_zero, add_zero, add_sub_cancel_left]; exact_mod_cast hc
  rw [this, abs_of_pos (by norm_num)]

end LowerBounds.Exact
