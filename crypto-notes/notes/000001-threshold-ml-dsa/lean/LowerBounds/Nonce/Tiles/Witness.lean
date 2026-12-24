import LowerBounds.Nonce.Tiles.Proof
/-! # Witness and controls

A window on a box is an exact test that meets the bound for products with equality. Under the challenge 1, a box meets the
bound for any tile with equality. A test that always passes is not free of the key, and passes more than the core allows. -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Nonce.Tiles.Witness
open Common Classical Finset
open scoped ENNReal
variable {n : ℕ}

/-- The box of side `w` with corner `a`. -/
def cube (n : ℕ) (a : ℤ) (w : ℕ) : Finset (Vec n ℤ) := Fintype.piFinset fun _ => Ico a (a + w)
theorem card_cube (a w) : #(cube n a w) = w ^ (n * 256) := by simp [cube]

theorem ball_sum {c : Fin 256 → ℤ} (hc : c ∈ Ball) : ∑ k, |c k| ≤ (49 : ℕ) := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hc
  rw [← h2, card_filter]
  push_cast
  refine sum_le_sum fun k _ => ?_
  have : c k = -1 ∨ c k = 0 ∨ c k = 1 := by simpa using Fintype.mem_piFinset.1 h1 k
  rcases this with h | h | h <;> simp [h]

theorem lifts {c : Fin 256 → ℤ} {b w : ℕ} (hc : ∑ k, |c k| ≤ b) {z s : Vec n ℤ} (hz : z ∈ cube n (4 * b) w)
    (hs : size s ≤ 4) : z + scale c s ∈ cube n 0 (w + 8 * b) := Fintype.mem_piFinset.2 fun i => by
  have := mem_Ico.1 (Fintype.mem_piFinset.1 hz i)
  have := size_le_iff.1 ((size_scale_le hc s).trans (Nat.mul_le_mul_left b hs)) i
  simp only [mem_Ico, Pi.add_apply]; omega

/-- The attempt passes when the released point lies in the inner box. -/
def window (n w : ℕ) (c : Fin 256 → ℤ) : Test n :=
  ⟨cube n 0 (w + 392), c, fun s x => ind (x - scale c s ∈ cube n 196 w), fun _ _ => ind_le_one _⟩

theorem window_meets (n w : ℕ) {c : Fin 256 → ℤ} (hc : c ∈ Ball) : (window n w c).KeyFree ∧
    #(core (window n w c).tile c) = w ^ (n * 256) ∧
    (window n w c).rate 0 = (w ^ (n * 256) : ℕ) / ((w + 392) ^ (n * 256) : ℕ) := by
  have l : ∀ z ∈ cube n 196 w, ∀ s, size s ≤ 4 → z + scale c s ∈ cube n 0 (w + 392) := fun z hz s hs =>
    lifts (b := 49) (ball_sum hc) hz hs
  have sub : cube n 196 w ⊆ cube n 0 (w + 392) := fun z hz => by simpa [scale_zero] using l z hz 0 (by simp [size_zero])
  refine ⟨fun s s' hs hs' => funext fun z => ?_, le_antisymm ?_ ?_, ?_⟩
  · simp only [Test.shown, window, add_sub_cancel_right]
    by_cases hz : z ∈ cube n 196 w
    · rw [if_pos (l z hz s hs), if_pos (l z hz s' hs')]
    · simp [ind_neg hz]
  · refine (productTiles n (fun _ => Ico 0 (0 + (w + 392 : ℕ))) c hc).trans_eq ?_
    rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, Nat.add_sub_cancel, prod_const, card_univ, Fintype.card_fin]
  · exact (card_cube 196 w).ge.trans (card_le_card fun z hz => mem_filter.2 ⟨sub hz, l z hz⟩)
  · simp only [Test.rate, window, scale_zero, sub_zero, ind, card_cube]
    rw [← card_cube 196 w, sum_boole, filter_mem_eq_inter, inter_eq_right.2 sub]

/-- Under the challenge 1 a box of side `w + 8` has a core of at least `w^m` points, which is the bound at `ρ = w + 8`. -/
theorem any_tile_met (n w : ℕ) : (#(cube n 0 (w + 8)) : ℝ) * max (1 - 8 / ((w + 8 : ℕ) : ℝ)) 0 ^ (n * 256) ≤
    #(core (cube n 0 (w + 8)) (Pi.single 0 1)) := by
  have l : ∀ z ∈ cube n 4 w, ∀ s, size s ≤ 4 → z + scale (Pi.single 0 1) s ∈ cube n 0 (w + 8) := fun z hz s hs =>
    lifts (b := 1) (by rw [Fintype.sum_eq_single 0 fun k hk => by simp [hk]]; simp) hz hs
  have : #(cube n 4 w) ≤ #(core (cube n 0 (w + 8)) (Pi.single 0 1)) := card_le_card fun z hz =>
    mem_filter.2 ⟨by simpa [scale_zero] using l z hz 0 (by simp [size_zero]), l z hz⟩
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 this)
  rw [card_cube, card_cube, max_eq_left (by rw [sub_nonneg, div_le_one (by positivity)]; simp)]
  push_cast
  rw [← mul_pow]; congr 1; field_simp; ring

/-- A test that rejects nothing, on a box of side 392. -/
def always (c : Fin 256 → ℤ) : Test 1 := ⟨cube 1 0 392, c, fun _ _ => 1, fun _ _ => le_rfl⟩
/-- Control: it always passes, though the core is empty. -/
theorem key_free_needed {c : Fin 256 → ℤ} (hc : c ∈ Ball) :
    (always c).rate 0 = 1 ∧ #(core (always c).tile c) = 0 := by
  refine ⟨?_, Nat.le_zero.1 ?_⟩
  · simp only [Test.rate, always, sum_const, nsmul_eq_mul, mul_one, card_cube]
    exact ENNReal.div_self (by simp) (by simp)
  · refine (productTiles 1 (fun _ => Ico 0 (0 + (392 : ℕ))) c hc).trans_eq ?_
    rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, Nat.sub_self, prod_const, card_univ, Fintype.card_fin]
    exact zero_pow (by norm_num)

end LowerBounds.Nonce.Tiles.Witness
