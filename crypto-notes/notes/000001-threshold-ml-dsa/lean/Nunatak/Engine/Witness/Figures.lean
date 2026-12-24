import Nunatak.Engine.Statement.Bound
import Nunatak.Engine.Proof.Facts.Sizes
/-! # The size of the bound on slips

Over a field of `2^256` elements and within the caps of `Minor`, the bound on slips is, up to `2^-114`, the parts of the two terms for keys and of
the term for the signers' weights that read the forger's calls. The figures of the pages follow, from both sides. -/
noncomputable section
namespace Nunatak.Engine.Figures
open Finset

/-- Caps on the counts that the small terms read, at or above those of `2^64` signatures in batches of 16 and `2^128` calls. -/
structure Minor (b : Budget) : Prop where
  runs : b.runs ≤ 2 ^ 64
  starts : b.starts ≤ 2 ^ 64
  requests : b.requests ≤ 2 ^ 65
  reads : b.reads ≤ 2 ^ 72
  parts : b.parts ≤ 2 ^ 72
  bodies : b.bodies ≤ 2 ^ 72
  names : b.names ≤ 2 ^ 129
  chain : b.chain ≤ 2 ^ 128

theorem deg_le (ns : ℕ) (h : ns ∈ range (slotCap + 1)) (k : ℕ) (hk : k ∈ range 5) : Check.deg ns k ≤ 60 := by
  obtain ⟨w1, w2, w3, w4⟩ := Facts.widths_le ns (Nat.lt_succ_iff.1 (mem_range.1 h))
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := mem_range.1 hk; omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [Check.deg] <;> omega

theorem roundSound_le (F : Field₂) (hF : Fintype.card F.E = 2 ^ 256) : roundSound F ≤ 62 / 2 ^ 256 := by
  have h : (range (slotCap + 1)).sup (fun ns => (range 5).sup (Check.deg ns)) ≤ 60 :=
    Finset.sup_le fun ns h => Finset.sup_le (deg_le ns h)
  unfold roundSound
  generalize (range (slotCap + 1)).sup (fun ns => (range 5).sup (Check.deg ns)) = d at h
  have h' : (d : ℝ) ≤ 60 := by exact_mod_cast h
  rw [hF]
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right h' (Nat.cast_nonneg _))) ?_
  norm_num

theorem hiddenSound_le (F : Field₂) (hF : Fintype.card F.E = 2 ^ 256) : (hiddenSound F).toReal ≤ 1 / 2 ^ 246 := by
  have h : hiddenSound F ≤ ((1 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) + ((300 : ℕ) : ENNReal) / ((2 ^ 256 - 2 ^ 16 : ℕ) : ENNReal) := by
    refine Finset.sup_le fun ns h => ?_
    have hs : ∑ k ∈ range 5, Check.deg ns k ≤ 300 := (sum_le_card_nsmul _ _ 60 (deg_le ns h)).trans (by simp)
    rw [Check.soundBound, hF, Nat.cast_one]
    exact add_le_add le_rfl (ENNReal.div_le_div_right (Nat.cast_le.2 hs) _)
  have f : ∀ a c : ℕ, c ≠ 0 → (a : ENNReal) / (c : ENNReal) ≠ ⊤ := fun a c hc =>
    ENNReal.div_ne_top (ENNReal.natCast_ne_top a) (Nat.cast_ne_zero.2 hc)
  have f₁ := f 1 (2 ^ 256) (by norm_num)
  have f₂ := f 300 (2 ^ 256 - 2 ^ 16) (by norm_num)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f₁, f₂⟩) h).trans ?_
  rw [ENNReal.toReal_add f₁ f₂, ENNReal.toReal_div, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  norm_num

set_option exponentiation.threshold 600 in
theorem dealer_le (q x y : ℝ) (q₀ : 0 ≤ q) (hq : q ≤ 2 ^ 128 + 36 * 2 ^ 72 + 18 * 2 ^ 129) (x₀ : 0 ≤ x) (hx : x ≤ 62 / 2 ^ 256)
    (y₀ : 0 ≤ y) (hy : y ≤ 2 / 2 ^ 256) :
    0 ≤ q * (x + 1 / 2 ^ 256 + y) + q ^ 2 * (2 / 2 ^ 512) ∧ q * (x + 1 / 2 ^ 256 + y) + q ^ 2 * (2 / 2 ^ 512) ≤ 1 / 2 ^ 115 := by
  refine ⟨by positivity, ?_⟩
  calc _ ≤ (2 ^ 128 + 36 * 2 ^ 72 + 18 * 2 ^ 129) * (62 / 2 ^ 256 + 1 / 2 ^ 256 + 2 / 2 ^ 256) +
        (2 ^ 128 + 36 * 2 ^ 72 + 18 * 2 ^ 129) ^ 2 * (2 / 2 ^ 512 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- The terms that grow with the product of asks and calls: keys twice, and the weights. -/
def leading (b : Budget) : ℝ := (10 * b.requests * b.keys + b.runs * b.weights) / 2 ^ 256

set_option exponentiation.threshold 600 in
/-- Within the caps, the bound on slips is the leading terms, up to `2^-114`. -/
theorem near (F : Field₂) (hF : Fintype.card F.E = 2 ^ 256) (b : Budget) (h : Minor b) :
    leading b ≤ slipBound F b ∧ slipBound F b ≤ leading b + 1 / 2 ^ 114 := by
  have r : (b.runs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h.runs
  have s : (b.starts : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h.starts
  have n : (b.requests : ℝ) ≤ 2 ^ 65 := by exact_mod_cast h.requests
  have e : (b.reads : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h.reads
  have p : (b.parts : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h.parts
  have o : (b.bodies : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h.bodies
  have m : (b.names : ℝ) ≤ 2 ^ 129 := by exact_mod_cast h.names
  have c : (b.chain : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h.chain
  have cE : (Fintype.card F.E : ℝ) = 2 ^ 256 := by rw [hF]; norm_num
  have hr := roundSound_le F hF
  have hr₀ : 0 ≤ roundSound F :=
    add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hh := hiddenSound_le F hF
  have hh₀ : 0 ≤ (hiddenSound F).toReal := ENNReal.toReal_nonneg
  have hd : 0 ≤ dealerTerm F b ∧ dealerTerm F b ≤ 1 / 2 ^ 115 := by
    have g : (1 : ℝ) / ((2 ^ 256 - 2 ^ 16 : ℕ) : ℝ) ≤ 2 / 2 ^ 256 := by norm_num
    have g₀ : (0 : ℝ) ≤ 1 / ((2 ^ 256 - 2 ^ 16 : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    simp only [dealerTerm]
    rw [cE, hF]
    refine dealer_le _ _ _ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) ?_ hr₀ hr g₀ g
    linarith
  have split : slipBound F b = leading b + (b.runs ^ 2 / 2 ^ 257 + b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512 +
      50 * b.requests ^ 2 / 2 ^ 256 + b.parts / 2 ^ 256 + b.bodies / 2 ^ 256 + b.runs * (hiddenSound F).toReal +
      2 * b.runs * b.reads / 2 ^ 256) + dealerTerm F b := by
    simp only [slipBound, kindBound, keyTerm, signerTerm, leading, cE]; ring
  rw [split]
  generalize (hiddenSound F).toReal = x at hh hh₀
  have lo : (0 : ℝ) ≤ b.runs ^ 2 / 2 ^ 257 + b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512 +
      50 * b.requests ^ 2 / 2 ^ 256 + b.parts / 2 ^ 256 + b.bodies / 2 ^ 256 + b.runs * x + 2 * b.runs * b.reads / 2 ^ 256 := by
    positivity
  have hi : (b.runs : ℝ) ^ 2 / 2 ^ 257 + b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512 +
      50 * b.requests ^ 2 / 2 ^ 256 + b.parts / 2 ^ 256 + b.bodies / 2 ^ 256 + b.runs * x + 2 * b.runs * b.reads / 2 ^ 256 ≤
      1 / 2 ^ 115 :=
    calc _ ≤ (2 ^ 64) ^ 2 / 2 ^ 257 + 2 ^ 129 * (65 * 2 ^ 129 + 64 * 2 ^ 64) / 2 ^ 512 +
          50 * (2 ^ 65) ^ 2 / 2 ^ 256 + 2 ^ 72 / 2 ^ 256 + 2 ^ 72 / 2 ^ 256 + 2 ^ 64 * (1 / 2 ^ 246) +
          2 * 2 ^ 64 * 2 ^ 72 / (2 ^ 256 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have two : (1 : ℝ) / 2 ^ 114 = 1 / 2 ^ 115 + 1 / 2 ^ 115 := by norm_num
  exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

/-- The batches of 16 attempts that `2^64` signatures take at 6.57 attempts each, rounded up. -/
def batches : ℕ := 657 * 2 ^ 60 / 100 + 1

/-- The budget of `R` asks to start or join, `n` asks to join, adopt or deal, `r` asks that read seeds and `2^128` calls in each class. -/
def budget (R n r : ℕ) : Budget :=
  { runs := R, starts := R, names := 2 ^ 128 + n, keys := 2 ^ 128, reads := r, parts := r, bodies := r, weights := 2 ^ 128,
    chain := 2 ^ 128, requests := n }

set_option exponentiation.threshold 1400 in
/-- **The figures, from both sides.** Over a field of `2^256` elements and at `2^128` calls in each class, the bound on slips lies between
`2^-65.65` and `2^-65.55` at `2^58` runs, `2^59` requests and `2^64` asks that read seeds. It lies between `2^-60.35` and `2^-60.25` at the counts
of `2^64` signatures in batches of 16: two runs, three requests and 80 asks that read seeds to a batch. There the two terms for keys alone
are below `2^-60.35`. Each line compares twentieth powers. -/
theorem sizes (F : Field₂) (hF : Fintype.card F.E = 2 ^ 256) :
    (1 / 2 ^ 1313 < slipBound F (budget (2 ^ 58) (2 ^ 59) (2 ^ 64)) ^ 20 ∧
      slipBound F (budget (2 ^ 58) (2 ^ 59) (2 ^ 64)) ^ 20 < 1 / 2 ^ 1311) ∧
    (1 / 2 ^ 1207 < slipBound F (budget (2 * batches) (3 * batches) (80 * batches)) ^ 20 ∧
      slipBound F (budget (2 * batches) (3 * batches) (80 * batches)) ^ 20 < 1 / 2 ^ 1205) ∧
    (2 * keyTerm (budget (2 * batches) (3 * batches) (80 * batches))) ^ 20 < 1 / 2 ^ 1207 := by
  have both : ∀ (b : Budget) (lo hi : ℝ), Minor b → lo < leading b ^ 20 → (leading b + 1 / 2 ^ 114) ^ 20 < hi →
      lo < slipBound F b ^ 20 ∧ slipBound F b ^ 20 < hi := fun b lo hi h h₁ h₂ => by
    obtain ⟨l, u⟩ := near F hF b h
    have z : 0 ≤ leading b := by unfold leading; positivity
    exact ⟨h₁.trans_le (pow_le_pow_left₀ z l 20), (pow_le_pow_left₀ (z.trans l) u 20).trans_lt h₂⟩
  refine ⟨both _ _ _ ?_ ?_ ?_, both _ _ _ ?_ ?_ ?_, ?_⟩
  · constructor <;> norm_num [budget]
  · norm_num [leading, budget]
  · norm_num [leading, budget]
  · constructor <;> norm_num [budget, batches]
  · norm_num [leading, budget, batches]
  · norm_num [leading, budget, batches]
  · norm_num [keyTerm, budget, batches]
end Nunatak.Engine.Figures
