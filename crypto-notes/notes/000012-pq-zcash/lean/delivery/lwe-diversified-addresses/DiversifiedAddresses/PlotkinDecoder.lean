import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Lemma 1 of the page: the encoder of the Reed-Muller code [256, 247, 4], its decoder, and the
theorem that the decoder returns the seed when every four errors sum to less than the modulus.
Words are functions on ℕ, of which a level of length n reads the indices below n. -/
open Finset

namespace PlotkinDecoder

abbrev Bit := ZMod 2

/-! ### The encoder and the decoder -/

/-- The length of a word at level k: 4, 8, ..., and 256 at k = 6. -/
def len (k : ℕ) : ℕ := 4 * 2 ^ k

/-- The number of seed bits that a word at level k carries: 1, 4, 11, ..., and 247 at k = 6. -/
def used : ℕ → ℕ
  | 0 => 1
  | k + 1 => used k + (len k - 1)

/-- The even-weight word of length n that carries the n - 1 bits of μ from position p. -/
def evenWord (μ : ℕ → Bit) (p n i : ℕ) : Bit :=
  if i < n - 1 then μ (p + i) else ∑ j ∈ range (n - 1), μ (p + j)

/-- The word (a + g | g), for a and g of length n. -/
def join (n : ℕ) (a g : ℕ → Bit) (i : ℕ) : Bit := if i < n then a i + g i else g (i - n)

/-- The encoder. -/
def encode (μ : ℕ → Bit) : ℕ → ℕ → Bit
  | 0 => fun _ => μ 0
  | k + 1 => join (len k) (encode μ k) (evenWord μ (used k) (len k))

/-- (-1)^b -/
noncomputable def sg (b : Bit) : ℝ := if b = 0 then 1 else -1

/-- φ: the lesser absolute value, negated if exactly one argument is negative. -/
noncomputable def phi (y z : ℝ) : ℝ := if (y < 0 ↔ z < 0) then min |y| |z| else -min |y| |z|

/-- 1 if and only if the argument is negative. -/
noncomputable def hard (y : ℝ) : Bit := if y < 0 then 1 else 0

/-- Fold an input of length 2n in half. -/
noncomputable def fold (n : ℕ) (L : ℕ → ℝ) (i : ℕ) : ℝ := phi (L i) (L (n + i))

open Classical in
/-- The first position below n of least |y i|. -/
noncomputable def weakest (n : ℕ) (y : ℕ → ℝ) : ℕ :=
  if h : ∃ i, i < n ∧ ∀ j < n, |y i| ≤ |y j| then Nat.find h else 0

/-- Hard decisions, with the weakest one flipped if their weight is odd. -/
noncomputable def decideEven (n : ℕ) (y : ℕ → ℝ) (i : ℕ) : Bit :=
  hard (y i) + if i = weakest n y then ∑ j ∈ range n, hard (y j) else 0

/-- The decoder at level k: the word that it settles on, and the seed bits that it outputs. -/
noncomputable def decode : ℕ → (ℕ → ℝ) → (ℕ → Bit) × (ℕ → Bit)
  | 0, L => (fun _ => hard (L 0 + L 1 + L 2 + L 3), fun _ => hard (L 0 + L 1 + L 2 + L 3))
  | k + 1, L =>
    let n := len k
    let lower := decode k (fold n L)
    let g := decideEven n fun i => L (n + i) + sg (lower.1 i) * L i
    (join n lower.1 g, fun p => if p < used k then lower.2 p else g (p - used k))

theorem len_six : len 6 = 256 := by decide
theorem used_six : used 6 = 247 := by decide

/-! ### Signs -/

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide
@[simp] theorem sg_zero : sg 0 = 1 := by simp [sg]
@[simp] theorem sg_one : sg 1 = -1 := by simp [sg]
theorem one_add_one : (1 + 1 : Bit) = 0 := by decide
theorem sg_add (a b : Bit) : sg (a + b) = sg a * sg b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [one_add_one]
theorem abs_sg_mul (a : Bit) (x : ℝ) : |sg a * x| = |x| := by
  rcases bit_cases a with rfl | rfl <;> simp

theorem hard_right {c : Bit} {x : ℝ} (hx : 0 < sg c * x) : hard x = c := by
  rcases bit_cases c with rfl | rfl
  · have : 0 < x := by simpa using hx
    simp [hard, not_lt.2 this.le]
  · have : x < 0 := by simpa using hx
    simp [hard, this]

theorem min_le_phi (a b : ℝ) : min a b ≤ phi a b := by
  unfold phi
  split_ifs with h
  · exact min_le_min (le_abs_self a) (le_abs_self b)
  · rcases lt_or_ge a 0 with ha | ha
    · have := min_le_left |a| |b|; have := min_le_left a b; have := abs_of_neg ha; linarith
    · have hb : b < 0 := by
        by_contra hb; exact h ⟨fun x => absurd x (not_lt.2 ha), fun x => absurd x hb⟩
      have := min_le_right |a| |b|; have := min_le_right a b; have := abs_of_neg hb; linarith

theorem phi_comm (a b : ℝ) : phi a b = phi b a := by simp only [phi, min_comm, iff_comm]

theorem phi_neg_left (a b : ℝ) : phi (-a) b = -phi a b := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · by_cases hb : b < 0 <;> simp [phi, h, hb, not_lt.2 h.le]
  · simp [phi]
  · by_cases hb : b < 0 <;> simp [phi, h, hb, not_lt.2 h.le]

theorem phi_sg (s t : Bit) (a b : ℝ) : phi (sg s * a) (sg t * b) = sg (s + t) * phi a b := by
  have hr : ∀ a b : ℝ, phi a (-b) = -phi a b := fun a b => by rw [phi_comm, phi_neg_left, phi_comm]
  rcases bit_cases s with rfl | rfl <;> rcases bit_cases t with rfl | rfl <;>
    simp [phi_neg_left, hr, one_add_one]

/-! ### The steps -/

/-- Every four values at distinct indices below n have a positive sum. -/
def FourPos (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    0 < x i + x j + x k + x l

theorem fourPos_fold {n : ℕ} {a g : ℕ → Bit} {L : ℕ → ℝ}
    (h : FourPos (n + n) fun i => sg (join n a g i) * L i) :
    FourPos n fun i => sg (a i) * fold n L i := by
  have key : ∀ i < n, ∃ i', (i' = i ∨ i' = n + i) ∧ sg (join n a g i') * L i' ≤ sg (a i) * fold n L i := by
    intro i hi
    have e : sg (a i) * fold n L i = phi (sg (join n a g i) * L i) (sg (join n a g (n + i)) * L (n + i)) := by
      rw [phi_sg, fold]
      have : join n a g i + join n a g (n + i) = a i := by
        simp only [join, hi, if_true, Nat.not_lt.2 (Nat.le_add_right n i), if_false, Nat.add_sub_cancel_left]
        generalize a i = s; generalize g i = t; revert s t; decide
      rw [this]
    have m := min_le_phi (sg (join n a g i) * L i) (sg (join n a g (n + i)) * L (n + i))
    rw [← e] at m
    rcases min_le_iff.1 m with m | m
    · exact ⟨i, Or.inl rfl, m⟩
    · exact ⟨n + i, Or.inr rfl, m⟩
  intro i hi j hj k hk l hl h1 h2 h3 h4 h5 h6
  obtain ⟨i', ei, bi⟩ := key i hi
  obtain ⟨j', ej, bj⟩ := key j hj
  obtain ⟨k', ek, bk⟩ := key k hk
  obtain ⟨l', el, bl⟩ := key l hl
  have := h i' (by omega) j' (by omega) k' (by omega) l' (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simp only at this ⊢
  linarith

theorem weakest_spec {n : ℕ} (hn : 0 < n) (y : ℕ → ℝ) :
    weakest n y < n ∧ ∀ j < n, |y (weakest n y)| ≤ |y j| := by
  have h : ∃ i, i < n ∧ ∀ j < n, |y i| ≤ |y j| := by
    obtain ⟨i, hi, hm⟩ := exists_min_image (range n) (fun i => |y i|) ⟨0, mem_range.2 hn⟩
    exact ⟨i, mem_range.1 hi, fun j hj => hm j (mem_range.2 hj)⟩
  classical
  rw [weakest, dif_pos h]
  convert Nat.find_spec h

theorem decideEven_right {n : ℕ} (hn : 0 < n) {g : ℕ → Bit} {y : ℕ → ℝ} (hg : ∑ i ∈ range n, g i = 0)
    (h : ∀ i < n, ∀ j < n, i ≠ j → 0 < sg (g i) * y i + sg (g j) * y j) :
    ∀ i < n, decideEven n y i = g i := by
  obtain ⟨hw, hmin⟩ := weakest_spec hn y
  have off : ∀ j < n, j ≠ weakest n y → hard (y j) = g j := fun j hj hne => by
    refine hard_right (not_le.1 fun h2 => ?_)
    have h1 := h j hj _ hw hne
    have h3 := hmin j hj
    rw [← abs_sg_mul (g (weakest n y)), ← abs_sg_mul (g j) (y j), abs_of_nonpos h2] at h3
    have := le_abs_self (sg (g (weakest n y)) * y (weakest n y))
    linarith
  intro i hi
  by_cases e : i = weakest n y
  · have mi := mem_range.2 hi
    rw [← add_sum_erase _ _ mi] at hg
    rw [decideEven, if_pos e, ← add_sum_erase _ _ mi,
      sum_congr rfl fun j hj => off j (mem_range.1 (mem_of_mem_erase hj)) (e ▸ ne_of_mem_erase hj)]
    generalize (∑ x ∈ (range n).erase i, g x) = s at hg ⊢
    generalize g i = a at hg ⊢
    generalize hard (y i) = b
    revert a b s; decide
  · simp [decideEven, e, off i hi e]

theorem evenWord_sum (μ : ℕ → Bit) (p : ℕ) {n : ℕ} (hn : 0 < n) : ∑ i ∈ range n, evenWord μ p n i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_congr rfl fun i hi => show evenWord μ p (m + 1) i = μ (p + i) by
    simp [evenWord, mem_range.1 hi]]
  simp only [evenWord, Nat.add_sub_cancel, lt_irrefl, if_false]
  generalize (∑ x ∈ range m, μ (p + x)) = s
  revert s; decide

theorem decode_right (μ : ℕ → Bit) : ∀ (k : ℕ) (L : ℕ → ℝ),
    FourPos (len k) (fun i => sg (encode μ k i) * L i) →
    (∀ i < len k, (decode k L).1 i = encode μ k i) ∧ ∀ p < used k, (decode k L).2 p = μ p
  | 0, L, h => by
    have h0 := h 0 (by decide) 1 (by decide) 2 (by decide) 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have : hard (L 0 + L 1 + L 2 + L 3) = μ 0 := hard_right (by simp only [encode] at h0; linarith)
    refine ⟨fun i _ => this, fun p hp => ?_⟩
    obtain rfl : p = 0 := by simpa [used] using hp
    exact this
  | k + 1, L, h => by
    have hn : 0 < len k := by unfold len; positivity
    have two : len (k + 1) = len k + len k := by unfold len; ring
    rw [two] at h ⊢
    obtain ⟨ih1, ih2⟩ := decode_right μ k (fold (len k) L) (fourPos_fold h)
    have hg := decideEven_right hn (y := fun i => L (len k + i) + sg ((decode k (fold (len k) L)).1 i) * L i)
      (evenWord_sum μ (used k) hn) fun i hi j hj hij => by
        have := h i (by omega) (len k + i) (by omega) j (by omega) (len k + j) (by omega) (by omega) hij
          (by omega) (by omega) (by omega) (by omega)
        simp only [encode, join, hi, hj, if_true, Nat.not_lt.2 (Nat.le_add_right _ _), if_false,
          Nat.add_sub_cancel_left, sg_add] at this
        rw [ih1 i hi, ih1 j hj]
        linarith
    constructor
    · intro i hi
      simp only [decode, encode, join]
      split_ifs with c
      · rw [ih1 i c, hg i c]
      · exact hg _ (by omega)
    · intro p hp
      simp only [decode]
      simp only [used] at hp
      split_ifs with c
      · exact ih2 p c
      · rw [hg _ (by omega), evenWord, if_pos (by omega)]
        congr 1; omega

/-- The signed input is at least q - 4|ζ|. -/
theorem input_lower {q z ζ : ℝ} {n : ℤ} (hq : 0 < q) (c : Bit) (hz : |z| ≤ q / 2)
    (h : z = q / 2 * c.val + ζ + q * n) : q - 4 * |ζ| ≤ sg c * (q - 4 * |z|) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have e1 := le_abs_self ζ; have e2 := neg_abs_le ζ
  have e3 := le_abs_self z; have e4 := neg_abs_le z
  have lo : n < 0 → q * n ≤ -q := fun hn => by
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith
  rcases bit_cases c with rfl | rfl
  · simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add] at h
    rw [sg_zero]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have := lo hn; linarith
    · simp at h; simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have : q ≤ q * n := by nlinarith
      linarith
  · rw [show ((1 : Bit).val : ℝ) = 1 by rw [show (1 : Bit).val = 1 by decide]; simp] at h
    rw [sg_one]
    rcases lt_or_ge n 0 with hn | hn
    · have := lo hn; linarith
    · have : (0 : ℝ) ≤ q * n := mul_nonneg hq.le (by exact_mod_cast hn)
      linarith

/-! ### Lemma 1 -/

/-- Let z ≡ (q/2) C(μ) + ζ modulo q, with z centered. If the |ζ i| at every four distinct indices sum
to less than q, the decoder returns the 247 bits of μ from the input q - 4|z|. -/
theorem decoder_correct (q : ℝ) (μ : ℕ → Bit) (z ζ : ℕ → ℝ)
    (hz : ∀ i < 256, |z i| ≤ q / 2 ∧ ∃ n : ℤ, z i = q / 2 * (encode μ 6 i).val + ζ i + q * n)
    (hζ : ∀ S ⊆ range 256, S.card = 4 → ∑ i ∈ S, |ζ i| < q) :
    ∀ p < 247, (decode 6 fun i => q - 4 * |z i|).2 p = μ p := by
  have hq : 0 < q := lt_of_le_of_lt (sum_nonneg fun i _ => abs_nonneg (ζ i))
    (hζ (range 4) (range_subset_range.2 (by norm_num)) (card_range 4))
  refine (decode_right μ 6 _ ?_).2
  intro i hi j hj k hk l hl h1 h2 h3 h4 h5 h6
  rw [len_six] at hi hj hk hl
  have b : ∀ i < 256, q - 4 * |ζ i| ≤ sg (encode μ 6 i) * (q - 4 * |z i|) := fun i hi => by
    obtain ⟨c, n, e⟩ := hz i hi
    exact input_lower hq _ c e
  have s := hζ {i, j, k, l} (by simp [insert_subset_iff, hi, hj, hk, hl])
    (by simp [card_insert_of_notMem, h1, h2, h3, h4, h5, h6])
  rw [sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]), sum_pair h6] at s
  have := b i hi; have := b j hj; have := b k hk; have := b l hl
  simp only
  linarith

/-- The hypotheses hold with one error of 0.4 q and all the others at 0.19 q, for the zero seed. -/
theorem hypotheses_hold (q : ℝ) (hq : 0 < q) :
    let ζ : ℕ → ℝ := fun i => if i = 0 then 0.4 * q else 0.19 * q
    (∀ i < 256, |ζ i| ≤ q / 2 ∧ ∃ n : ℤ, ζ i = q / 2 * (encode (fun _ => 0) 6 i).val + ζ i + q * n) ∧
      ∀ S ⊆ range 256, S.card = 4 → ∑ i ∈ S, |ζ i| < q := by
  intro ζ
  have zero : ∀ k i, encode (fun _ => 0) k i = 0 := by
    intro k; induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; simp [encode, join, evenWord, ih]
  have pos : ∀ i, |ζ i| = 0.19 * q + if i = 0 then 0.21 * q else 0 := fun i => by
    simp only [ζ]; split_ifs
    · rw [abs_of_pos (by positivity)]; ring
    · rw [abs_of_pos (by positivity)]; ring
  refine ⟨fun i _ => ⟨?_, 0, by simp [zero]⟩, fun S _ hS => ?_⟩
  · rw [pos]; split_ifs <;> linarith
  · simp only [pos, sum_add_distrib, sum_const, hS, sum_ite_eq', nsmul_eq_mul]
    split_ifs <;> push_cast <;> linarith

/-- At level 0 the threshold is tight: four errors of just over q/4 turn the repeated bit. -/
theorem threshold_tight (q e : ℝ) (hq : 0 < q) (he : 0 < e) :
    (decode 0 fun _ => q - 4 * |q / 4 + e|).2 0 ≠ encode (fun _ => 0) 0 0 := by
  have : q - 4 * |q / 4 + e| < 0 := by rw [abs_of_pos (by positivity)]; linarith
  simp only [decode, encode, hard]
  rw [if_pos (by linarith)]
  decide

/-- The encoder agrees with the programs on the second seed of the test vectors for D87. -/
theorem encode_vector : ∀ i < 256,
    encode (fun p => (0x14949494949494949494949494949494949494949494949494949494949494 / 2 ^ p : ℕ)) 6 i
      = (0x94949494949494949494949494949494dedededededededefbfbfbfb6969a00a / 2 ^ i : ℕ) := by
  decide +kernel

#print axioms decoder_correct
#print axioms encode_vector
end PlotkinDecoder
