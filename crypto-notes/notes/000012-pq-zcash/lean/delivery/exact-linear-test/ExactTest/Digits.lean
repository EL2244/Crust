import Mathlib

/-! The digits top, low of a value of Z_q. -/
open Finset
open scoped Classical
namespace ExactLinearTest

/-- Probability of A given B, for the uniform law on a finite type. -/
noncomputable def cond {Ω : Type*} [Fintype Ω] (A B : Ω → Prop) : ℚ :=
  (#{ω | A ω ∧ B ω} : ℚ) / #{ω | B ω}

/-- Probability of A, for the uniform law on a finite type. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (A : Ω → Prop) : ℚ :=
  (#{ω | A ω} : ℚ) / Fintype.card Ω

theorem prob_eq {Ω : Type*} [Fintype Ω] (A : Ω → Prop) [DecidablePred A] :
    prob A = (#{ω | A ω} : ℚ) / Fintype.card Ω := by unfold prob; congr!

theorem cond_eq {Ω : Type*} [Fintype Ω] (A B : Ω → Prop) [DecidablePred fun ω => A ω ∧ B ω]
    [DecidablePred B] : cond A B = (#{ω | A ω ∧ B ω} : ℚ) / #{ω | B ω} := by unfold cond; congr!

variable (p q : ℕ)

/-- up(y) = round(q y / p), for 0 ≤ y < p. -/
def up (y : ZMod p) : ℤ := round ((q : ℚ) * y.val / p)
/-- top(w) = round(p w / q) mod p. -/
def top (w : ZMod q) : ZMod p := ((round ((p : ℚ) * w.val / q) : ℤ) : ZMod p)
/-- low(w) = w - up(top(w)), centred. -/
def low (w : ZMod q) : ℤ := (w - (up p q (top p q w) : ZMod q)).valMinAbs
/-- w is inner if |low w| ≤ q/2p - 2. -/
def Inner (w : ZMod q) : Prop := |(low p q w : ℚ)| ≤ (q : ℚ) / (2 * p) - 2
/-- The integers l with |l| ≤ q/2p - 2 (see mem_rng). -/
def rng : Finset ℤ := Icc (-⌊(q : ℚ) / (2 * p) - 2⌋) ⌊(q : ℚ) / (2 * p) - 2⌋
/-- up(y) + l in Z_q. -/
def join (y : ZMod p) (l : ℤ) : ZMod q := (up p q y : ZMod q) + (l : ZMod q)

variable {p q}

theorem mem_rng {l : ℤ} : l ∈ rng p q ↔ |(l : ℚ)| ≤ (q : ℚ) / (2 * p) - 2 := by
  rw [rng, mem_Icc, ← abs_le, Int.le_floor]; push_cast; rfl

theorem inner_iff {w : ZMod q} : Inner p q w ↔ low p q w ∈ rng p q := mem_rng.symm

theorem up_err (y : ZMod p) : |(up p q y : ℚ) - (q : ℚ) * y.val / p| ≤ 1 / 2 := by
  rw [abs_sub_comm]; exact abs_sub_round _

theorem up_zero : up p q 0 = 0 := by simp [up]

/-- low takes more than q/p - 5 values. -/
theorem card_rng (hp : 0 < p) (h5 : 5 * p < q) : (q : ℚ) / p - 5 < #(rng p q) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h5' : (5 : ℚ) * p < q := by exact_mod_cast h5
  set x : ℚ := (q : ℚ) / (2 * p) - 2 with hx
  have h2 : (q : ℚ) / p = 2 * (x + 2) := by rw [hx]; field_simp; ring
  have h3 : (5 : ℚ) < (q : ℚ) / p := by rw [lt_div_iff₀ hp']; exact h5'
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 := Int.lt_floor_add_one x
  have hc : ((#(rng p q) : ℕ) : ℤ) = 2 * ⌊x⌋ + 1 := by
    rw [rng, ← hx, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hc' : ((#(rng p q) : ℕ) : ℚ) = 2 * (⌊x⌋ : ℚ) + 1 := by exact_mod_cast hc
  rw [hc', h2]; linarith

theorem card_rng' (hp : 0 < p) (h5 : 5 * p < q) : (q : ℚ) - 5 * p < p * #(rng p q) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h := mul_lt_mul_of_pos_left (card_rng hp h5) hp'
  have : (p : ℚ) * ((q : ℚ) / p - 5) = q - 5 * p := by field_simp
  linarith

theorem rng_pos (hp : 0 < p) (h5 : 5 * p < q) : 0 < #(rng p q) := by
  have h := card_rng' hp h5
  have h5' : (5 : ℚ) * p < q := by exact_mod_cast h5
  rcases Nat.eq_zero_or_pos #(rng p q) with h0 | h0
  · rw [h0] at h; simp at h; linarith
  · exact h0

theorem join_top_low (w : ZMod q) : join p q (top p q w) (low p q w) = w := by
  simp [join, low]

theorem round_eq_of_lt {x : ℚ} {n : ℤ} (h : |x - n| < 1 / 2) : round x = n := by
  have h1 := abs_sub_round x
  have h2 : |((round x - n : ℤ) : ℚ)| < 1 := by
    push_cast; rw [abs_lt] at *; rw [abs_le] at h1; constructor <;> linarith [h.1, h.2, h1.1, h1.2]
  have h3 : |round x - n| < 1 := by exact_mod_cast h2
  rw [Int.abs_lt_one_iff] at h3; omega

theorem top_join (hp : 0 < p) (h5 : 5 * p < q) (y : ZMod p) {l : ℤ} (hl : l ∈ rng p q) :
    top p q (join p q y l) = y := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero q := ⟨by omega⟩
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [mem_rng] at hl
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ (up p q y + l) - ((join p q y l).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [join]
  have hv : ((join p q y l).val : ℚ) = up p q y + l - q * c := by
    have : ((join p q y l).val : ℤ) = up p q y + l - q * c := by linarith
    exact_mod_cast this
  have he := up_err (q := q) y
  have hr : round ((p : ℚ) * (join p q y l).val / q) = (y.val : ℤ) - p * c := by
    apply round_eq_of_lt
    have e : (p : ℚ) * (join p q y l).val / q - (((y.val : ℤ) - p * c : ℤ) : ℚ)
        = (p / q) * (((up p q y : ℚ) - q * y.val / p) + l) := by
      rw [hv, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (div_pos hp' hq')]
    have h1 : |((up p q y : ℚ) - q * y.val / p) + l| < q / (2 * p) := by
      have := abs_add_le ((up p q y : ℚ) - q * y.val / p) (l : ℚ); linarith
    calc _ < (p / q : ℚ) * (q / (2 * p)) := mul_lt_mul_of_pos_left h1 (div_pos hp' hq')
      _ = 1 / 2 := by field_simp
  rw [top, hr]; simp

theorem low_join (hp : 0 < p) (h5 : 5 * p < q) (y : ZMod p) {l : ℤ} (hl : l ∈ rng p q) :
    low p q (join p q y l) = l := by
  have : NeZero q := ⟨by omega⟩
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (0 : ℚ) ≤ q := by positivity
  rw [low, top_join hp h5 y hl, join, add_sub_cancel_left, ZMod.valMinAbs_spec]
  rw [mem_rng, abs_le] at hl
  have h1 : (q : ℚ) / (2 * p) ≤ q / 2 := div_le_div_of_nonneg_left hq' (by norm_num) (by linarith)
  refine ⟨rfl, ?_, ?_⟩
  · have : -(q : ℚ) < l * 2 := by linarith [hl.1]
    exact_mod_cast this
  · have : (l : ℚ) * 2 ≤ q := by linarith [hl.2]
    exact_mod_cast this

/-- (y, l) ↦ up(y) + l is injective on the inner range. -/
theorem join_inj (hp : 0 < p) (h5 : 5 * p < q) {y y' : ZMod p} {l l' : ℤ} (hl : l ∈ rng p q)
    (hl' : l' ∈ rng p q) (h : join p q y l = join p q y' l') : y = y' ∧ l = l' :=
  ⟨by rw [← top_join hp h5 y hl, h, top_join hp h5 y' hl'],
   by rw [← low_join hp h5 y hl, h, low_join hp h5 y' hl']⟩

theorem card_digits [NeZero p] [NeZero q] (h5 : 5 * p < q) (A : Finset (ZMod p)) (B : Finset ℤ)
    (hB : B ⊆ rng p q) :
    #{w : ZMod q | (top p q w ∈ A ∧ low p q w ∈ B) ∧ Inner p q w} = #A * #B := by
  have hp := NeZero.pos p
  rw [← card_product]
  refine card_nbij' (fun w => (top p q w, low p q w)) (fun x => join p q x.1 x.2) ?_ ?_ ?_ ?_
  · intro w hw; simp at hw ⊢; exact hw.1
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe] at hx
    simp [inner_iff, top_join hp h5 x.1 (hB hx.2), low_join hp h5 x.1 (hB hx.2), hx.1, hx.2, hB hx.2]
  · intro w _; exact join_top_low w
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe] at hx
    simp [top_join hp h5 x.1 (hB hx.2), low_join hp h5 x.1 (hB hx.2)]

theorem card_inner [NeZero p] [NeZero q] (h5 : 5 * p < q) :
    #{w : ZMod q | Inner p q w} = p * #(rng p q) := by
  have h := card_digits h5 (univ : Finset (ZMod p)) (rng p q) subset_rfl
  simpa [inner_iff, ZMod.card] using h

/-- **Independence of the digits.** Given that a uniform w is inner, top and low are independent and uniform. -/
theorem digits_indep [NeZero p] [NeZero q] (h5 : 5 * p < q) (A : Finset (ZMod p)) (B : Finset ℤ)
    (hB : B ⊆ rng p q) :
    cond (fun w : ZMod q => top p q w ∈ A ∧ low p q w ∈ B) (Inner p q)
      = (#A / p) * (#B / #(rng p q)) := by
  have h1 := card_digits h5 A B hB
  have h2 := card_inner (p := p) (q := q) h5
  unfold cond
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← h1, ← h2]
  congr!

end ExactLinearTest
