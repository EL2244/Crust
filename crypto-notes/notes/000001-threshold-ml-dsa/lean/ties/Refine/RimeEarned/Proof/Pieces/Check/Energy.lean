import Refine.RimeEarned.Proof.Pieces.Check.Words
import Refine.RimeEarned.Proof.Accept
/-! # The energy of a sample in a lane -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {ρ : Row} {X : ℕ → ℤ}
theorem good_within {x} (h : Checked x ρ) (hX : ρ.Good X) : Within (256 * 11) (2 ^ 18) (ρ.rounded X) := fun p hp => by
  have nb := (reads h).snb
  rw [good_iff h] at hX
  have a : (2 : ℤ) ^ ρ.nb1 ≤ 2 ^ 18 := pow_le_pow_right₀ (by norm_num) nb.2
  have b : (2 : ℤ) ^ ρ.nb2 ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) nb.1
  rw [abs_le]; push_cast
  by_cases q : p < 1280
  · have := hX.1 p q; omega
  · have := hX.2.1 (p - 1280) (by omega)
    rw [show 1280 + (p - 1280) = p by omega] at this; omega
theorem rot_comm (c y : ℕ → ℤ) {u : ℕ} (hu : u < 256) : ∑ b ∈ range 256, rot c u b * y b = ∑ e ∈ range 256, c e * rot y u e := by
  refine sum_nbij' (fun b => if b ≤ u then u - b else 256 + u - b) (fun b => if b ≤ u then u - b else 256 + u - b) ?_ ?_ ?_ ?_ ?_ <;>
    intro b hb <;> have := mem_range.1 hb
  · rw [mem_range]; split_ifs <;> omega
  · rw [mem_range]; split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · unfold rot
    by_cases q : b ≤ u
    · simp only [if_pos q, if_pos (show u - b ≤ u by omega), show u - (u - b) = b by omega]
    · simp only [if_neg q, if_neg (show ¬ 256 + u - b ≤ u by omega), show 256 + u - (256 + u - b) = b by omega]; ring
theorem listed_sum (v : List U8) (p : ℕ → Prop) [DecidablePred p] (h : nats v = ((List.range 256).filter (p ·)).map (255 - ·)) (F : ℕ → ℤ) :
    (v.map fun b => F b.val).sum = ∑ e ∈ range 256, if p e then F (255 - e) else 0 := by
  have : (v.map fun b => F b.val) = (nats v).map F := by simp [nats]
  rw [this, h, List.map_map, ← sum_filter, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  exact sum_congr (by ext e; simp) fun _ _ => rfl
/-- On a table of a short polynomial the sum in a window is a coefficient of the product. -/
theorem mixed_eq {m t x y k} (h : IsDrawn m x y) (hX : Within (256 * 11) (2 ^ 18) X) {l u : ℕ} (hl : l < 6) (hu : u < 256)
    (ht : ∀ j < 512, cell t j k ≡ (if j < 256 then -X (1280 + 256 * l + j) else X (1280 + 256 * l + (j - 256))) [ZMOD 2 ^ 32]) :
    mixed t x u k = times y.1 X (1280 + (256 * l + u)) := by
  have b := abs_le.1 (times_within h.ball hX (1280 + (256 * l + u)) (by omega))
  have e : times y.1 X (1280 + (256 * l + u)) = ∑ e ∈ range 256, co y.1 e * rot (fun j => X (1280 + 256 * l + j)) u e := by
    rw [← rot_comm _ _ hu, times, show (1280 + (256 * l + u)) % 256 = u by omega, show (1280 + (256 * l + u)) / 256 = 5 + l by omega]
    exact sum_congr rfl fun j _ => by rw [show 256 * (5 + l) + j = 1280 + 256 * l + j by ring]; rfl
  have m : (x.plus.val.map fun b => cell t (u + 1 + b.val) k).sum - (x.minus.val.map fun b => cell t (u + 1 + b.val) k).sum ≡
      times y.1 X (1280 + (256 * l + u)) [ZMOD 2 ^ 32] := by
    rw [listed_sum _ _ h.plus fun b => cell t (u + 1 + b) k, listed_sum _ _ h.minus fun b => cell t (u + 1 + b) k, ← sum_sub_distrib, e]
    refine Int.ModEq.sum fun e he => ?_
    have he := mem_range.1 he
    have c : cell t (u + 1 + (255 - e)) k ≡ rot (fun j => X (1280 + 256 * l + j)) u e [ZMOD 2 ^ 32] := by
      refine (ht _ (by omega)).trans (congrArg (· % _) ?_)
      unfold rot
      by_cases q : e ≤ u
      · rw [if_pos q, if_neg (by omega), show u + 1 + (255 - e) - 256 = u - e by omega]
      · rw [if_neg q, if_pos (by omega), show u + 1 + (255 - e) = 256 + u - e by omega]
    rcases h.ball.1 e he with q | q | q <;> simp only [q]
    · simpa using c.neg
    · simp
    · simpa using c
  rw [mixed, ← Int.emod_bmod, show ((2 ^ 32 : ℕ) : ℤ) = 2 ^ 32 from rfl, m, ← show ((2 ^ 32 : ℕ) : ℤ) = 2 ^ 32 from rfl, Int.emod_bmod]
  push_cast at b
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem places_sum (f : ℕ → ℤ) (m k : ℕ) (v : List U8) :
    ((placesOf m k v).map f).sum = ∑ r ∈ range k, ∑ n ∈ range m, f (256 * (r + 1) + (v[m * r + n]!).val) := by
  induction k with
  | zero => simp [placesOf]
  | succ k ih =>
    rw [sum_range_succ, ← ih, placesOf, placesOf, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl
theorem shift_squares {z : R} (hz : Ball z) (hX : Within (256 * 11) (2 ^ 18) X) {s : Finset ℕ} (hs : #s ≤ 2048) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i < 2816) : 0 ≤ ∑ i ∈ s, times z X (f i) ^ 2 ∧ ∑ i ∈ s, times z X (f i) ^ 2 ≤ 2 ^ 59 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, (sum_le_card_nsmul _ _ ((2 : ℤ) ^ 48) fun i hi => ?_).trans (by simp; omega)⟩
  have := times_within hz hX _ (hf i hi)
  rw [pow_two]; exact (le_abs_self _).trans ((abs_mul_le this this).trans (by norm_num))
theorem weight_sum (ρ : Row) {I : List ℕ} (hI : I.Nodup) (hl : ∀ p ∈ I, 256 ≤ p ∧ p < 1536) (f : ℕ → ℤ) :
    ∑ p ∈ range 1536, ρ.weight I p * f p =
      ρ.bW * ∑ p ∈ range 256, f p + ρ.bA * ∑ p ∈ range 1280, f (256 + p) + (ρ.bB - ρ.bA) * (I.map f).sum := by
  have e (p : ℕ) : (ρ.weight I p : ℤ) * f p = (if p < 256 then ρ.bW else ρ.bA : ℕ) * f p + (ρ.bB - ρ.bA) * if p ∈ I.toFinset then f p else 0 := by
    simp only [Row.weight, List.mem_toFinset]
    split_ifs with a b b
    · have := hl p b; omega
    all_goals ring
  have s : range 1536 ∩ I.toFinset = I.toFinset := inter_eq_right.2 fun p hp => mem_range.2 (hl p (List.mem_toFinset.1 hp)).2
  have a (F : ℕ → ℤ) : ∑ p ∈ range 1536, F p = ∑ p ∈ range 256, F p + ∑ p ∈ range 1280, F (256 + p) := sum_range_add F 256 1280
  have a0 : ∑ p ∈ range 256, ((if p < 256 then ρ.bW else ρ.bA : ℕ) : ℤ) * f p = ρ.bW * ∑ p ∈ range 256, f p :=
    (sum_congr rfl fun p hp => by rw [if_pos (mem_range.1 hp)]).trans (mul_sum ..).symm
  have a1 : ∑ p ∈ range 1280, ((if 256 + p < 256 then ρ.bW else ρ.bA : ℕ) : ℤ) * f (256 + p) = ρ.bA * ∑ p ∈ range 1280, f (256 + p) :=
    (sum_congr rfl fun p _ => by rw [if_neg (by omega)]).trans (mul_sum ..).symm
  rw [sum_congr rfl fun p _ => e p, sum_add_distrib, ← mul_sum, sum_ite_mem, s, List.sum_toFinset _ hI, a, a0, a1]
/-- The four sums that a lane holds mod 2^64 are those of the energy. -/
theorem lane_energy {m x y} (h : IsDrawn m x y) (hm : m ≤ 40) (hX : Within (256 * 11) (2 ^ 18) X) (one zero two t : I64)
    (h1 : one.val ≡ (∑ j ∈ Ico 1 128, auto y.1 j * gram X 0 5 j) * 2 + auto y.1 0 * gram X 0 5 0 [ZMOD 2 ^ 64])
    (h0 : zero.val ≡ (∑ j ∈ Ico 1 128, auto y.1 j * gram X 5 1 j) * 2 + auto y.1 0 * gram X 5 1 0 [ZMOD 2 ^ 64])
    (h2 : two.val ≡ (∑ j ∈ Ico 1 128, auto y.1 j * gram X 6 5 j) * 2 + auto y.1 0 * gram X 6 5 0 [ZMOD 2 ^ 64])
    (h3 : t.val ≡ ∑ l ∈ range 5, ∑ n ∈ range m, times y.1 X (1280 + (256 * (l + 1) + (x.sets.val[m * l + n]!).val)) ^ 2 [ZMOD 2 ^ 64])
    (ρ : Row) (hl : ρ.l = 5) (hP : ρ.nP = 1536) : (0 ≤ one.val ∧ 0 ≤ zero.val ∧ 0 ≤ two.val ∧ 0 ≤ t.val) ∧
      ρ.b1 * one.val + (ρ.bW * zero.val + ρ.bA * two.val + (ρ.bB - ρ.bA) * t.val) = ρ.energy (times y.1 X) y.2 := by
  rw [← times_norm] at h1 h0 h2
  have b1 := shift_squares h.ball hX (s := range (256 * 5)) (by simp) (256 * 0 + ·) fun i hi => by have := mem_range.1 hi; omega
  have b0 := shift_squares h.ball hX (s := range (256 * 1)) (by simp) (256 * 5 + ·) fun i hi => by have := mem_range.1 hi; omega
  have b2 := shift_squares h.ball hX (s := range (256 * 5)) (by simp) (256 * 6 + ·) fun i hi => by have := mem_range.1 hi; omega
  have b3 (l) (hl : l ∈ range 5) := shift_squares h.ball hX (s := range m) (by simp; omega)
    (fun n => 1280 + (256 * (l + 1) + (x.sets.val[m * l + n]!).val)) fun n _ => by
      have := mem_range.1 hl; have : (x.sets.val[m * l + n]!).val < 256 := UScalar.hBounds _; omega
  have c3 := sum_nonneg fun l hl => (b3 l hl).1
  have d3 := sum_le_card_nsmul _ _ _ fun l hl => (b3 l hl).2
  simp only [card_range, nsmul_eq_mul] at d3
  have e1 := exact64 one h1 (by rw [abs_lt]; omega)
  have e0 := exact64 zero h0 (by rw [abs_lt]; omega)
  have e2 := exact64 two h2 (by rw [abs_lt]; omega)
  have e3 := exact64 t h3 (by rw [abs_lt]; push_cast at d3; omega)
  refine ⟨⟨e1 ▸ b1.1, e0 ▸ b0.1, e2 ▸ b2.1, e3 ▸ c3⟩, ?_⟩
  have s (p : ℕ) : 256 * 5 + (256 + p) = 256 * 6 + p := by omega
  rw [Row.energy, hl, hP, weight_sum ρ h.sets.2.1 h.sets.2.2, h.sets.1, places_sum, e1, e0, e2, e3]
  simp only [Nat.mul_zero, zero_add, s]
end Refine.RimeEarned.Pieces.Check
