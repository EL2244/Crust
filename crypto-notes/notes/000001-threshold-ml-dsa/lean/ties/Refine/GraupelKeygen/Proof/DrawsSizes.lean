import Refine.GraupelKeygen.Proof.Rounds
import Refine.Graupel.Proof.Gauss
/-! # The sizes of an uploader's draws, and the places of the errors -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Draw
omit X
open Finset
open _root_.Graupel (chainWeight tableScan)

/-- Draw t of the signing sampler, and the weights of a chain. -/
def scan (f : Stream) (t : ℕ) : ℤ := tableScan fun b => f (16 * t + b)
def weightsOf (i : ℕ) (named : List ℕ) : List ℕ := (List.range' 1 i).map chainWeight ++ named
theorem scan_le (f t) : |scan f t| ≤ 155 := Refine.Graupel.Sampler.scan_le _
theorem chain_eq (i named f n) : chain i named f n =
    ∑ k ∈ range (weightsOf i named).length, ((weightsOf i named).getD k 0 : ℤ) * scan f ((weightsOf i named).length * n + k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((weightsOf i named).getD k 0 : ℤ) * scan f ((weightsOf i named).length * n + k))]
  exact sum_congr rfl fun (k : Fin (weightsOf i named).length) _ => by rw [List.getD_eq_getElem (weightsOf i named) 0 k.2]; rfl
theorem partial_le (w : List ℕ) (g : ℕ → ℤ) (hg : ∀ k, |g k| ≤ 155) {m : ℕ} (hm : m ≤ w.length) :
    |∑ k ∈ range m, (w.getD k 0 : ℤ) * g k| ≤ 155 * (w.sum : ℕ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Graupel.Literals.Table.sum_getD, Nat.cast_sum, mul_sum]
  refine (sum_le_sum fun k _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hm) fun _ _ _ => by positivity)
  rw [abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg _) (Nat.cast_nonneg _)
theorem chain_le (i named f n) : |chain i named f n| ≤ 155 * ((weightsOf i named).sum : ℕ) := by
  rw [chain_eq]; exact partial_le _ _ (fun _ => scan_le ..) le_rfl
theorem chain_lt {i named B} (h : 155 * (weightsOf i named).sum < B) (f n) : |chain i named f n| < (B : ℕ) :=
  (chain_le ..).trans_lt (by exact_mod_cast h)
theorem rowDraw_le (f n) : |rowDraw f n| ≤ 60 := by
  unfold rowDraw
  have (u : ℕ) : #{k ∈ Icc 1 60 | u < Graupel.tableEntry (√25.92) 60 16 k} ≤ 60 := (card_filter_le _ _).trans (by simp)
  have := this ((∑ b : Fin 16, (f (16 * n + b)).val * 256 ^ b.val) / 2)
  simp only
  rw [abs_le]
  split <;> constructor <;> omega
theorem digit_le (v : ℤ) (k : ℕ) : |digit v k| ≤ 1 := by
  unfold digit Graupel.Keygen.Checks.bal
  rw [abs_le]; omega

/-! ## The places of the errors -/
def isSeed : Kind → Bool | .Seed => true | _ => false
theorem isSeed_iff (k : Kind) : k = .Seed ↔ isSeed k = true := by cases k <;> simp [isSeed]
theorem seed_rows : ∀ r < 72, (isSeed (shape r).kind = true ↔ 63 ≤ r ∧ r < 66) ∧ (63 ≤ r ∧ r < 66 → (shape r).number = r - 63) ∧
    (shape r).count = if r < 24 then 15360 else 61440 := by decide +kernel
theorem errors_filled {_ : DecidablePred fun i => (shape i).kind ≠ .Seed} (r : ℕ) (hr : r ≤ 72) : ∑ i ∈ range r with (shape i).kind ≠ .Seed, (shape i).count =
    if r < 24 then 15360 * r else if r < 63 then 61440 * (r - 18) else if r < 66 then 61440 * 45 else 61440 * (r - 21) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨a, -, c⟩ := seed_rows r (by omega)
    rw [sum_filter, sum_range_succ, ← sum_filter, ih (by omega), c]
    simp only [ne_eq, isSeed_iff, a]
    split_ifs <;> omega
theorem offset_cases {r : ℕ} (hr : r < 72) : offset r =
    if r < 24 then 15360 * r else if r < 63 then 61440 * (r - 18) else if r < 66 then 61440 * (r - 12) else 61440 * (r - 21) := by
  obtain ⟨a, b, -⟩ := seed_rows r hr
  unfold offset
  rw [errors_filled r hr.le]
  simp only [isSeed_iff, a]
  split_ifs <;> omega
theorem row_of {r r' n : ℕ} (hr : r < 72) (hr' : r' < 72) (h : offset r ≤ n ∧ n < offset r + (shape r).count)
    (h' : offset r' ≤ n ∧ n < offset r' + (shape r').count) : r = r' := by
  rw [offset_cases hr, (seed_rows r hr).2.2] at h
  rw [offset_cases hr', (seed_rows r' hr').2.2] at h'
  split_ifs at h h' <;> omega
theorem error_at' (f : Lines) {r k} (hr : r < 72) (hk : k < (shape r).count) : error f (offset r + k) = rowError f r k := by
  unfold error
  rw [sum_eq_single r]
  · simp
  · intro b hb ne
    obtain ⟨h1, h2⟩ := mem_filter.1 hb
    exact absurd (row_of (mem_range.1 h1) hr h2 (by omega)) ne
  · intro h
    exact absurd (mem_filter.2 ⟨mem_range.2 hr, by omega⟩) h
theorem rowError_lt (f : Lines) (c k) : |rowError f c k| < 2 ^ 13 := by
  unfold rowError
  split
  · exact_mod_cast chain_lt (B := 2 ^ 13) (by decide +kernel) _ _
  · exact (rowDraw_le ..).trans_lt (by norm_num)
theorem error_lt (f : Lines) (n) : |error f n| < 2 ^ 13 := by
  by_cases h : ∃ r < 72, offset r ≤ n ∧ n < offset r + (shape r).count
  · obtain ⟨r, hr, h⟩ := h
    rw [show n = offset r + (n - offset r) by omega, error_at' f hr (by omega)]
    exact rowError_lt ..
  · unfold error
    rw [sum_eq_zero fun r hr => absurd ⟨r, mem_range.1 (mem_filter.1 hr).1, (mem_filter.1 hr).2⟩ h]
    norm_num

theorem mask_sizes' (f : Lines) (k c : ℕ) : |secretMask f k| < 2 ^ 40 ∧ |gammaNoise f k| < 2 ^ 60 ∧ |projectionMask f k| < 2 ^ 30 ∧
    |secondMask f k| < 2 ^ 40 ∧ |thirdMask f k| < 2 ^ 40 ∧ |drawnDigit f c k| < 2 ^ 40 ∧ |digitMask f c k| ≤ 2 ^ 40 ∧
    |gammaShare f k| < 2 ^ 48 ∧ |own f k| < 2 ^ 48 ∧ |rowError f c k| < 2 ^ 13 ∧ |error f k| < 2 ^ 13 := by
  have a (k) : |secretMask f k| < 2 ^ 40 := by exact_mod_cast chain_lt (B := 2 ^ 40) (by decide +kernel) _ _
  have b (k) : |gammaNoise f k| < 2 ^ 60 := by exact_mod_cast chain_lt (B := 2 ^ 60) (by decide +kernel) _ _
  have p (k) : |projectionMask f k| < 2 ^ 30 := by
    unfold projectionMask
    dsimp only
    split_ifs <;> exact_mod_cast chain_lt (B := 2 ^ 30) (by decide +kernel) _ _
  have m2 (k) : |secondMask f k| < 2 ^ 40 := by exact_mod_cast chain_lt (B := 2 ^ 40) (by decide +kernel) _ _
  have m3 (k) : |thirdMask f k| < 2 ^ 40 := by exact_mod_cast chain_lt (B := 2 ^ 40) (by decide +kernel) _ _
  have d (c k) : |drawnDigit f c k| < 2 ^ 40 := by exact_mod_cast chain_lt (B := 2 ^ 40) (by decide +kernel) _ _
  have e (c k) : |digitMask f c k| ≤ 2 ^ 40 := by
    unfold digitMask
    have h1 := abs_lt.1 (d c k)
    split
    · rw [abs_le]; omega
    · have h2 := abs_le.1 (digit_le ((∑ i ∈ range (target c).digits, 3 ^ i * drawnDigit f c i : ℤ) : ZMod (target c).p).valMinAbs k)
      rw [abs_le]; omega
  have g (k) : |gammaShare f k| < 2 ^ 48 := by
    unfold gammaShare weight
    have h1 := abs_lt.1 (a (At.a + k))
    have h2 := abs_lt.1 (b k)
    rw [abs_lt]
    split <;> omega
  refine ⟨a k, b k, p k, m2 k, m3 k, d c k, e c k, g k, ?_, rowError_lt .., error_lt ..⟩
  unfold own
  split_ifs
  · exact (a _).trans (by norm_num)
  · norm_num
  · exact (p _).trans (by norm_num)
  · exact (m2 _).trans (by norm_num)
  · exact (m3 _).trans (by norm_num)
  · exact (e _ _).trans_lt (by norm_num)
  · exact g _
end Draw
end Refine.GraupelKeygen
