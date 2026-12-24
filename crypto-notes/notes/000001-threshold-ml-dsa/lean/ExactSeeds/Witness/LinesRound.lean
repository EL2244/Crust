import ExactSeeds.Proof.LinesRound
/-! # The rounding: its premises can be met, and each of three bits is needed -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Lines ExactSeeds.Proof

theorem both_five : both 2880768 = 5 := round_both_of (s := 5) (by norm_num) (by norm_num) (by decide +kernel)
theorem both_lone : both 8118529 = -1 := round_both_of (s := 8380416) (by norm_num) (by norm_num) (by decide +kernel)
theorem both_far : both 1832704 = 8195 := round_both_of (s := 8195) (by norm_num) (by norm_num) (by decide +kernel)
theorem both_edge : both 8118017 = 8191 := round_both_of (s := 8191) (by norm_num) (by norm_num) (by decide +kernel)

/-- The line `q + 5` meets the premises of the rounding under the second name of the residue 5. The value is near, and the
circuit gives the high bits 5 and the flag 1. -/
theorem roundsSecondName : (q + 5) / 2 ^ 23 < 2 ^ 2 ∧ ((q + 5 : ℕ) : Fq) = 4190208 - 16 * 2880768 ∧
    fold 23 8191 (q + 5) = (q + 5) % q + 2 ^ 23 ∧ top 2880768 = 5 ∧
    num 4 ((firstSteps 2 (bit (q + 5))).w1 (firstSteps 2 (bit (q + 5))).z) = 5 ∧ (firstSteps 2 (bit (q + 5))).flag = 1 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by rw [top, both_five]; rfl, by decide +kernel, by decide +kernel⟩
/-- The line `q - 1` meets the premises at the lone point. The circuit gives the high bits 15, a borrow and nine zeros. -/
theorem roundsLonePoint : (q - 1) / 2 ^ 23 < 2 ^ 2 ∧ ((q - 1 : ℕ) : Fq) = 4190208 - 16 * 8118529 ∧ kindW 8118529 = .lone ∧
    num 4 ((firstSteps 2 (bit (q - 1))).w1 (firstSteps 2 (bit (q - 1))).z) = 15 ∧
    num 11 ((firstSteps 2 (bit (q - 1))).pay (firstSteps 2 (bit (q - 1))).z) = 512 :=
  ⟨by decide, by decide +kernel, (round_kindW_lone _).2 both_lone, by decide +kernel, by decide +kernel⟩
/-- The largest line on six digits of `Q` meets the premises too. -/
theorem roundsLargest : ∃ w : Fq, (2 ^ 29 - 1) / 2 ^ 23 < 2 ^ 6 ∧ ((2 ^ 29 - 1 : ℕ) : Fq) = 4190208 - 16 * w :=
  ⟨8085765, by decide, by decide +kernel⟩
/-- The form for one corrupt party meets its premises where a leader enters `2^23 - 1`, a number above `q`, and the sum is the
lone point. -/
theorem roundsOneLone : 2 ^ 23 - 1 < 2 ^ 23 ∧ q - 8191 < q ∧
    ((2 ^ 23 - 1 : ℕ) + (q - 8191 : ℕ) : Fq) = 4190208 - 16 * 8118529 ∧ kindW 8118529 = .lone :=
  ⟨by decide, by decide, by decide +kernel, (round_kindW_lone _).2 both_lone⟩

/-- Steps 1 and 2 with `t₀` put to 0, also in the carry of step 2. -/
def withoutT0 (k : ℕ) (t : ℕ → Bit) : Mid :=
  let Q' (i : ℕ) := if i < k then 1 + t (23 + i) else 1
  { firstSteps k t with t0 := 0, l := add t Q' 1, β := 1 + carry t Q' 1 13 }
/-- Control. Without `t₀` the line `2^23 + q + 4`, with residue 8195, gets the high bits 4 in place of 3. -/
theorem needsT0 : (2 ^ 23 + q + 4) / 2 ^ 23 < 2 ^ 2 ∧ ((2 ^ 23 + q + 4 : ℕ) : Fq) = 4190208 - 16 * 1832704 ∧
    num 4 ((withoutT0 2 (bit (2 ^ 23 + q + 4))).w1 (withoutT0 2 (bit (2 ^ 23 + q + 4))).z) = 4 ∧
    ¬ (withoutT0 2 (bit (2 ^ 23 + q + 4))).Fits (withoutT0 2 (bit (2 ^ 23 + q + 4))).z 1832704 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have h1 := h.1
  rw [top, both_far] at h1
  revert h1; decide +kernel
/-- Control. Without `β` the line `2^23`, with the near residue 8191, gets the flag 0. -/
theorem needsBeta : 2 ^ 23 / 2 ^ 23 < 2 ^ 2 ∧ ((2 ^ 23 : ℕ) : Fq) = 4190208 - 16 * 8118017 ∧
    Mid.flag { firstSteps 2 (bit (2 ^ 23)) with β := 0 } = 0 ∧
    ¬ Mid.Fits { firstSteps 2 (bit (2 ^ 23)) with β := 0 } (Mid.z { firstSteps 2 (bit (2 ^ 23)) with β := 0 }) 8118017 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have h1 := h.2.1.2 ((round_near_iff _).2 (.inl both_edge.le))
  revert h1; decide +kernel
/-- Control. Without `z` the line `q + 5`, with residue 5, gets the high bits 6. -/
theorem needsZ : (q + 5) / 2 ^ 23 < 2 ^ 2 ∧ ((q + 5 : ℕ) : Fq) = 4190208 - 16 * 2880768 ∧
    num 4 ((firstSteps 2 (bit (q + 5))).w1 0) = 6 ∧ ¬ (firstSteps 2 (bit (q + 5))).Fits 0 2880768 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have h1 := h.1
  rw [top, both_five] at h1
  revert h1; decide +kernel
/-- Control. With two digits for a `Q` that has three, the rounding is false: the line `4 · 2^23 + 5` gets the high bits 5 in
place of 1. -/
theorem needsDigits : ((4 * 2 ^ 23 + 5 : ℕ) : Fq) = 4190208 - 16 * 783616 ∧
    num 4 ((firstSteps 2 (bit (4 * 2 ^ 23 + 5))).w1 (firstSteps 2 (bit (4 * 2 ^ 23 + 5))).z) = 5 ∧
    ¬ (firstSteps 2 (bit (4 * 2 ^ 23 + 5))).Fits (firstSteps 2 (bit (4 * 2 ^ 23 + 5))).z 783616 := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  have h1 := h.1
  rw [top, round_both_of (s := 32769) (by norm_num) (by norm_num) (by decide +kernel)] at h1
  revert h1; decide +kernel
end ExactSeeds.Witness
