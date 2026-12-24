import RobustTables.Witness.SingleRun

/-! # The claim on signatures but for hints, on the rows -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Finset Firm
open MoulinCores (bits)
open scoped ENNReal

/-- **On both rows the count of signatures but for hints has content.** Take 4 holders beside 1 or 25 beside 8 at `ε = 2^-256`, noise from the picked chains or exact noise, any cheaters with at most `2^20`
calls of each kind for each word, and `n ≤ 2^30` steps under a cap of `36 n` to `2^65` attempts. At least 0.65 of the keys are usable and pass the test. Take such a key. Under the rule
with lists of one position, `n` steps give at least `0.393 n - 444` signatures but for hints in the mean. Under the rule with lists of three positions, each listed attempt gives 0.503 of
one, less 440 in all and less the attempts that lists with no pick skip, which can take all of it at the proved share. There `n` steps give at least `0.251 n - 443` if the share of admitted challenges is 0.6 or more, which programs
show and Lean does not prove. The constants are those of `f = 8`, and leave nothing under 1,130 steps with lists of one and 1,765 with lists of three. -/
def VerifiedOnRows : Prop := .ofReal 0.65 ≤ (ideal Stock.key).toOuterMeasure {k | Usable k ∧ KeyTest k.2} ∧
  ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧
    ∀ ν ∈ [drawn 17 d, (exactNoise 17 p.dev · 0)], ∀ (C C' : Finset p.Party) (Z : X.Cheats) (Q n : ℕ) (msg : Books p → Bytes) (key : Key),
      X.Fine C C' (bits 256) → EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 30 → 36 * n ≤ Q → Q ≤ 2 ^ 65 → Usable key → KeyTest key.2 →
      ENNReal.ofReal (0.393 * n - 444) ≤ mean (ranVerified C Z C' Q ν key (single X msg) n) (·.2) ∧
      let μ := ran C Z C' Q ν key (rule X 1 msg) n; let signed := mean (ranVerified C Z C' Q ν key (rule X 1 msg) n) (·.2)
      ENNReal.ofReal 0.503 * meanCount μ (·.count Ending.spent) ≤ signed + meanCount μ (·.count Ending.skipped) + 440 ∧
        (0.6 ≤ challengeShare → .ofReal (0.251 * n - 443) ≤ signed)
theorem Rows.capped_factor {p : Profile} {d : MoulinTables.Chains} {X : Firm p} (h : Met p d X) (hN : p.N ≤ 25)
    (caps : p.T₁ * p.dev.1 ^ 2 ≤ 100400 ^ 2 ∧ p.T₂ * p.dev.2 ^ 2 ≤ 10500 ^ 2 ∧ digitError X.digits p.T₂ ≤ 36000) {ν} (hν : ν ∈ [drawn 17 d, (exactNoise 17 p.dev · 0)]) :
    ∃ F, X.Capped ν F ∧ F ^ p.N ≤ 1.001 := by
  obtain ⟨chains, exact⟩ := narrow_met h caps
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hν
  rcases hν with rfl | rfl
  exacts [⟨_, chains, Rows.factor_le hN⟩, ⟨1, exact, by norm_num⟩]
theorem verified_on_rows_of (hP : Progress) (hB : FewBlank) (hS : SkippedFew) (hV : VerifiedOften) (hL : LowMissSmall) : VerifiedOnRows := by
  refine ⟨usable_keys, fun x hx => ?_⟩
  obtain ⟨p, d, X, e, h⟩ := premises_met x hx
  have ⟨hf, hN, h₁, h₂, t₁, t₂, r⟩ : p.f ≤ 8 ∧ p.N ≤ 25 ∧ p.T₁ ≤ 3 * (p.T₁ - p.f) ∧ p.T₂ ≤ 2 * (p.T₂ - p.f) ∧ p.T₁ ≤ 17 ∧ p.T₂ ≤ 17 ∧ 11 ≤ X.digits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
  obtain ⟨caps, -, loss⟩ := caps_met h (by omega) h₂ t₁ t₂ r
  replace loss := loss h₁
  refine ⟨p, d, X, e, h, fun ν hν C C' Z Q n msg key fine hZ hn cap hQ hk ht => ?_⟩
  obtain ⟨F, narrow, hF⟩ := Rows.capped_factor h hN caps hν
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) (single_grow_of h hf fine hZ msg hn hP hV hB hS cap hQ ht hk (hL key) narrow hF loss (r := 0.503) (c := 440)
    (by norm_num) (by norm_num) (by norm_num)), (verified_numbers_of h hf fine hZ hQ msg hn hP hV hk (hL key) narrow hF loss (c := 440) (by norm_num) (by norm_num)
      (by norm_num)).trans_eq (by rw [ENNReal.ofReal_ofNat]), verified_grow_of h hf fine hZ hQ msg hn hP hV hB cap ht hk (hL key) narrow hF loss⟩
  linarith [n.cast_nonneg (α := ℝ)]

/-- **All eight profiles of specs/frazil-robust.md are cases.** A row gives `f`, `T₁` and the digits, with `3f + 1` holders and `T₂ = 2f + 1`. The price of wide noise is at most 0.071 at
`f = 5`, 0.049 at `f = 7` and 0.026 on the other rows. Under the bounds of `VerifiedOnRows` and the rule with lists of one position, `n` steps give at least `0.348 n - 458` signatures but for
hints in the mean on each row, which is nothing up to 1,316 steps. -/
def VerifiedOnAllRows : Prop := ∀ x ∈ [(1, 2, 11), (2, 3, 12), (3, 5, 12), (4, 6, 12), (5, 7, 12), (6, 9, 12), (7, 10, 12), (8, 12, 12)],
  ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = (3 * x.1 + 1, x.1, x.2.1, 2 * x.1 + 1, x.2.2) ∧ Met p d X ∧
    wideLoss p ≤ (if x.1 = 5 then 0.071 else if x.1 = 7 then 0.049 else 0.026) ∧
    ∀ ν ∈ [drawn 17 d, (exactNoise 17 p.dev · 0)], (∃ F, X.Capped ν F ∧ F ^ p.N ≤ 1.001) ∧
      ∀ (C C' : Finset p.Party) (Z : X.Cheats) (Q n : ℕ) (msg : Books p → Bytes) (key : Key),
        X.Fine C C' (bits 256) → EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 30 → 36 * n ≤ Q → Q ≤ 2 ^ 65 → Usable key → KeyTest key.2 →
        ENNReal.ofReal (0.348 * n - 458) ≤ mean (ranVerified C Z C' Q ν key (single X msg) n) (·.2)
theorem verified_on_all_rows_of (hP : Progress) (hB : FewBlank) (hS : SkippedFew) (hV : VerifiedOften) (hL : LowMissSmall) : VerifiedOnAllRows := by
  intro x hx
  have ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ : x.1 ≤ 8 ∧ (3 * x.1 + 1).choose x.1 ≤ 5200300 ∧ x.1 + 1 ≤ x.2.1 ∧ x.2.1 ≤ 2 * x.1 + 1 ∧ 11 ≤ x.2.2 ∧
      2 * x.2.1 ≤ 7 * (x.2.1 - x.1) ∧ (x.1 ≠ 5 → 3 * x.2.1 ≤ 10 * (x.2.1 - x.1)) ∧ (x.1 ≠ 5 → x.1 ≠ 7 → x.2.1 ≤ 3 * (x.2.1 - x.1)) := by
    revert x; decide +kernel
  obtain ⟨p, d, X, e, h⟩ : ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = (3 * x.1 + 1, x.1, x.2.1, 2 * x.1 + 1, x.2.2) ∧ Met p d X :=
    let ⟨d, _, h⟩ := Rows.met x.2.2 a₁ a₂ a₃ a₄ le_rfl; ⟨_, d, _, rfl, h⟩
  have e' := e
  simp only [Prod.mk.injEq] at e'
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e'
  obtain ⟨caps, middle, least⟩ := caps_met h (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨p, d, X, e, h, ?_, fun ν hν => ?_⟩
  · split_ifs with a b
    exacts [(Rows.wideLoss_mem p).2, middle (by omega), least (by omega)]
  · obtain ⟨F, narrow, hF⟩ := Rows.capped_factor h (by omega) caps hν
    refine ⟨⟨F, narrow, hF⟩, fun C C' Z Q n msg key fine hZ hn cap hQ hk ht => le_trans (ENNReal.ofReal_le_ofReal ?_)
      (single_grow_of h (by omega) fine hZ msg hn hP hV hB hS cap hQ ht hk (hL key) narrow hF (Rows.wideLoss_mem p).2 (r := 0.4568) (c := 454)
        (by norm_num) (by norm_num) (by norm_num))⟩
    linarith [n.cast_nonneg (α := ℝ)]

end RobustTables.Witness
