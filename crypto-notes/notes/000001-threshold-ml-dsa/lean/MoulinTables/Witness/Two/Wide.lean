import MoulinTables.Witness.Two.Signs

/-! # The rate in two rounds on each row with seeds at all sets -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Common.KeyOnly Finset Classical
open MoulinCores (bits)

/-- The 15 rows of code/frazil/src/profile.rs with seeds at all sets, in two rounds and at the least widths, each with its number of digits. -/
def listed : List (Profile × ℕ) := [(row .twoSmall 151 2 1 3 2 3, 11), (row .twoSmall 151 3 1 3 2 3, 11), (row .twoSmall 151 4 2 5 3 5, 12),
  (row .twoSmall 151 6 2 5 3 5, 11), (row .twoSmall 151 9 3 7 5 7, 12), (row .twoSmall 151 8 4 9 7 9, 12), (row .twoSmall 151 12 4 9 7 9, 12),
  (row .twoSmall 151 12 6 13 10 13, 12), (row .two 101 18 6 13 9 13, 12), (row .twoSmall 151 16 8 17 13 17, 13), (row .two 101 24 8 17 12 17, 12),
  (row .twoSmall 151 5 2 5 3 5, 11), (row .two 151 18 8 17 12 18, 12), (row .two 151 20 8 17 12 19, 12), (row .two 101 22 8 17 12 17, 12)]

/-- **Control: four rows miss the caps of `Priced` at each width in bounds.** These are 5 of 5, 5 of 6 and 5 of 7 (a first panel of 3 beside 2) and 17 of 17 (13 beside 8). -/
theorem priced_misses (p : Profile) (r : ℕ) (ok : p.Ok) (small : p.row = .twoSmall) (panel : (p.T₁, p.f) = (3, 2) ∨ (p.T₁, p.f) = (13, 8)) : ¬ p.Priced r := by
  intro pr
  have a := ok.widths.2.2.1
  have b := pr.1
  rcases panel with e | e <;> obtain ⟨e₁, e₂⟩ := Prod.mk.inj e <;> rw [small, e₁] at a b <;> rw [e₂] at a <;>
    norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q] at a b <;> linarith
/-- **Each row is in bounds and meets the caps of `Wide`, and all rows but these four meet those of `Priced`.** -/
theorem listed_caps : ∀ x ∈ listed, x.1.Ok ∧ x.1.Wide x.2 ∧ (x.1.Priced x.2 ↔ (x.1.T, x.1.N) ∉ [(5, 5), (5, 6), (5, 7), (17, 17)]) := by
  have s1 (x : Row) : 0 ≤ x.smooth₁ := by unfold Row.smooth₁; cases x <;> positivity
  have s2 (x : Row) : 0 ≤ x.smooth₂ := by unfold Row.smooth₂; cases x <;> positivity
  have := s1 .two; have := s2 .two; have := s1 .twoSmall; have := s2 .twoSmall
  intro x hx
  simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨row_ok (by norm_num) (by norm_num) ⟨nofun, by decide +kernel, by norm_num, fun e => by first | exact Row.noConfusion e ⟨by decide +kernel, by norm_num⟩ | exact Row.noConfusion e⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    simp only [Profile.Wide, Profile.Priced, row]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num [Row.smooth₁, Row.smooth₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q, digitError]
/-- **The rate on each row.** For each corrupt set and each two signer sets, with some choices whose points are a true sharing, one attempt passes the verdict and Verify,
but for the count of hints, with a chance of at least 0.019. -/
theorem listed_rate : ∀ x ∈ listed, ∀ C C' S S' : Finset x.1.Party, C ⊆ C' → #C' ≤ x.1.f → #S = x.1.T → #S' = x.1.T →
    ∃ v : Choices x.1, v.signers = S ∧ v.signers' = S' ∧ v.digits = x.2 ∧ (∃ h₁ h₂, ∀ a, v.points a = shared h₁ h₂ C' 0 0 a) ∧
      (∀ key, KeyTest key.2 → Runs C 1 v key) ∧ v.stock = 1 ∧ x.1.Wide v.digits ∧ (v.points 0).Shared C ∧ ∀ msg msg', 0.019 ≤ Pr (passes C C' 1 v msg msg') := by
  rintro ⟨p, r⟩ hx C C' S S' hC hf hS hS'
  obtain ⟨ok, wide, -⟩ := listed_caps _ hx
  have ⟨u, hN⟩ : p.preparers = univ ∧ p.N ≤ 31 := by
    simp only [listed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e.1] <;> exact ⟨rfl, by decide⟩
  obtain ⟨h₁⟩ := held_at (n := p.row.n) hN (by cases p.row <;> decide)
  obtain ⟨h₂⟩ := held_at (n := p.row.n - 1) hN (by cases p.row <;> decide)
  have : p.f + 1 ≤ p.T₂ := ok.sizes.2.2.2
  let v : Choices p := ⟨1, r, S, S', [1], 0, shared h₁ h₂ C' 0 0, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩
  have runs (key : Key) (test : KeyTest key.2) : Runs C 1 v key :=
    ⟨ok, (card_le_card hC).trans hf, by simp [v, u, hS, hS'], le_rfl, by norm_num [v], le_rfl, by simp [v],
      fun a => ⟨(true_sharing h₁ h₂ C' 0 0 a ok hC hf).1, by simp [v]; omega⟩, test⟩
  have sh : (v.points 0).Shared C := by
    obtain ⟨-, z, -, b1, b2⟩ := true_sharing h₁ h₂ C' 0 0 0 ok hC hf
    exact ⟨fun j hj => z j (hC hj), b1, b2, rfl, rfl⟩
  refine ⟨v, rfl, rfl, rfl, ⟨h₁, h₂, fun _ => rfl⟩, runs, rfl, wide, sh, fun msg msg' => ?_⟩
  obtain ⟨lo, h⟩ := rateWide_of (passRate (verdict coinTail) knownErrors shifts tableBounds) p C C' 1 v msg msg' runs rfl wide sh
  refine le_trans ?_ h
  obtain ⟨x, y⟩ := MoulinTables.Witness.shares_ge
  have e := MoulinTables.Honest.bits_nat 20
  have := mul_le_mul (mul_le_mul lo x (by norm_num) (by linarith)) y (by norm_num) (mul_nonneg (by linarith) (by linarith))
  push_cast at e
  rw [e]; norm_num at this ⊢; linarith

end MoulinTables.Two.Witness
