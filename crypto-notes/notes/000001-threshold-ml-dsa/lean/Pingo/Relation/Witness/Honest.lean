import Pingo.Relation.Witness.Scene

/-! # An honest proof meets all premises of soundness -/
noncomputable section
namespace Pingo.Relation.Witness
open Finset Coin Scores

instance (b : ℕ) (v : ℤ) : Decidable (Fits b v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The lengths of all masked values but those of the later entries in `skip`. -/
def LengthsBut (r : Row) (skip : List Later) (v : Sent) : Prop :=
  (∀ t, Fits (kappaSize + r.extra) (v.kappa t)) ∧ (∀ e, Fits (e.size + r.extra) (v.leaf e)) ∧
    ∀ e ∉ skip, Fits (e.size + r.extra) (v.later e)

instance (r : Row) (skip : List Later) (v : Sent) : Decidable (LengthsBut r skip v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem LengthsBut.all {r : Row} {v : Sent} (h : LengthsBut r [] v) : v.Lengths r :=
  ⟨h.1, h.2.1, fun e => h.2.2 e List.not_mem_nil⟩

/-- The honest tuple. -/
def honest : Pick := {}

theorem honest_holds : Holds row (pub 2224) honest.shared := by
  rw [Holds, left_eq, right_eq]; decide +kernel

theorem honest_lengths : honest.sent.Lengths row := LengthsBut.all (by rw [Pick.sent, masks_eq]; decide +kernel)

theorem honest_score : honest.shared.score (pub 2224) = 13 := by decide +kernel

/-- The challenge has 49 signs, and the squares of the coefficients 1 to 127 of `c c*` sum to at most 1,001. -/
theorem challenge : (∀ k, |c k| ≤ 1) ∧ ∑ k, c k ^ 2 = 49 ∧
    ∑ t : Fin 127, spin c (adjoint c) ⟨t + 1, by omega⟩ ^ 2 ≤ 1001 := by decide +kernel

/-- All premises of soundness hold together at the row 5 of 5, those of the real claim among them, with the score 13 in
shell 2. -/
theorem honest_meets : row ∈ rows ∧ Tuned row ∧ (pub 2224).Ranged ∧ pieces.Pieces owner bits ∧ honest.sent.Lengths row ∧
    HoldsMod row (pub 2224) (values owner pieces honest.sent) ∧ Ceilings (fun l => ends l / 2 ^ 12) ∧
    Near near (pub 2224).matrix mirror ∧ (values owner pieces honest.sent).score (pub 2224) = 13 ∧
    Names (values owner pieces honest.sent) 2 := by
  rw [values_sent honest rfl]
  refine ⟨List.mem_cons_self, row_tuned, ranged _, pieces_short, honest_lengths, ?_, ceilings, near_mirror, honest_score, ?_⟩
  · exact (holdsMod_iff _ _ _).2 fun ρ => by rw [honest_holds ρ, sub_self]; exact dvd_zero _
  · unfold Names; decide +kernel

/-- The allowed scores hold 13 and lie in `[-2, 14]`, so the least, the largest and the extreme scores are finite. -/
theorem scores_met : 13 ∈ scores row 1 ∧ scores row 1 ⊆ Set.Icc (-2) 14 ∧
    least row c matrix 3100000000 (some (early 1)) ≠ ⊤ ∧ largest row c matrix 3100000000 (some (early 1)) ≠ ⊥ ∧
    ∀ q, Ceilings q → minus row q c mirror 3100000000 (some (early 1)) ≤ (13 : ℤ) ∧
      (13 : ℤ) ≤ plus row q c mirror 3100000000 (some (early 1)) := by
  have h : 13 ∈ scores row 1 := ⟨honest.shared, 2224, rfl, honest_holds, by decide +kernel, honest_score⟩
  obtain ⟨lo, hi⟩ := (confined row c matrix _ _).2.1 13 h
  refine ⟨h, scores_small, ne_top_of_le_ne_top WithTop.coe_ne_top lo, ne_bot_of_le_ne_bot WithBot.coe_ne_bot hi,
    fun q hq => between_extremes row_tuned hq near_mirror h⟩

end Pingo.Relation.Witness
