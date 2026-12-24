import HelpedWhiteout.Witness.LedgerClaims
import HelpedWhiteout.Witness.LedgerRun
/-! # A run for each rule that breaks a claim when the rule is off

Three parties, of which party 2 is corrupt. The peak load is 1. -/
noncomputable section
namespace HelpedWhiteout.Book
open Finset
abbrev Run := List (Mv 3)

/-! ## Two makers, parties 0 and 2, who both sign -/
def two (rid : ℕ) (K : ℕ := 1) (l : Led 3 := .empty) (x : ℕ := rid) : Bat 3 := bat rid {0, 2} {0, 2} K l x
def t₁ : Triple 3 ℕ := (two 1).triple
def first : Run := .start 0 0 :: make [0] (two 1)
/-- A second batch on the empty ledger. -/
def second : Run := make [0] (two 2) ++ sign 0 2
/-- Settle the first batch with reports of 0 from the set. -/
def free (R : Finset (Fin 3) := {0, 2}) : Mv 3 := .settle 0 t₁ (some (R, 0))
/-- A triple with the name of a batch of two places, but with one place. -/
def both : Led 3 := led 0 {(two 1 2).triple, t₁}
/-- Three makers, of which two sign. -/
def three (rid : ℕ) (S : Finset (Fin 3) := {0, 2}) : Bat 3 := bat rid univ S
def play : Rule → Run
  | .merge => first ++ sign 0 1 ++ [.settle 0 t₁ none] ++ second
  | .union => first ++ sign 0 1 ++ second
  | .room => first ++ sign 0 1 ++ make [0] (two 2 1 (led 0 {t₁})) ++ sign 0 2
  | .spend => first ++ [.close 0 1, free, deal 0 (two 1)] ++ sign 0 1 ++ [free] ++ second
  | .once => first ++ sign 0 1 ++ [bind 0 1 0 1]
  | .spoil => first ++ sign 0 1 ++ [.answer 0 1 0 none, .close 0 1, free] ++ second
  | .pending => first ++ sign 0 1 ++ [.close 0 1, free] ++ second
  | .erase => first ++ [.close 0 1, free] ++ sign 0 1 ++ second
  | .quorum => first ++ sign 0 1 ++ [free {2}] ++ second
  | .largest => first ++ sign 0 1 ++ [.close 0 1, .settle 0 t₁ (some ({0, 2}, fun i _ => if i = 0 then 1 else 0))] ++ second
  | .single => .start 0 0 :: make [0] (two 1 2) ++ sign 0 1 ++
      [bind 0 1 1, .hello 0 3, .deal 0 (two 3 1 both) true 0, .settle 0 t₁ none] ++ make [0] (two 2 1 (led 1 ∅)) ++ sign 0 2
  | .fresh => [.start 0 0, .start 1 0, .hello 0 1, .hello 1 1, deal 0 (two 1), .restore 0 [.empty], deal 1 (two 1)] ++
      sign 0 1 ++ sign 1 1 1
  | .apart => first ++ sign 0 1 ++ [.hello 0 2, deal 0 (two 1 1 (led 0 {t₁}) 2)] ++ sign 0 1 1 ++
      [.hello 0 3, deal 0 (two 1 1 (led 0 {t₁}) 3)] ++ sign 0 1 2
  | .helpers => [.start 0 0, .start 1 1, .hello 0 1, .hello 1 2, deal 0 (three 1), deal 1 (three 2 {1, 2})] ++ sign 0 1 ++ sign 1 2
  | .reports => first ++ sign 0 1 ++ [free] ++ second
  | .compare => [.start 0 0, .start 1 1, .start 2 0, .start 3 1] ++ make [0, 1] (three 1) ++ make [2, 3] (three 2)
  | .unlisted => [.start 0 0, .start 1 1, .hello 0 2, .hello 1 1, deal 0 (three 2), deal 1 (three 1),
      .restore 0 [.empty], .start 0 0] ++ make [0] (three 1) ++ [.restore 1 [.empty], .start 1 1] ++ make [1] (three 2)
  | .stored => []
def makers : Rule → ℕ | .helpers => 3 | _ => 2
def limit : Rule → ℕ | .single | .apart => 2 | _ => 1
/-- The dealt batches in turn. -/
def line : Rule → List (Bat 3)
  | .room => [two 1, two 2 1 (led 0 {t₁})]
  | .once | .fresh => [two 1]
  | .single => [two 1 2, two 2 1 (led 1 ∅)]
  | .apart => [two 1, two 1 1 (led 0 {t₁}) 2, two 1 1 (led 0 {t₁}) 3]
  | .helpers => []
  | _ => [two 1, two 2]
/-- The complete requests. -/
def done : Rule → Finset (Req 3)
  | .once | .fresh => {req 1, req 1 0 1}
  | .single => {req 1, req 1 1, req 2}
  | .apart => {req 1, req 1 0 1, req 1 0 2}
  | _ => {req 1, req 2}

theorem counts_off (r : Rule) (h : r ∉ [Rule.compare, .unlisted, .stored]) : ¬ Counts (off r) :=
  not_counts (B := board 2 (makers r) 1 (limit r)) (r := play r) (bs := line r) (F := done r) (by
    cases r <;> first | exact absurd (by decide) h | decide +kernel)
theorem shares_compare : ¬ Shares (off .compare) :=
  not_shares (B := board 2 3 1 1) (r := play .compare) 0 (b := three 1) (b' := three 2) (by decide +kernel)
theorem shares_unlisted : ¬ Shares (off .unlisted) :=
  not_shares (B := board 2 3 1 1) (r := play .unlisted) 1 (b := three 1) (b' := three 2) (by decide +kernel)
/-- Two parties deal two requests with one digest. -/
theorem knows_apart : ¬ Knows (off .apart) :=
  not_knows (B := board 2 3 1 1) (r := [.start 0 0, .start 1 1, .hello 0 1, .hello 1 1, deal 0 (three 1), deal 1 (three 1 {1, 2}), .admit 0 1 true])
    (i := 0) (b := three 1) (by decide +kernel)
theorem knows_helpers : ¬ Knows (off .helpers) :=
  not_knows (B := board 2 3 1 1) (r := .start 0 0 :: make [0] (three 1) ++ [.admit 0 1 true]) (i := 0) (b := three 1) (by decide +kernel)
theorem controls : Controls := ⟨counts_off, shares_compare, shares_unlisted, knows_apart, knows_helpers⟩
end HelpedWhiteout.Book
