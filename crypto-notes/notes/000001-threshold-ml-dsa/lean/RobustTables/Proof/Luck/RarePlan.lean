import RobustTables.Proof.Luck.Plan

/-! # The five tests: what the record shows -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
variable {p : Profile} {X : Firm p}

/-- The entries of the record that stand for one counted call. -/
def Counted : (Bytes ⊕ X.Order) ⊕ Check p × Salt × Set Item → Bool
  | .inl (.inr (.late _)) | .inl (.inr (.early _)) | .inr _ => true | _ => false
/-- The cells that the entries of the record have called are fixed or in the table. -/
structure Read (C : Finset p.Party) (P : Cell X → Prop) (L : X.Log) (T : Tabs X) : Prop where
  late : ∀ z, .inl (.inr (.late z)) ∈ L → P (aft z) ∨ T (aft z) ≠ none
  early : ∀ z, .inl (.inr (.early z)) ∈ L → P (fore z) ∨ T (fore z) ≠ none
  check : ∀ x s M, .inr (x, s, M) ∈ L → P (aft (.lanes x.v x.i s)) ∨ T (aft (.lanes x.v x.i s)) ≠ none
  row : ∀ S c, .inl (.inr (.account S c)) ∈ L → ∀ j ∈ S \ C, ∀ d mine ψ, c j = .inr (.row d mine ψ) → P (aft (.weights d)) ∨ T (aft (.weights d)) ≠ none
/-- At each end the table holds these cells and those that the cheaters have called, and the count of calls bounds the record. -/
def Logged : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (key : Key) (next : Books p → Turn p) (n h h' m : ℕ)
  (ν : (z : Cell X) → PMF z.Val) (P : Cell X → Prop) (g : X.Fixed), (noted C Z Q next n).Calls h h' m →
  ∀ r ∈ (lawWith (mixed ν P g) (played C C' Q key (noted C Z Q next n)) fun _ => none).support,
    Read C P r.1.1.2.2 r.2 ∧ r.1.1.2.2.countP Counted ≤ h' ∧ ∀ z v, ¬ P (fore z) → r.1.1.2.1.asked z = some v → r.2 (fore z) = some v

end RobustTables.Luck
