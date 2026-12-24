import RobustTables.Proof.Coded.Plan

/-! # The inputs of the digests under their decoded names -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}

/-- The name of a further oracle in the game on functions. -/
def Extra.read : Extra Y C → Y.Extra C | .inl z => .inl z.read | .inr u => .inr u
def Extra.back : (z : Extra Y C) → Ledger.Extra.Val z.read → z.Val
  | .inl (.name ..), v | .inl (.step ..), v | .inl (.summary _), v | .inl (.sketch ..), v | .inl (.pad ..), v | .inr _, v => v
theorem Extra.read_injective (inputs : CodedInputs) : Injective (Extra.read (Y := Y) (C := C)) := by
  rintro (a | a) (b | b) e
  · exact congrArg Sum.inl ((inputs p X Y C).2.2.2.1 (Sum.inl.inj e))
  · cases e
  · cases e
  · rfl
theorem Extra.law_back (z : Extra Y C) : (Ledger.Extra.law z.read).map z.back = z.law := by
  rcases z with (_ | _ | _ | _ | ⟨_ | _ | _, _, _⟩) | _ <;> exact PMF.map_id _
def Oracle.read : Oracle Y C → Y.Oracle C | .inl z => .inl z | .inr z => .inr z.read
def Oracle.back : (z : Oracle Y C) → Ledger.Oracle.Val z.read → z.Val | .inl _, v => v | .inr z, v => z.back v

theorem gameNames_of (beside : RenamesBeside) (inputs : CodedInputs) : GameNames := by
  intro p X _ Y _ C η ν logs G
  rw [oraclesBy, show Y.oraclesBy C η ν = _ from RobustTables.Sworn.oracles_eq (η, ν)]
  refine (beside _ _ _ _ (RobustTables.Sworn.laws Y C (η, ν)) _ Oracle.read Oracle.back ?_ ?_ Y.Γ p.N logs Prop G).trans ?_
  · rintro (a | a) (b | b) e
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · cases e
    · cases e
    · exact congrArg Sum.inr (Extra.read_injective inputs (Sum.inr.inj e))
  · rintro ((((z | z) | z) | z) | z)
    iterate 4 exact PMF.map_id _
    exact Extra.law_back z
  · congr 2
    funext z
    rcases z with (z | (_ | _ | _ | _ | _) | _) | z <;> rfl

end RobustTables.Coded.Sworn
