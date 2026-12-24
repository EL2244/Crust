import MoulinTables.Proof.Two.Wire.Locks.Rare.Defs
import MoulinTables.Proof.Two.Wire.Locks.Steps

/-! # The invariant of the last board -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

theorem fix_full (ω : Kept R) (x : Post R) (t : Board R × Side R) : fix ω (full C C' x t) = Locks.full C C' ω ⟨true, true, true⟩ x t := by
  rw [full, fix_map, show fix ω ((mix C C' ⟨true, true, true⟩ x t.1).serve (host C C' true) t.2) =
    (mix C C' ⟨true, true, true⟩ x t.1).serve (fun x s => fix ω (host C C' true x s)) t.2 from via_serve ..,
    show (fun x s => fix ω (host C C' true x s)) = hostC C C' ω from funext₂ (fix_host C C' ω)]
  rfl
/-- A list with distinct attempts and at most 16 positions. -/
def Formed (l : Listing p) : Prop := l.positions.length ≤ 16 ∧ (l.positions.map (·.attempt)).Nodup
/-- The open keys are those that have shown, but for keys `ξ` of `C⁺`. -/
def Link (S : Side R) (O : Offs R) : Prop := ∀ c, (∀ n l, c = .gate n l → l ∉ C') → (c ∈ S.opened ↔ O.Opens c)
/-- A call reads nothing that is shut after it. -/
def Blind : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (B : Board R) (S : Side R) (O : Offs R) (x : Post R) (ω : Kept R),
  Locks.Fine (R := R) C C' ε → Link C' S O → (∀ l, B.bases l ≠ none → Formed l) →
  Locks.full C C' ω ⟨true, true, true⟩ x (B, S) = Locks.full C C' (mask C' (after C O B x) ω) ⟨true, true, true⟩ x (B, S)

end MoulinTables.Two.Wire.Locks.Rare
