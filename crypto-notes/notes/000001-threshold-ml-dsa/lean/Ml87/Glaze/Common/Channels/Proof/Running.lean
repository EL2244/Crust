import Ml87.Glaze.Common.Channels.Statement.Digest
import Ml87.Glaze.Common.Tools.Law
-- A copy of `Common.Channels.Proof.Running`, cut to what is used here, with no constant changed.
/-! # A collision of the running digest gives a collision of the hash -/
noncomputable section
namespace Common.Channels
open Classical
variable {S C D : Type} (h : S ⊕ D × C → D)

/-- The last inputs at which two chains differ. -/
def parting (s s' : S) : List C → List C → (S ⊕ D × C) × (S ⊕ D × C)
  | c :: l, c' :: l' => if chain h s l = chain h s' l' ∧ c = c' then parting s s' l l'
      else (lastInput h s (c :: l), lastInput h s' (c' :: l'))
  | l, l' => (lastInput h s l, lastInput h s' l')
theorem parting_clash (s s' : S) : ∀ l l' : List C, (s, l) ≠ (s', l') → chain h s l = chain h s' l' →
    (parting h s s' l l').1 ≠ (parting h s s' l l').2 ∧ h (parting h s s' l l').1 = h (parting h s s' l l').2
  | [], [], ne, e => ⟨fun x => ne (by cases x; rfl), e⟩
  | [], _ :: _, _, e => ⟨nofun, e⟩
  | _ :: _, [], _, e => ⟨nofun, e⟩
  | c :: l, c' :: l', ne, e => by
    rw [parting]
    split_ifs with x
    · exact parting_clash s s' l l' (fun y => ne (by cases y; rw [x.2])) x.1
    · exact ⟨fun y => x (Prod.ext_iff.1 (Sum.inr.inj y)), e⟩
theorem card_cast {A : Type} [Fintype A] {k : ℕ} (e : Fintype.card A = 2 ^ k) : (Fintype.card A : ℝ) = 2 ^ k := by
  rw [e, Nat.cast_pow, Nat.cast_ofNat]
end Common.Channels
