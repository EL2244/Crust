import OutsideTables.Statement.Honest
import Common.Laws
/-! # The honest coordinator's list ends by itself

The coordinator serves a list for as many rounds as the list has positions. It never holds more positions than that, which leaves none for a further round. -/
noncomputable section
namespace OutsideTables.Hands
open Common Common.KeyOnly
open MoulinTables (Name Plus Result)
variable {p : Profile} {Q τ β : Type} {A : Q → Type} (h : Hands p Q A τ) (k : Public) (help : Name → Pair) (l : Listing p) (e : Seeds p)

/-- Programs that agree on lists with n more positions agree after these are prepared. -/
theorem fill_congr {f g} : ∀ (n : ℕ) held, f none = g none → (∀ x, x.length = held.length + n → f (some x) = g (some x)) →
    h.fill k l e n held >>= f = (h.fill k l e n held >>= g : Prog Q A β)
  | 0, held, _, y => y held rfl
  | n + 1, held, x, y => by
    simp only [fill, bind_assoc]
    congr 1; funext o
    cases o with
    | none => exact x
    | some o => exact fill_congr n _ x fun z u => y z (by simp at u; omega)
theorem rounds_steps (lead : ℕ → ℕ) : ∀ (n m i : ℕ) held, held.length ≤ l.positions.length → min l.positions.length i ≤ held.length → l.positions.length ≤ i + n →
    h.rounds k help l e lead (n + m) i held = h.rounds k help l e lead n i held
  | 0, 0, _, _, _, _, _ => rfl
  | 0, m + 1, i, held, a, b, c => by
    rw [← Nat.add_assoc, rounds, rounds, show min l.positions.length (max (i + 1) (lead i)) - held.length = 0 by omega, fill, pure_bind]
    simp only [List.getElem?_eq_none (show held.length ≤ i by omega)]
  | n + 1, m, i, held, a, b, c => by
    rw [Nat.add_right_comm, rounds, rounds]
    refine fill_congr h k l e _ _ rfl fun x u => ?_
    dsimp only
    split
    · congr 1; funext z
      cases z with
      | none => exact rounds_steps lead n m (i + 1) x (by omega) (by omega) (by omega)
      | some z => rfl
    · rfl
/-- **Rounds of a list.** Each number of rounds from the number of positions on gives the same program. -/
theorem rounds_same (lead : ℕ → ℕ) (m : ℕ) :
    h.rounds k help l e lead (l.positions.length + m) 0 [] = h.rounds k help l e lead l.positions.length 0 [] :=
  rounds_steps h k help l e lead _ m 0 [] (Nat.zero_le _) (by simp) (by omega)
end OutsideTables.Hands
