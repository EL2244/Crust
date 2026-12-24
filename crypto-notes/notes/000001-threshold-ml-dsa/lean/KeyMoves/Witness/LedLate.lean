import KeyMoves.Witness.LifeStart

/-! # The coordinator of a set-up on late links, and beside an honest line that is not good

* `late_once`: one late round of one good line voids the claim that a record comes.
* `left_over`: the run on the lines that are left ends with no record and nobody out.
* `late_admit`: on late links a run may give a record that no place has admitted.
* `honest_named`: an honest line that is not good is identified.

These are controls on the premises of `NamesInSetup` and `RecordComes`. Each is one course on one table. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- An adversary that makes no act and sends nothing. Its memory counts the turns. -/
def mute (late : ℕ → Role → Bool) : Cheats T₀ ℕ :=
  { acts := fun x _ => .ret (x + 1), late, keys := fun _ _ => none, disputes := fun _ _ => none, coins := fun _ _ _ => none
    tags := fun _ _ _ => false, complaint := fun _ _ => none, halves := fun _ _ => none, parts := fun _ _ _ => none, entries := fun _ _ => none
    signs := fun _ _ => false, deals := fun _ _ => none, seals := fun _ _ => none, checks := fun _ _ => none, vector := fun _ _ => none, early := fun _ _ => none }
/-- The code of the coordinator, after the honest lines 1, 2 and 3 have entered. Line 4 is named. -/
def entered {α : Type} (c : Led T₀ ℕ α) : Option (α × ℕ × State T₀ × (ℕ → F × F)) :=
  ((enterAll D₁ K₁).ends steps₁ table).bind fun r => tabVal table (c (0, r.2))

/-- `leadOn`, with the invited lines of each further run written out. -/
def leadAt (A : Cheats T₀ ℕ) (G : Finset ℕ) : List (Finset ℕ) → Finset ℕ → Led T₀ ℕ (Option (Finset ℕ × T₀.Name))
  | [], _ => pure none
  | J :: Js, I => do
    match ← lead D₁ (picks D₁) A K₁ .whole G I with
    | (_, some z) => pure (some z)
    | (out, none) =>
      (if I \ (out.map (·.1.index)).toFinset = J then leadAt A G Js J
        else leadOn D₁ (picks D₁) A K₁ .whole G Js.length (I \ (out.map (·.1.index)).toFinset))
theorem leadAt_eq (A G) : ∀ Js I, leadOn D₁ (picks D₁) A K₁ .whole G Js.length I = leadAt A G Js I
  | [], _ => rfl
  | J :: Js, I => by
    rw [List.length_cons, leadOn, leadAt]
    refine bind_congr fun ⟨out, z⟩ => ?_
    cases z with
    | some z => rfl
    | none =>
      dsimp only
      split_ifs with h
      · rw [h, leadAt_eq A G Js J]
      · rfl

/-- All premises of `RecordComes` hold but the one on timely links. Line 3 is late once, in round 0, and three runs give no record, where two would serve. -/
theorem late_once : (∃ r ∈ entered (pure ()), Ready D₁ r.2.2.1 K₁ .whole {1, 2, 3} K₁.all) ∧
    (∀ L ∈ K₁.all.powerset, {1, 2, 3} ⊆ L → (D₁.forest K₁ .whole L).Fits D₁ L K₁ .whole) ∧
    ∃ r ∈ entered (leadOn D₁ (picks D₁) (mute fun x j => x = 1 ∧ j = old 3) K₁ .whole {1, 2, 3} 3 K₁.all), r.1 = none := by
  rw [show leadOn D₁ (picks D₁) _ K₁ .whole _ 3 _ = _ from leadAt_eq _ _ [{1, 2}, {1, 2}, {1, 2}] _]
  decide +kernel
/-- The rule fails on the lines 1 and 2, so the run stops before the task. All links are timely. -/
theorem left_over : ∃ r ∈ entered (lead D₁ (picks D₁) (mute fun _ _ => false) K₁ .whole {1, 2} {1, 2}), r.1.1 = [] ∧ r.1.2 = none := by decide +kernel
/-- All good lines are late at Admit only. They count as silent, and the loop stops on this record. -/
theorem late_admit : ∃ r ∈ entered (leadOn D₁ (picks D₁) (mute fun x _ => x = 7) K₁ .whole {1, 2, 3} 2 K₁.all),
    ∃ z ∈ r.1, z.2 ∉ r.2.2.1.past.admitted := by decide +kernel
/-- Line 3 is honest and sits, but it has no link to the coordinator. The adversary sends leaves with no signature in its name. -/
theorem honest_named : 3 ∉ K₁.bad D₁ ∧ (∃ r ∈ entered (pure ()), Seated r.2.2.1 K₁ {3} ∧ Ready D₁ r.2.2.1 K₁ .whole {1, 2} K₁.all) ∧
    ∃ r ∈ entered (lead D₁ (picks D₁) { mute fun _ _ => false with
      keys := fun _ i => if i = old 3 then some ((0, 0), fun _ => ⟨old 0, old 0, 0, ⟨0, .own 0⟩, .own 0, .own 0⟩) else none } K₁ .whole {1, 2} K₁.all),
    r.1.1 = [(old 3, true), (old 4, false)] := by decide +kernel

end KeyMoves.Witness
