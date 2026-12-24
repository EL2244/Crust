import SeedEngine.Main
import SeedEngine.Witness.GamePrivate
/-! # The engine hides a private value on the small setting

The premises of `HidesReal` can be met by a choice of private values. The premise `Program.Guards` is asked of all programs of
the profile, so one program with an address on its input breaks it for all choices. -/
noncomputable section
namespace SeedEngine.Witness.Private
open Common Finset Function Classical Setting Small

/-- **The premises can be met.** An environment that reads no result tells the values 0 and 1 of holder 1 apart with advantage at
most twice the bound, which is under 1/100 at counts of 40. -/
theorem engine_hides : (∀ x, (choice x).Fair (profile fun _ => input none) ∧ (choice x).a false ≠ (choice x).a true) ∧
    (∀ (α : Type) (A : G.Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking (profile fun _ => input none) b))) →
      A.Calls (fun | .inl (.result ..) => true | _ => false) 0 →
      statDist ((real (profile fun _ => input none)).law (A.via (taking (profile fun _ => input none) false)))
        ((real (profile fun _ => input none)).law (A.via (taking (profile fun _ => input none) true))) ≤
          2 * bound (profile fun _ => input none) N q 0) ∧
    2 * bound (profile fun _ => input none) ⟨40, 40, 40, 40, 40⟩ q 0 < 1 / 100 := by
  refine ⟨hidden.2.2.2.1, fun α A N hN no => ?_, ?_⟩
  · refine hidesReal G Small.ok _ matching (profile_ok fun _ => good none) q 0 (by decide)
      (fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge) (.inr fun x y k => by cases k; exact not_nonempty_empty) α A N hN
      (.inr ⟨no.of_le fun c k => by rcases c with c | c | c <;> first | exact k | (cases c <;> exact k), fun x y k => ?_,
        .inr fun x y k => by cases k; exact hidden.2.2.1⟩)
    cases k
    exact fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩
  · simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (G.ring (.odd ())).Λ = q from residues_Z]
    norm_num

/-- The program with an address on its input, or the one with none. -/
def mixed (x : Name) : G.Program := if x.choice then input (some true) else input none

/-- **One program with an address breaks the premise for the profile.** -/
theorem mixed_out : (profile mixed).Ok matching ∧
    (∀ x : Name, x.choice = false → (choice x).Fair (profile mixed) ∧ (mixed x).Guards (matching (mixed x))) ∧
    ¬ ∀ x y, (profile mixed).parse x = some y → y.prog.Guards (matching y.prog) := by
  refine ⟨profile_ok fun x => ?_, fun x hx => ?_, fun k => ?_⟩
  · unfold mixed
    split_ifs <;> exact good_input (Subset.refl _) _ fun _ _ k => by cases k; exact ⟨rfl, Subset.refl _⟩
  · have e : mixed x = input none := by simp [mixed, hx]
    refine ⟨⟨show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide, fun y k => ?_⟩, by rw [e]; exact hidden.2.2.1⟩
    cases k
    show (mixed x).Sealed ∧ (mixed x).Blind _ _ _
    rw [e]
    exact ⟨sealed, blind none ..⟩
  · exact unguarded (k ⟨true, default, default, default⟩ _ rfl)

end SeedEngine.Witness.Private
