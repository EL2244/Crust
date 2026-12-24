import SeedEngine.Witness.ProgramPlainOk
import SeedEngine.Proof.Game.MendShields

/-! # Two plain programs shield lasting values -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting Proof.Plain Sizes

variable (Z : Sizes)

theorem first_shields : (first Z).Shields (matching (first Z)) := by
  refine wiredShields _ _ _ _ _ (first_shape 2) first_plain.1 (fun k => (k Place.shown).elim) ?_
  rintro (_ | _ | _ | _) (_ | _) u ⟨⟩ ht
  exacts [built_kept rfl rfl .gate trivial rfl, built_input rfl rfl .bit trivial rfl, (nomatch ht), (nomatch ht)]

theorem second_shields (rid : Digest) : (second Z rid).Shields (matching (second Z rid)) := by
  refine wiredShields _ _ _ _ _ (second_shape 2 rid) (second_plain rid).1 (fun _ p S φ k => ?_) ?_
  · rcases k with k | ⟨how, k⟩ <;> cases p <;> cases k
    refine ⟨fun t ht => ?_, nofun⟩
    cases List.mem_singleton.1 ht
    exact ⟨placed_carry _ rfl rfl, placed_carry _ rfl rfl, rfl⟩
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩ ht
    cases ht

/-- **The premises on hiding can be met.** Both programs meet the rules and shield lasting values. The first has a tag on a
lasting wire, a bare place and outputs with addresses, and the second carries these outputs. -/
theorem plain_shields (width : ℕ) : (G Z).corrupt ⊆ (G Z).plus.1 ∧ ∀ x y, (profile (parse Z) width).parse x = some y →
    y.prog.Good (matching y.prog) (profile (parse Z) width) ∧ y.prog.Shields (matching y.prog) := by
  refine ⟨(Z.setting_ok _).within, ?_⟩
  rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩
  exacts [⟨first_good Z _, first_shields Z⟩, ⟨second_good Z _ rid, second_shields Z rid⟩]

end SeedEngine.Witness.Pair
