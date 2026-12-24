import SeedEngine.Witness.ProgramPlain
import SeedEngine.Witness.ProgramFrame
import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.Sharing

/-! # Both programs have the sizes and layouts that the rules ask for -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting Proof.Plain Sizes

variable {Z : Sizes}

theorem first_framed : Framed (first Z) := ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem second_framed (rid : Digest) : Framed (second Z rid) :=
  ⟨rfl, rfl, rfl, fun h => absurd h not_nonempty_empty, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem card_names : Fintype.card (names Z).Place + Fintype.card (names Z).Claim ≤ 2 ^ 14 := by
  have : Fintype.card Place = 30 := (Fintype.card_congr (proxy_equiv% Place)).symm.trans (by simp)
  change Fintype.card Place + Fintype.card Unit ≤ _
  rw [this]
  simp

theorem first_shape (width : ℕ) : (first Z).Shape (profile (parse Z) width) := by
  have hF := first_framed (Z := Z)
  refine hF.shape _ _ card_names ⟨?_, ?_⟩ ?_ (fun p => ⟨?_, ?_⟩) (by decide : 1 ≤ 5) ?_ ?_
    (fun _ => ⟨le_rfl, le_rfl, by simp, by simp⟩)
    (fun j hj l _ => ⟨Proof.gamma.1, fun i => ⟨placed_held _ _ _ _ _, ?_⟩⟩) fun _ => placed_known _ _ _ _
  · rintro p S φ - (h | ⟨how, h⟩) <;> cases p <;> cases h <;> simp
  · rintro c j φ - ⟨⟩
    simp
  · rintro (_ | _ | _)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr ⟨rfl, nofun, ?_, ?_⟩
      · rintro p S φ hp -
        cases p <;> cases hp
      · rintro c j φ ⟨⟩
  · cases p
    case gate =>
      refine ⟨(by decide : 1 ≤ 2), hF.panel _, ⟨fun t ht => ?_, nofun⟩, hF.checks _⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_held _ _ _ _ _, placed_drawn _ _ _, rfl⟩
    case shown =>
      refine ⟨(by decide : 1 ≤ 3), hF.panel _, ⟨nofun, fun w hw => ?_⟩, hF.checks _⟩
      rcases List.mem_pair.1 hw with rfl | rfl
      exacts [placed_held _ _ _ _ _, placed_drawn _ _ _]
    case total =>
      refine ⟨le_rfl, subset_rfl, fun w hw => ?_, fun _ => many'⟩
      cases List.mem_singleton.1 hw
      exact placed_drawn _ _ _
    case tag =>
      refine ⟨le_rfl, hF.panel _, ⟨fun t ht => ?_, nofun⟩, fun _ _ => mem_univ _⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_known _ _ _ _, placed_map _ (placed_last (first Z) trivial rfl) _, rfl⟩
    all_goals exact ⟨le_rfl, mem_univ _⟩
  · cases p <;> exact Nat.le_of_ble_eq_true rfl
  · rintro c j φ ⟨⟩
    refine ⟨fun t ht => ?_, fun w hw => ?_⟩
    · cases List.mem_singleton.1 ht
      exact ⟨⟨placed_known _ _ _ _, known_known _ _ _⟩, ⟨placed_known _ _ _ _, known_known _ _ _⟩, rfl⟩
    · cases List.mem_singleton.1 hw
      exact ⟨placed_held _ _ _ _ _, known_held _ _ _ _⟩
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    · exact ⟨placed_held _ _ _ _ _, nofun⟩
    · exact ⟨placed_held _ _ _ _ _, fun j hj => mem_singleton.1 hj ▸ known_held _ _ _ _⟩
    · exact ⟨placed_mask _ _ _ _, nofun⟩
    · exact ⟨placed_known _ _ _ _, fun j hj => mem_singleton.1 hj ▸ known_known _ _ _⟩
  · cases mem_singleton.1 hj
    exact known_held _ _ _ _

theorem second_shape (width : ℕ) (rid : Digest) : (second Z rid).Shape (profile (parse Z) width) := by
  have hF := second_framed (Z := Z) rid
  have hc {c} (b : Bool) : (second Z rid).Placed c (Wire.carry (G := G Z) 0 .bit b) :=
    placed_carry _ (a := ⟨rid, b, 0, if b then {0} else ∅⟩) rfl rfl
  refine hF.shape _ _ card_names ⟨?_, ?_⟩ (fun _ => .inl rfl) (fun p => ⟨?_, ?_⟩) le_rfl ?_ ?_
    (fun h => absurd h not_nonempty_empty) (fun j hj => absurd hj (notMem_empty j)) fun _ => placed_public _ _ _
  · rintro p S φ - (h | ⟨how, h⟩) <;> cases p <;> cases h <;> simp
  · rintro c j φ - ⟨⟩
    simp
  · cases p
    case gate =>
      refine ⟨le_rfl, hF.panel _, ⟨fun t ht => ?_, nofun⟩, hF.checks _⟩
      cases List.mem_singleton.1 ht
      exact ⟨hc _, hc _, rfl⟩
    case bit => exact ⟨le_rfl, mem_univ _⟩
    all_goals rfl
  · cases p <;> exact Nat.le_of_ble_eq_true rfl
  · rintro c j φ ⟨⟩
    refine ⟨nofun, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl
    exacts [⟨placed_held _ _ _ _ _, known_held _ _ _ _⟩, ⟨hc _, known_carry _ _ (mem_singleton_self _)⟩]
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    exact ⟨placed_held _ _ _ _ _, nofun⟩

end SeedEngine.Witness.Pair
