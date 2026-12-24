import Refine.RimeWider.Witness.Keys
/-! # Witnesses -/
namespace Refine.RimeWider

theorem Witness.ramp_of (h : Refines) : SessionRuns 1 := Witness.session_runs h Witness.calm_seven Witness.seven_mem rfl
theorem Witness.groups_of (h : Refines) : SessionRuns 2 := Witness.session_runs h Witness.calm_three Witness.three_mem rfl
theorem Witness.keys_of (h : Refines) : KeysRun := Witness.keys_run Witness.calm_seven Witness.seven_mem h
open Classical Witness Common in
theorem Witness.drops : Drops := by
  let t : Relay := ⟨⟨seven, [], false⟩, [[], [], [], [], List.replicate 8000 1, []]⟩
  let v : List Bytes := List.replicate 10 (zeros 4659)
  have len (φ : Fns) : ∀ j ∈ seven.parties, v[j - 1]!.length = seven.bodyLen φ 7 j + 4627 := fun j hj => by
    have : 1 ≤ j ∧ j ≤ 10 := mem_parties.1 hj
    rw [getElem!_pos v _ (by simp [v]; omega), List.getElem_replicate, List.length_replicate]; rfl
  refine ⟨⟨{ toy seven with verify := fun _ _ _ _ => false }, t, v, seven_mem, rfl, by decide, len _,
    need_then ⟨rfl, by decide⟩ ?_⟩, toy seven, t, v, 1, seven_mem, need_then ⟨rfl, by decide⟩
      (need_then (fun j hj => ⟨hj, by decide, len _ j hj, rfl⟩) ?_)⟩
  · rw [need, if_neg fun k => Bool.noConfusion (k 1 (by decide)).2.2.2]; rfl
  · have bad : ¬ (t.seen.round = 7 → Run.Opens (toy seven) (Relay.seen { t with replies := t.replies ++ [v.flatten] }) 1) := fun k =>
      absurd (congrArg List.head? ((H_mute "contribution" ..).symm.trans (k rfl).1)) (by decide +kernel)
    rw [blame, show t.d.ρ.parties = 1 :: List.range' 2 9 from rfl, List.find?_cons, @decide_eq_true _ (_) bad]
    rfl
theorem Witness.met : Met :=
  have s := Witness.sized Witness.seven
  ⟨_, { Witness.toy Witness.seven with shake := Fips204.Keccak.shake256 },
    Witness.computes ⟨s.identity, s.sign, s.ek, s.enc, s.dec, s.weights⟩, rfl⟩
end Refine.RimeWider
