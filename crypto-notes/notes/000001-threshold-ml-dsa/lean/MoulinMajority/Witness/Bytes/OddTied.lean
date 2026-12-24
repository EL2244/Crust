import MoulinMajority.Proof.Combined.SplitLast
import MoulinMajority.Witness.Bytes.PartAlone
import MoulinMajority.Witness.OnBytes.Kit
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (fixed_bind fixed_pure fixed_map)

abbrev odK : Kit G₁ := ByteMove.Wit.plainKit

def odOut (b : Bool) : LayerOutput G₁ (End G₁) := ((far, none, b), (true, .shareModP 5 x₀), held₀)

theorem od_lost (g : Oracles) (level : ℕ) (o : LayerOutput G₁ (End G₁)) (ho : o.1.1 = far) (hn : o.1.2.1 = none)
    (hd : o.2.2 = held₀) : fixed g (lost level o st₀) = PMF.pure false := by
  rw [split, fixed_map, parts_eq g level o st₀ (none_elim g level o st₀ hn) (w := false)
    (by rw [ho]; exact far_wins g _ _ _ (by simp [st₀])) (broken_nil g _ rfl) (u := false) (r := false) ?_ ?_, PMF.pure_map]
  · rfl
  · rw [hd]; simp [SharesMisfiled, held₀, st₀]
  · exact decide_eq_false (ungranted_nil _ st₀ rfl)

def odAt (recs : List (Party G₁ × Bytes × KeyInfo × (Party G₁ → ℕ))) : (Wires G₁ × Unit × GameState G₁) × (Safe G₁ × KemState G₁) :=
  (({ pk := fun _ => [], stored := recs }, (), (GameState.init.1, st₀)), ({ pk := fun _ => [] }, (fun _ _ => 0, [])))

def odTab : (z : (game odK 0).Z) → (game odK 0).V z := fun z => ((game odK 0).ν z).support_nonempty.some

theorem od_tied : Tied := by
  refine ⟨G₁, odK, odTab, odOut false, odAt [(j₁, [], key₁, fun _ => 0)], ByteMove.Wit.plain_ok, ?_, ?_⟩
  all_goals unfold Says
  all_goals
    let gt : (y : ByteMove.YPass.ZZ odK) → ByteMove.YPass.VV odK y := fun | .inl e => e.elim | .inr z => odTab z
    have hr (p : Prog (ByteMove.YPass.ZZ odK) (ByteMove.YPass.VV odK) Bool) : fixed odTab (raise p) = fixed gt p :=
      Linking.Mch.fixed_via _ _ _ (fun y => by rcases y with e | z; exact e.elim; rfl) p
    refine (hr _).trans ?_
  · exact (Split.core_fixed odK gt _ _).trans (od_lost _ 0 _ rfl rfl rfl)
  · refine (Split.game_fixed odK gt (lost 0) _ _).trans ?_
    refine (congrArg (PMF.map _) (od_lost (Split.ora odK gt) 0 (odOut false) rfl rfl rfl)).trans ?_
    rw [PMF.pure_map]
    congr 1
    simp [Split.Loose, ByteMove.Matches, odAt, st₀]
end MoulinMajority.OnBytes.Witness
