import Rime.Estimates.Proof.Costs.Size
import Rime.Estimates.Repair.Proof.Costs.Spec
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Costs (parts_length)
section
export Rime.Estimates.Costs (calls_unvia calls_split calls_part calls_member)
end
theorem keyed_le (G : Setting) (h : G.width ≤ 220) : keyed G ≤ (7 * 220 ^ 2 + 94 * 220 + 39) * (8 * 220 + 80) := by
  have := Nat.pow_le_pow_left h 2
  exact Nat.mul_le_mul (by omega) (by omega)
theorem sizes : Sizes := by
  refine ⟨by unfold Ranged; decide, fun ρ h W a b c => ?_⟩
  obtain ⟨x, y, z⟩ := h
  have wd : (Masked.setting ρ W).width ≤ 220 := by
    have := parts_length (Masked.setting ρ W); unfold Setting.width; simp only [Masked.setting] at this ⊢; omega
  have k := keyed_le (Masked.setting ρ W) wd
  have w : Rest.Share.work ρ ≤ 44 * 1001 := Nat.mul_le_mul (by omega) (by omega)
  have v : ρ.n * (ρ.n + 1) ≤ 10 * 11 := Nat.mul_le_mul x (by omega)
  simp only [total, a, b, c]; constructor <;> omega
theorem needed : Needed := fun ρ W C' i l => ⟨fun h => by
  refine ⟨⟨0, 0, 0, none, fun _ => some 0, some ⟨0, 0, 0, 0, fun _ => none⟩, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩, fun e => ?_⟩
  simp only [Rest.Share.toSums, Rest.Share.host, Rest.Share.request, room, List.map_nil, List.countP_nil, h, decide_true, Bool.and_self, if_true] at e
  exact absurd (e 0 (by simp [unif])).1 (by simp), fun ⟨S⟩ k u => by
  refine ⟨⟨0, [], none, fun _ => none, none, fun _ => ⟨some S, some (u, fun _ => some (0, []))⟩⟩, fun e => ?_⟩
  simp only [Shown.toShown, Shown.host, Shown.request] at e
  have e := Law.calls_map.1 (Law.calls_map.1 e)
  have e := calls_unvia (fun y => by exact ⟨Sum.inl (.f y), rfl, _, rfl⟩) e
  have one : #{m : Fin ρ.K | decide (m = k)} ≤ 4 := by simp [filter_eq']
  simp only [Shown.reply, one, and_self, if_true] at e
  have e := calls_part (Law.calls_map.1 e) k
  simp only [decide_true, Option.filter_some, if_true, Option.elim] at e
  exact absurd e.1 (by simp), fun gid sid vs => ⟨⟨⟨0, [], some 0, fun _ => some 0, none, fun _ => ⟨none, none⟩⟩, fun e => by
  simp only [Shown.toShown, Shown.host, Option.isSome_some, implies_true, and_self, if_true] at e
  exact absurd e.1 (by simp)⟩, ⟨0, 0, 0, none, some 0, fun _ => some 0, false, none, fun _ => ⟨none, none⟩, []⟩, fun e => by
  have e := calls_unvia (fun z => by cases z <;> exact ⟨_, rfl, _, rfl⟩) e
  simp only [Dealt.answer, Option.isSome_some, implies_true, and_self, if_true] at e
  exact absurd (calls_member (Law.calls_map.1 e) (List.mem_finRange i)).1 (by simp)⟩⟩
end Rime.Estimates.Repair.Costs
