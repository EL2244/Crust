import Refine.MoulinHelpedSealed.ChosenMoves.Witness
import Refine.MoulinHelped.Witness.Party
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Main
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Laid Formed part keyHashAt ShareIs)
variable {G : Setup}
set_option exponentiation.threshold 2100
/-- Two committees of four machines, of which the first of each is corrupt. -/
def eight : Setup := ⟨8, 2 ^ 64, 2 ^ 23, 2 ^ 64, 1, 2 ^ 64, {⟨0, by norm_num⟩, ⟨4, by norm_num⟩}, fun j => j.val / 4, fun j => j.val % 4 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem eight_off {ρ : ℕ} (h : 1 < ρ) : eight.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => by
  have a : j.val / 4 = ρ := (mem_filter.1 m).2
  have : j.val < 8 := j.2
  omega
theorem eight_laid : Laid eight := by
  refine ⟨⟨fun j => ⟨Nat.le_add_left .., by show j.val % 4 + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩, fun ρ => ?_⟩
  · have u : a.val / 4 = ρ := (mem_filter.1 ha).2
    have v : b.val / 4 = ρ := (mem_filter.1 hb).2
    have h : a.val < b.val := h
    show a.val % 4 + 1 < b.val % 4 + 1; omega
  all_goals rcases ρ with _ | _ | ρ
  · exact ⟨by decide, .inr ⟨by decide, by decide, rfl⟩⟩
  · exact ⟨by decide, .inr ⟨by decide, by decide, rfl⟩⟩
  · rw [eight_off (by omega)]; exact ⟨by simp, .inl rfl⟩
  · decide
  · decide
  · rw [eight_off (by omega)]; simp
/-- The bytes of a committee of four, whose keys repeat the bytes a to a + 3, and whose free bytes repeat z. -/
def four (a : ℕ) (z : Fin 256 := 0) : Bytes := [2, 4, 72, 1] ++ ((List.range 4).flatMap (fun k => List.replicate 1568 (.ofNat 256 (a + k))) ++ List.replicate 96 z)
theorem four_key (a z) (j : Party eight) : keyAt (four a z) j = List.replicate 1568 (.ofNat 256 (a + j.val % 4)) := by
  show ((four a z).drop (4 + 1568 * (j.val % 4 + 1 - 1))).take 1568 = _
  rw [four, ← List.drop_drop, List.drop_left' (by rfl), Nat.add_sub_cancel,
    key_at (fun k => List.length_replicate) _ _ ((Nat.mod_lt _ (by norm_num)).trans_eq List.length_range.symm), List.getElem_range]
/-- The seeds: corrupt machines have other keys than their places list. -/
def seedsAt (j : Party eight) : Dig := fun _ => .ofNat 256 (if j.val % 4 = 0 then j.val + 8 else j.val)
theorem rep_inj {a b : ℕ} (u : a < 256) (v : b < 256) (e : List.replicate 1568 (Fin.ofNat 256 a) = List.replicate 1568 (Fin.ofNat 256 b)) : a = b := by
  have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 e)
  simp only [Fin.val_ofNat] at this; omega
theorem eight_bad (j : Party eight) : j ∈ eight.corrupt ↔ j.val % 4 = 0 := by revert j; decide
theorem four_size (a z) : (four a z).length = 100 + 1568 * 4 := by
  rw [four]; simp only [List.length_append, List.length_flatMap, List.length_replicate, List.map_const', List.sum_replicate, List.length_range, List.length_cons, List.length_nil]; norm_num
theorem four_lists {pk : Party eight → Bytes} (h : ∀ j ∉ eight.corrupt, pk j = List.replicate 1568 (.ofNat 256 j.val)) {ρ} (u : ρ ≤ 1) (z) : Lists pk (four (4 * ρ) z) ρ := by
  have c : #(eight.members ρ) = 4 := by interval_cases ρ <;> decide
  refine ⟨card_pos.1 (by omega), by rw [c, four_size], by rw [c]; exact List.take_left' rfl, fun j _ => by rw [four_key]; exact List.length_replicate, fun j m => ?_⟩
  have a : j.val / 4 = ρ := (mem_filter.1 (mem_sdiff.1 m).1).2
  rw [four_key, h j (mem_sdiff.1 m).2]; congr 2; omega
theorem honest_seeds (j) (n : j ∉ eight.corrupt) : (Refine.Helped.Witness.scheme.gen (seedsAt j)).1 = List.replicate 1568 (.ofNat 256 j.val) := by
  show List.replicate 1568 (Fin.ofNat 256 (if _ then _ else _)) = _
  rw [if_neg fun u => n ((eight_bad j).2 u)]
theorem both_keys (j : Party eight) : keyAt (if eight.committee j = 0 then four 0 else four 4) j = List.replicate 1568 (.ofNat 256 j.val) := by
  have : j.val < 8 := j.2
  show Making.keyAt (if j.val / 4 = 0 then four 0 else four 4) j = _
  split_ifs <;> rw [four_key] <;> congr 2 <;> omega
theorem new_alone (j : Party eight) (l : Lists (fun j => (Refine.Helped.Witness.scheme.gen (seedsAt j)).1) (four 4) (eight.committee j)) : eight.committee j = 1 := by
  have a : j.val < 8 := j.2
  by_contra n
  have z : eight.committee j = 0 := by have : j.val / 4 ≠ 1 := n; show j.val / 4 = 0; omega
  have := l.2.2.2.2 ⟨1, by decide⟩ (by rw [z]; decide)
  rw [four_key] at this
  exact absurd (rep_inj (a := 5) (b := 1) (by omega) (by omega) this) (by decide)
theorem move_ok (rho v) : (MoulinHelped.Task.reshare (G := eight) (eight.members 0) ⟨0, 0, 0, rho, v⟩ 1).Ok :=
  ⟨Subset.rfl, (by decide : (eight.members 0).Nonempty), (by decide : 2 ≤ #(eight.members 0)), one_ne_zero, rfl, by decide⟩
theorem move_takes (rho v i) : Takes (fun j => (Refine.Helped.Witness.scheme.gen (seedsAt j)).1) Refine.Helped.Witness.scheme i (.reshare (eight.members 0) ⟨0, 0, 0, rho, v⟩ 1) (four 0, four 4) := by
  refine ⟨four_lists honest_seeds zero_le_one 0, four_lists honest_seeds le_rfl 0, fun a _ b _ e => ?_, fun j _ => ?_⟩
  · have u : a.val < 8 := a.2; have v : b.val < 8 := b.2
    exact Fin.ext (rep_inj (by omega) (by omega) (((both_keys a).symm.trans e).trans (both_keys b)))
  · show (Making.keyAt (if _ then four 4 else four 0) j).length = 1568
    split_ifs <;> rw [four_key] <;> exact List.length_replicate
theorem eight_suits (wide : System.Platform.numBits = 64) : Suits eight Refine.Helped.Witness.scheme := ⟨eight_laid, Refine.Helped.Witness.sized, fun _ => List.length_replicate, wide⟩
theorem met_holds : Met := fun wide => by
  refine ⟨eight, ⟨.ofNat 256⟩, Refine.Helped.Witness.scheme, eight_suits wide, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_,
    ⟨⟨eight_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, eight]⟩, by norm_num [own, eight]⟩, rfl, by decide,
    fun ρ h => by interval_cases ρ <;> decide, seedsAt, four 0, four 4, fun i j e => ?_, fun j m e => ?_, new_alone, fun _ _ => ⟨move_ok .., move_takes _ _⟩⟩
  · have u : i.val / 4 = a := (mem_filter.1 hi).2
    have v : j.val / 4 = b := (mem_filter.1 hj).2
    have : i.val < 8 := i.2; have : j.val < 8 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · have a : i.val < 8 := i.2; have b : j.val < 8 := j.2
    have := rep_inj (by split <;> omega) (by split <;> omega) e
    exact Fin.ext (by split_ifs at this <;> omega)
  · have a : j.val < 8 := j.2
    have := rep_inj (by omega) (by split <;> omega) ((both_keys j).symm.trans e)
    rw [if_pos ((eight_bad j).1 m)] at this; omega
end Refine.MoulinHelpedSealed.ChosenMoves
