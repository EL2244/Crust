import Refine.PingoHelped.Proof.Plans
/-! # Bounds on the level -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)

theorem levels_teams (x : Plan) (hv : x.Valid) (k : x.line.kind = 1) : x.level ≤ x.row.N - x.row.f := by
  have r := hv.rowed
  have nd : x.line.dealt = false := by
    cases d : x.line.dealt
    · rfl
    · have := (hv.fine.2.2.2.1 d).1; omega
  have cb := Plan.first_teams (i := 0) hv k
  generalize x.first 0 = A at cb
  have each (G) (hG : G ∈ x.lists) : size G ≤ x.row.N - x.row.f := by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hG
    have one := cb.2.2 m hm
    rw [if_neg (by omega), getElem!_pos x.lists m hm] at one
    have lt := hv.parted.lt hG
    generalize x.lists[m] = G at *
    have u := Finset.card_union_add_card_inter (members A).toFinset (members G).toFinset
    have i1 : (members A).toFinset ∩ (members G).toFinset = (members (A &&& G)).toFinset := by
      ext p; simp [mem_members, Nat.testBit_and]; tauto
    have sub : (members A).toFinset ∪ (members G).toFinset ⊆ Finset.range x.row.N := fun p hp => by
      simp only [Finset.mem_union, List.mem_toFinset, mem_members, Finset.mem_range] at hp ⊢
      rcases hp with hp | hp
      · exact lt_of_bit (within_lt.1 cb.1) hp.2
      · exact lt_of_bit lt hp.2
    have c := Finset.card_le_card sub
    rw [i1, ← size_eq_card, ← size_eq_card, ← size_eq_card, one, cb.2.1] at u
    rw [Finset.card_range] at c
    omega
  unfold Plan.level Plan.widest
  rw [if_neg (by omega), if_pos k, nd]
  refine _root_.max_le ((Refine.PingoHelped.max_le ..).2 ⟨by omega, fun v hv' => ?_⟩) (by simp; omega)
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hv'
  exact each G hG
theorem levels : Levels := fun x hv => by
  have s := hv.small
  have r := hv.rowed
  have est : ∀ l ∈ allLines, ∀ e ∈ l.estimates, l.kind = 0 ∧ e.1 ≤ l.base.N - l.base.active + 1 := by decide +kernel
  refine ⟨s.level.2.2.1, fun G hG => (s.holders.2.2 G hG).2.2.trans s.level.2.1, fun e he => ?_, fun d => ?_, if k : x.line.kind = 1 then levels_teams x hv k else ?_⟩
  · obtain ⟨k, b⟩ := est _ hv.line e he
    refine b.trans (le_trans ?_ s.level.2.1)
    simp [Plan.widest, k]
  · simp [Plan.level, d]
  · have w : x.widest ≤ x.row.N - x.row.f := by
      unfold Plan.widest; split_ifs <;> omega
    have d : x.line.dealt = true → x.receivers ≤ 6 ∧ x.row.f = 12 := fun d => by
      refine ⟨?_, (hv.fine.2.2.2.1 d).2⟩
      rcases hv with h | h | h
      · rw [h.2.2.1]; omega
      · rw [h.2.2.2.1]; omega
      · exact h.2.2.2.1
    unfold Plan.level
    split_ifs with q
    · have := d q; omega
    · omega

end Refine.PingoHelped
