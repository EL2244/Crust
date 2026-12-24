import MoulinHelped.Witness.ResharingOnBytes.All
import MoulinHelped.Witness.ResharingOnBytes.BMachArc
import MoulinHelped.Witness.Runs.MoreHandAll
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresScript
import MoulinHelped.Witness.Runs.Find2Calm
import MoulinHelped.Witness.Runs.RestQuadTable
/-! # The move beside a corrupt member: Trio -/
namespace MoulinHelped.Moved.ByteMove
end MoulinHelped.Moved.ByteMove
namespace MoulinHelped.Moved.ByteMove.Hand
end MoulinHelped.Moved.ByteMove.Hand
namespace MoulinHelped.Moved.ByteMove.Hand.Mach
end MoulinHelped.Moved.ByteMove.Hand.Mach
namespace MoulinHelped.Moved.ByteMove.Hand.Script
end MoulinHelped.Moved.ByteMove.Hand.Script
namespace MoulinHelped.Moved.ByteMove.Hand.Walk
end MoulinHelped.Moved.ByteMove.Hand.Walk
namespace MoulinHelped.Moved.Witness
end MoulinHelped.Moved.Witness
namespace MoulinHelped.Moved.Witness.More
end MoulinHelped.Moved.Witness.More
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.Witness
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
/-- Committees of three, where machine 5 is corrupt. -/
def trio (m : ℕ) : Setup := ⟨3 * m, 64, 1, 1, 1, 32, univ.filter (·.val = 5), fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem trio_ok (m : ℕ) : (trio m).Ok := by
  refine ⟨fun j => ⟨by simp [trio], by simp only [trio]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    have ha' : a.val / 3 = ρ := (mem_filter.1 ha).2
    have hb' : b.val / 3 = ρ := (mem_filter.1 hb).2
    have : a.val < b.val := hab
    show a.val % 3 + 1 < b.val % 3 + 1
    omega
  · have one : #(trio m).corrupt ≤ 1 := card_le_one.2 fun a u b v => by
      have e (x : Fin (3 * m)) (h : x ∈ univ.filter fun j : Fin (3 * m) => j.val = 5) : x.val = 5 := by simpa using h
      exact Fin.ext ((e a u).trans (e b v).symm)
    exact (card_le_card inter_subset_right).trans one
  · by_cases h : (trio m).members ρ = ∅
    · exact .inl h
    · right
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 h
      have hj' : j.val / 3 = ρ := (mem_filter.1 hj).2
      have hlt : 3 * ρ + 2 < 3 * m := by have := j.2; simp only [trio] at this; omega
      let x (i : ℕ) (hi : i < 3) : Party (trio m) := ⟨3 * ρ + i, by simp only [trio]; omega⟩
      have hsub : ({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) ⊆ (trio m).members ρ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        apply mem_filter.2; refine ⟨mem_univ _, ?_⟩
        show y.val / 3 = ρ
        rcases hy with rfl | rfl | rfl <;> simp only [x] <;> omega
      have hc : #({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [x, Fin.ext_iff]
      refine ⟨by simp [trio], ?_, rfl⟩
      show 3 ≤ #((trio m).members ρ)
      exact hc.symm.le.trans (card_le_card hsub)
/-- A key generation whose table is 0 toward corrupt machines. -/
theorem key_beside (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1)
    (r : ℕ → Broadcast G) (hnonce : ∀ j ∈ G.members ρ, (r 0).nonces j = .inl (numbered (Task.keygen ρ : Task G) 0 j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members ρ)) (haud : (r 2).audited = ∅)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ T δ N κ key, (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧ KeyEarlyOn ρ T δ r N (fun _ => κ) ∧ KeyLateOn g ρ T δ r N (fun _ => κ) (fun _ => 0) 9 key := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have hF := planned G hG t ht (by rw [htm]; rfl)
  obtain ⟨T₀, zero₀, -, h₀⟩ := exists_totalsC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then sg0 n else 0
  obtain ⟨T, zero, -, -, d, hT⟩ := exists_seen shifts hG t htm ht hF δ T₀ zero₀ sg0 fun n u => by rw [h₀ n (by omega), if_pos (by omega)]
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := bad_congr d (not_bad_of _ ht _ (fun n u => by rw [h₀ n (by omega), if_pos u]; exact sg0_ne n) fun c u => by rw [h₀ _ (by omega), if_neg (by omega)])
  obtain ⟨N, κ, h1, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r (by rw [haud, htm]; exact ⟨rfl, empty_subset _⟩) hb
    (program_sure_make t ρ htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1))
  have he : KeyEarlyOn ρ T δ r N fun _ => κ := by
    subst htm
    exact ⟨hδ, h1, calm_of_done _ T δ r rfl _ hd (fun n u j v => hmin n u j v) fun _ _ _ _ _ _ hm => entry_earlyC _ T δ r zero hm, hd, hnonce⟩
  obtain ⟨i, hi⟩ := ht.2.1
  have hgo := key_goes_gen hG t ρ htm ht T δ r haud N κ hT i (by subst htm; exact he.done i hi)
    (pad_cancel_all t T δ (dealers_all t htm hD)) g hA t.parties ⟨i, hi⟩ (keepOn ρ T δ r N (fun _ => κ) fun _ => 0)
    (fun j _ => by
      subst htm
      simp only [keepOn, entryAt, show N - 1 + 1 = N by omega, own_ge_twoC (.keygen ρ) T δ r zero h1 j, passed_zero (P := []) (by simp)]
      simp [Task.padSet, Task.receivers, Task.holders]) (D t T δ r N)
  have hnf := hgo.nofail
  obtain ⟨key, hst, hrep, hhome⟩ := stores_gen hgo
  subst htm
  exact ⟨T, δ, N, κ, key, zero, he, KeyLateOn.of (fun _ => Witness.wide_zero g) (fun n hn j _ => hnf n hn j) (fun j _ => hst j) (fun j _ => hrep j) hhome⟩
end MoulinHelped.Moved.Witness
