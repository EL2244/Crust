import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.Find2Calm
import MoulinHelped.Witness.Runs.HandNfK
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness

def duoH : Setup := ⟨6, 64, 1, 1, 1, 32, {0}, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
def sC (i : ℕ) (h : i < 6 := by decide) : Party duoH := ⟨i, h⟩
def oldC : Finset (Party duoH) := {sC 0, sC 1}
abbrev thC (key : KeyInfo) : Task duoH := .reshare oldC key 1
def honC : Finset (Party duoH) := {sC 1, sC 3, sC 4, sC 5}

theorem duoH_ok : duoH.Ok := by
  refine ⟨fun j => ⟨by simp [duoH], by simp only [duoH]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    have ha' : a.val / 3 = ρ := (mem_filter.1 ha).2
    have hb' : b.val / 3 = ρ := (mem_filter.1 hb).2
    have : a.val < b.val := hab
    show a.val % 3 + 1 < b.val % 3 + 1
    omega
  · exact (card_le_card inter_subset_right).trans (by simp [duoH])
  · by_cases h : duoH.members ρ = ∅
    · exact .inl h
    · right
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 h
      have hj' : j.val / 3 = ρ := (mem_filter.1 hj).2
      have hlt : 3 * ρ + 2 < 6 := by have := j.2; simp only [duoH] at this; omega
      let x (i : ℕ) (hi : i < 3) : Party duoH := ⟨3 * ρ + i, by simp only [duoH]; omega⟩
      have hsub : ({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) ⊆ duoH.members ρ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        apply mem_filter.2; refine ⟨mem_univ _, ?_⟩
        show y.val / 3 = ρ
        rcases hy with rfl | rfl | rfl <;> simp only [x] <;> omega
      have hc : #({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [x, Fin.ext_iff]
      refine ⟨by simp [duoH], ?_, rfl⟩
      show 3 ≤ #(duoH.members ρ)
      exact hc.symm.le.trans (card_le_card hsub)

theorem duoH_inj (ρ : ℕ) : Set.InjOn duoH.point (duoH.members ρ : Set (Party duoH)) := by
  intro a ha b hb h
  have ha' : a.val / 3 = ρ := by
    have := Finset.mem_coe.1 ha; simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have hb' : b.val / 3 = ρ := by
    have := Finset.mem_coe.1 hb; simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have h' : a.val % 3 = b.val % 3 := by simpa [duoH] using h
  apply Fin.ext; omega

theorem duoH_le (ρ : ℕ) : ∀ a ∈ duoH.members ρ, duoH.point a ≤ 128 := by
  intro a _; simp only [duoH]; have := Nat.mod_lt a.val (show 3 > 0 by norm_num); omega

theorem handOwn_zeroC {G : Setup} (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ)
    (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (P : List (SessionId G × (Party G → OutputShares))) (κ : Party G → PrepResult G)
    (hκ : ∀ j, κ j = handKept (.reshare Sh key ρ))
    (hv : ((passedAfter P (rid₀ (.reshare Sh key ρ) (fun _ _ => 0) δ r)).lookup (rid₀ (.reshare Sh key ρ) (fun _ _ => 0) δ r)).getD 0 = 0)
    (s : State G) (j : Party G) (x : Output) :
    handOwn (fun _ _ => 0) δ r Sh key ρ P 2 κ s j x =
      if j ∈ Sh ∧ x = .key then (s.share (.reshare Sh key ρ) j).getD 0 else 0 := by
  have ho : ownT (fun _ _ => 0) (runAt (.reshare Sh key ρ) (fun _ _ => 0) δ r (2 + 1) j) = own' (.reshare Sh key ρ) (fun _ _ => 0) δ j :=
    own_ge_twoC (.reshare Sh key ρ) (fun _ _ => 0) δ r (fun _ _ _ => ⟨rfl, rfl⟩) (by norm_num) j
  have hk := own'_keys_zero (.reshare Sh key ρ) δ j
  have hh := own'_handed_zero (.reshare Sh key ρ) δ j
  have hp : ∀ b, (Task.reshare Sh key ρ : Task G).plan.points (.reshare Sh key ρ) j (own' (.reshare Sh key ρ) (fun _ _ => 0) δ j) b = 0 :=
    points_zeroK _ _ j _ hk hh
  have hc : (own' (Task.reshare Sh key ρ) (fun _ _ => 0) δ j).curve (.reshare Sh key ρ) j true 0 = 0 := curve_zeroK _ j _ hk true 0
  simp only [handOwn, handKeep, entryAt, hκ, ho, hv, hk, padOver_zeroK, handKept, hp, hc, outputs_zero]
  by_cases hj : j ∈ Sh
  · cases x <;> simp [hj, cut_zero']
  · cases x <;> simp [hj, cut_zero', skip_zero']
end MoulinHelped.Fast.Witness
