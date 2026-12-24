import MoulinMajority.Proof.Packed.FindRunAll
import MoulinMajority.Proof.Packed.ProgSem
import MoulinMajority.Witness.PackedControls.GameCoverLine
import MoulinMajority.Witness.PackedControls.GameCoverSigns
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Moulin.Proof

theorem coin_true {γ : ℕ → Broadcast Gc} {o : Party Gc → PartyState Gc} (T : TrueUpTo tc γ o 17)
    (hun : ¬ Unlucky tc (values tc (pointsOf tc o))) (τ : ℕ) :
    (outs tc γ).shared (.noise τ) 0 (values tc (pointsOf tc o)) =
      guessOf tc.row tc.attempts (ysOf tc γ) (signsOf tc (values tc (pointsOf tc o))) τ := by
  have ht := tcPack
  obtain ⟨-, go, met⟩ := trueRun Gc tc ht γ o 17 (by omega) T hun
  have S : Shaped tc γ := shapes Gc tc ht γ (go 3 (by omega))
  obtain ⟨hR, hM, hG⟩ := (Prog.splits Gc tc ht γ _ S).1 (met (by omega))
  have := (Prog.means Gc tc ht γ _ (sizes Gc tc ht) S (kinds Gc tc ht) kron (go 3 (by omega)) (go 11 (by omega)) hR hM).2.2.2 hG
    (.noise τ) 0
  rw [this]
  rfl

theorem cut_cut (p q q' : ℕ) (hq : q' ≤ q) (v : Vals) : cut (p, q') (cut (p, q) v) = cut (p, q') v := by
  funext i
  simp only [cut]
  ext <;> simp only
  · split_ifs <;> rfl
  · split_ifs <;> first | rfl | omega

theorem held_three {γ : ℕ → Broadcast Gc} {o : Party Gc → PartyState Gc} {N : ℕ} (T : TrueUpTo tc γ o N) (hN : 10 ≤ N) (h : Affine)
    (hh : KeptOnly tc (place tc true 7) h) :
    (through Gc.point three (fun j => ((eval tc j (o j) h, 0) : Twin)) 0).1 = h (values tc (pointsOf tc o)) := by
  have ht := tcPack
  have hX := curves_values ht (pointsOf tc o)
  obtain ⟨hdeg, h0⟩ := kept_along hX hh
  have hfit : ∀ b, ∃ c, ∀ j ∈ holders tc b, j ∉ Gc.corrupt →
      cut (place tc b 11, (count tc b).2 - 16) (pointsOf tc o b j) = curve (degree tc b) c (Gc.point j) := fun b => by
    obtain ⟨c, hc⟩ := trueFit Gc tc ht γ o N (by omega) T b
    obtain ⟨c', e⟩ := (Deg.of_curve _ c).map (cutL (place tc b 11, (count tc b).2 - 16))
    refine ⟨c', fun j hj _ => ?_⟩
    rw [← e (Gc.point j)]
    dsimp only
    rw [cutL_apply, ← hc j hj, show min N 10 + 1 = 11 by omega, cut_cut _ _ _ (by omega)]
  have hkeep : ∀ j ∈ three, eval tc j (o j) h = h (along tc (pointsOf tc o) (Gc.point j)) := fun j hj => by
    have hj3 : j.val < 3 := (mem_filter.1 hj).2
    have hk3 : ∀ i : Party Gc, i.val < 3 → i ∈ tc.signers := fun i hi => by
      show i ∈ (((univ : Finset (Party Gc)).sort (· ≤ ·)).take 3).toFinset
      rw [List.mem_toFinset, Fin.sort_univ]
      exact List.mem_iff_getElem.2 ⟨i.val, by simp [Gc]; omega, by simp⟩
    have hC3 : ∀ i : Party Gc, i.val < 3 → i ∉ Gc.corrupt := fun i hi h => by
      have e := Finset.mem_singleton.1 h
      rw [e] at hi
      exact absurd hi (by decide)
    have hjk : j ∈ holders tc true := Tru.mem_seats.2 (by rw [if_pos rfl]; exact hk3 j hj3)
    refine hh _ _ fun e he _ => ?_
    exact (along_point ht.setup ht hfit hjk (hC3 j hj3) (he.trans_le (place_mono tc true (by omega)))).symm
  have e1 : through Gc.point three (fun j => ((eval tc j (o j) h, 0) : Twin)) 0 =
      through Gc.point three (fun j => ((h (along tc (pointsOf tc o) (Gc.point j)), 0) : Twin)) 0 :=
    sum_congr rfl fun j hj => by dsimp only; rw [hkeep j hj]
  rw [e1, through_deg point_injOn_three (fun a _ => point_le_three a) (by rw [three_card]; decide) hdeg, ← h0]
end MoulinMajority.Packed.Ablation.Game.Cover
