import MoulinHelped.Proof.Packed.FindRunMet
import MoulinHelped.Witness.PackedControls.GameCoverCopy
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Ablation.Walk (saidC)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N : ℕ}

theorem saidC_ne (hu : ∀ j, j ∈ t.parties) {n : ℕ} (h : n ≠ 3) : saidC t bareCopy γ o n = said t γ o n := funext fun j => by
  simp only [saidC, if_pos (hu j)]
  show (bareSent t γ j n).body (o j) = (sentAt t γ j n).body (o j)
  rw [bareSent_ne t j γ h]

theorem shown3 {i : Party G} (hi : i ∈ t.parties) {j : ℕ} (hj : j < Packed.roots t) :
    (saidC t bareCopy γ o 3 i).covered j = (onPoints (eval t i (o i)) ([(plainValue t j, plainValue t j)], 0), 0) := by
  simp only [saidC, if_pos hi]
  show ((bareSent t γ i 3).body (o i)).covered j = _
  rw [bareSent_three]
  show showingC t i false {} 3 (showsAt t {} 3) (o i) j = _
  unfold showingC
  rw [showsAt_three]
  simp [ofP, List.getElem?_map, List.getElem?_range hj]

theorem square_plain (j : ℕ) (hj : j < Packed.roots t) : Plain t (place t false 3) (plainValue t j) := by
  have := squares_plain t ⟨[(plainValue t j, plainValue t j)], 0, 0⟩ (by rw [showsAt_three]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  exact (this.2 _ (List.mem_singleton_self _)).1

theorem bareRead_three (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) (S : Shaped t γ) {j s : ℕ} (hj : j < Packed.roots t)
    (hs : s < t.slots) : bareRead t (saidC t bareCopy γ o 3) j s = Tru.readAt t γ o 3 j s := by
  have hx : (showsAt t (γ 3) 3)[j]? = some ⟨[(plainValue t j, plainValue t j)], 0, 0⟩ := by
    rw [showsAt_three]; simp [List.getElem?_range hj]
  have hp := square_plain (t := t) j hj
  have hc : (∀ p ∈ ([(plainValue t j, plainValue t j)] : List (Affine × Affine)), Plain t (place t false 3) p.1 ∧ Plain t (place t false 3) p.2) ∧
      Plain t (place t false 3) (0 : Affine) := ⟨fun p hq => by rw [List.mem_singleton.1 hq]; exact ⟨hp, hp⟩, fun _ _ _ => rfl⟩
  rw [Tru.read_show ht T hN S (by simp) (.inr rfl) (by omega) hs hx]
  have hcov : width t * (mixing t + tied t) ≤ coverOf t (γ 3) 3 j := by
    unfold coverOf ahead; simp
  rw [Tru.tie_zero ht _ s hcov, sub_zero]
  have ha3 := congrArg Prod.fst ((claim_along (c := ([(plainValue t j, plainValue t j)], (0 : Affine))) ht.setup ht (curves_values ht (pointsOf t o)) hc).2 s hs)
  simp only [through, smul_eq_mul, Prod.fst_sum, Prod.fst_mul] at ha3
  unfold bareRead
  rw [Tru.through_fst]
  have e : ∀ i ∈ t.parties, (MoulinMajority.weight G.point t.parties i (slotAt s)).1 * ((saidC t bareCopy γ o 3 i).covered j).1 =
      (MoulinMajority.weight G.point t.parties i (slotAt s)).1 * onPoints (read (along t (pointsOf t o) (G.point i))) ([(plainValue t j, plainValue t j)], 0) :=
    fun i hi => by rw [shown3 hi hj, ← Tru.claim_seat (x := ([(plainValue t j, plainValue t j)], (0 : Affine))) ht T hN (by omega) hi hc]
  rw [sum_congr rfl e]
  exact ha3
end MoulinHelped.Packed.Ablation.Game.Cover
