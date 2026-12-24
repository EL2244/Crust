-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamTotals`.
import MoulinHelped.Adaptive.Static.Proof.Check.Alike
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamShift
import MoulinHelped.Adaptive.Static.Proof.Soundness.StayFix
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {W W' : World G} {d : Transcript G} {v : ℕ} {δ : Kp}

theorem Stop.through_add (s : Finset (Party G)) (f g : Party G → Vals) (e : ℕ) :
    MoulinMajority.through G.point s (f + g) e = MoulinMajority.through G.point s f e + MoulinMajority.through G.point s g e := by
  simp only [MoulinMajority.through, Pi.add_apply, smul_add, sum_add_distrib]
def Stop.Spiked (ρ : Task G → Plan) (W W' : World G) (d : Transcript G) (v : ℕ) (δ : Kp) : Prop :=
  (∀ j ∈ d.task.dealtTo false, j ∉ G.corrupt → W'.points ρ d false j = W.points ρ d false j +
    vanishing (d.task.land false) j • cut ((ρ d.task).count d.task false) (Stop.spike (ρ d.task) v (δ, 0))) ∧
  ∀ j ∈ d.task.parties \ G.corrupt, W'.points ρ d true j = W.points ρ d true j
theorem Stop.mem_seats_of_core {t : Task G} {b : Bool} {j : Party G} (hj : j ∈ t.core b) : j ∈ t.dealtTo b ∧ j ∉ G.corrupt := by
  simp only [Task.core, List.mem_toFinset] at hj
  have h := List.mem_of_mem_take hj
  rw [List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩
theorem Stop.cut_spike {P : Plan} {t : Task G} (hv : v < 3) (hc : P.signs + P.masks + 24 ≤ (P.count t false).1) (n : ℕ) :
    (cut (P.count t false) (Stop.spike P v (δ, 0)) n).1 = (Stop.spike P v (δ, 0) n).1 := by
  simp only [cut]
  split_ifs with h
  · rfl
  · exact (Stop.spike_off P hv δ (.inr (by omega))).symm
theorem Stop.core_sub_land {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) : t.core false ⊆ G.members (t.land false) := by
  intro j hj
  have h := (Finset.mem_sdiff.1 (Stop.mem_old_of_core hn hj)).1
  have hl : t.land false = t.committee := by cases t <;> rfl
  rw [hl]
  exact ht.1 h
theorem Stop.dealtP_spiked (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅) (hv : v < 3)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false))
    (hc : (ρ d.task).signs + (ρ d.task).masks + 24 ≤ ((ρ d.task).count d.task false).1) (h : Stop.Spiked ρ W W' d v δ) :
    W'.dealtP ρ d = Stop.spiked (ρ d.task) v δ (W.dealtP ρ d) := by
  funext b n
  cases b
  · have e : W'.dealt ρ d false = W.dealt ρ d false + cut ((ρ d.task).count d.task false) (Stop.spike (ρ d.task) v (δ, 0)) := by
      simp only [World.dealt]
      calc MoulinMajority.through G.point (d.task.core false) (W'.points ρ d false) 0
          = MoulinMajority.through G.point (d.task.core false) (W.points ρ d false +
              fun j => vanishing (d.task.land false) j • cut ((ρ d.task).count d.task false) (Stop.spike (ρ d.task) v (δ, 0))) 0 :=
            Finset.sum_congr rfl fun j hj => by rw [h.1 j (Stop.mem_seats_of_core hj).1 (Stop.mem_seats_of_core hj).2]; rfl
        _ = _ := by rw [Stop.through_add, Stop.through_Z_zero hG (Stop.core_sub_land ht hn) hcard]
    simp only [World.dealtP, Stop.spiked, e, Pi.add_apply, Prod.fst_add, Bool.false_eq_true, if_false,
      Stop.cut_spike hv hc]
  · have e : W'.dealt ρ d true = W.dealt ρ d true := by
      simp only [World.dealt]
      exact Finset.sum_congr rfl fun j hj => by rw [h.2 j (Stop.mem_old_of_core hn hj)]
    simp only [World.dealtP, Stop.spiked, e, if_true, add_zero]
theorem Stop.coinP_spiked (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅) (hv : v < 3)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false))
    (hc : (ρ d.task).signs + (ρ d.task).masks + 24 ≤ ((ρ d.task).count d.task false).1) (h : Stop.Spiked ρ W W' d v δ) :
    W'.coinP ρ d v = W.coinP ρ d v + δ := by
  simp only [World.coinP, Stop.dealtP_spiked hG ht hn hv hcard hc h, Stop.coin_spiked _ hv]

theorem Stop.err_spiked (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false)) (h : Stop.Spiked ρ W W' d v δ) {b : Bool} {j : Party G}
    (hj : j ∈ d.task.dealtTo b) (hC : j ∉ G.corrupt) : W'.err ρ d b j = W.err ρ d b j := by
  have hjo : j ∈ d.task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨Stop.mem_old_of_seats hn hj, hC⟩
  cases b
  · have e : MoulinMajority.through G.point (d.task.core false) (W'.points ρ d false) (G.point j) =
        MoulinMajority.through G.point (d.task.core false) (W.points ρ d false) (G.point j) +
          vanishing (d.task.land false) j • cut ((ρ d.task).count d.task false) (Stop.spike (ρ d.task) v (δ, 0)) := by
      calc MoulinMajority.through G.point (d.task.core false) (W'.points ρ d false) (G.point j)
          = MoulinMajority.through G.point (d.task.core false) (W.points ρ d false +
              fun j => vanishing (d.task.land false) j • cut ((ρ d.task).count d.task false) (Stop.spike (ρ d.task) v (δ, 0))) (G.point j) :=
            Finset.sum_congr rfl fun i hi => by rw [h.1 i (Stop.mem_seats_of_core hi).1 (Stop.mem_seats_of_core hi).2]; rfl
        _ = _ := by rw [Stop.through_add, Stop.through_Z_at hG (Stop.core_sub_land ht hn) hcard]
    show W'.points ρ d false j - MoulinMajority.through G.point (d.task.core false) (W'.points ρ d false) (G.point j) =
      W.points ρ d false j - MoulinMajority.through G.point (d.task.core false) (W.points ρ d false) (G.point j)
    rw [e, h.1 j hj hC]
    abel
  · show W'.points ρ d true j - MoulinMajority.through G.point (d.task.core true) (W'.points ρ d true) (G.point j) =
      W.points ρ d true j - MoulinMajority.through G.point (d.task.core true) (W.points ρ d true) (G.point j)
    have e : MoulinMajority.through G.point (d.task.core true) (W'.points ρ d true) (G.point j) =
        MoulinMajority.through G.point (d.task.core true) (W.points ρ d true) (G.point j) :=
      Finset.sum_congr rfl fun i hi => by rw [h.2 i (Stop.mem_old_of_core hn hi)]
    rw [e, h.2 j hjo]
theorem Stop.fitP_spiked (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false)) (h : Stop.Spiked ρ W W' d v δ) :
    W'.FitP ρ d ↔ W.FitP ρ d := by
  simp only [World.FitP]
  exact forall_congr' fun b => forall₂_congr fun j hj => forall_congr' fun hc => by
    rw [Stop.err_spiked hG ht hn hcard h hj hc]
theorem Stop.rootsP_spiked (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false)) (h : Stop.Spiked ρ W W' d v δ) :
    W'.rootsP ρ d = W.rootsP ρ d := by
  ext r
  simp only [World.rootsP, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun b => forall₂_congr fun j hj => forall_congr' fun hc => by
    rw [Stop.err_spiked hG ht hn hcard h hj hc]

theorem Stop.badP_spiked (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅) (hv : v < 3)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false))
    (hc : (ρ d.task).signs + (ρ d.task).masks + 24 ≤ ((ρ d.task).count d.task false).1) (h : Stop.Spiked ρ W W' d v δ)
    (hS : (ρ d.task).Sized) {l : List OpenedRelation} (hl : (ρ d.task).Reads l) (γ : List (Broadcast G)) {v' : ℕ} (hv' : v' < 3) :
    W'.badP ρ d l γ v' = W.badP ρ d l γ v' := by
  have ha : (ρ d.task).Alike (W.dealtP ρ d) (W'.dealtP ρ d) := by
    rw [Stop.dealtP_spiked hG ht hn hv hcard hc h]
    exact Stop.alike_spiked _ hv δ _
  obtain rfl | rfl | rfl : v' = 0 ∨ v' = 1 ∨ v' = 2 := by omega
  · exact if_congr (Stop.fitP_spiked hG ht hn hcard h) (Plan.Alike.bad hl 0 0 0 0 ha hS).1
      (Stop.rootsP_spiked hG ht hn hcard h)
  · exact (Plan.Alike.bad hl (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1) 0 0 ha hS).2.1
  · exact (Plan.Alike.bad hl (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1) (Stop.coinSeen d.task γ 2).1
      (Stop.sumsSeen γ 3) ha hS).2.2
end MoulinHelped.Adaptive
