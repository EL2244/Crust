-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.HandMove`.
import MoulinHelped.Adaptive.Static.Proof.AlgShiftBase
import MoulinHelped.Adaptive.Static.Proof.FlowStage
import MoulinHelped.Adaptive.Static.Proof.Redraw.HandBase
import MoulinHelped.Adaptive.Static.Proof.Redraw.HandTurn
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

def mixFirst (n : ℕ × ℕ) (x : Vals) (u : Fin 5976 → Twin) : Fin 5976 → Twin :=
  fun k => (if k.val < n.1 then (x k).1 else (u k).1, if k.val < n.2 then (x k).2 else (u k).2)
theorem cut_mixFirst {n : ℕ × ℕ} (h1 : n.1 ≤ 5976) (h2 : n.2 ≤ 5976) (x : Vals) (u : Fin 5976 → Twin) :
    cut n (nth (mixFirst n x u)) = cut n x := by
  funext i; simp only [cut, nth_eq, mixFirst]
  ext <;> split_ifs <;> first | rfl | omega
theorem mixFirst_back (n : ℕ × ℕ) (x : Vals) (u : Fin 5976 → Twin) : mixFirst n (cut n (nth u)) (mixFirst n x u) = u := by
  funext k; simp only [mixFirst, cut, nth_fin]
  ext <;> split_ifs <;> rfl
theorem cut_twice (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by rw [cut_cut]; simp
theorem cut_sub' (n : ℕ × ℕ) (x y : Vals) : cut n (x - y) = cut n x - cut n y := (cutL n).map_sub x y
theorem cut_points (P : Plan) (t : Task G) (j : Party G) (o : PartyState G) (b : Bool) : cut (P.count t b) (P.points t j o b) = P.points t j o b := by
  unfold Plan.points; split_ifs
  · exact cut_twice _ _
  · exact (cutL _).map_zero
theorem aimed_hand {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) (tot aim : OutputShares) (j : Party G) :
    shiftTo t tot aim j .part = (if t.IsLeader j then aim .keyMask - tot .keyMask else 0) ∧ shiftTo t tot aim j .keyMask = vanishing (t.land true) j • (aim .keyMask - tot .keyMask) ∧
      shiftTo t tot aim j .pad = vanishing t.committee j • (aim .pad - tot .pad) := by
  obtain ⟨S, k, ρ, rfl⟩ := hand_of_new ht hn
  exact ⟨rfl, rfl, rfl⟩

namespace Scene
variable (X : Scene G) (ω : Draw G) (u : Fin 5976 → Twin)
def handMove : Vals := X.handAim ω u .keyMask - X.totals ω .keyMask
def handBack : Fin 5976 → Twin := if X.Doomed then u else mixFirst (5976, 2736) (X.totals ω .keyMask) u
theorem handMove_doomed (h : X.Doomed) : X.handMove ω u = 0 := by simp [handMove, handAim, h]
variable {X} (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers ≠ ∅)
include hG hX hn
theorem hand_kept : X.κ = X.P.handKept X.d.task := by
  have h := mem_sdiff.1 (leads_mem hG hX.ok hX.leads).1
  exact (stage_kept ((member_done hX.fits.plain).1 (hX.ends _ (mem_sdiff.2 ⟨mem_union_left _ h.1, h.2⟩)).1)).2 hn
omit hG hX hn in
theorem totals_old {x : Output} (hx : x ≠ .keyMask) :
    X.totals ω x = secretOf X.d.task.holders (G.f X.d.task.committee) (fun j => X.κ.out j (X.holds ω j)) x := if_neg fun h => hx h.1
omit hG in
theorem totals_m : X.totals ω .keyMask = secretOf X.d.task.receivers (G.f (X.d.task.land true)) (fun j => X.κ.out j (X.holds ω j)) .keyMask := by
  rw [← (seats_land hX.ok true).2]; exact if_pos ⟨rfl, hn⟩
theorem cut_totals : cut (5976, 2736) (X.totals ω .keyMask) = X.totals ω .keyMask ∧ X.totals ω .pad = 0 := by
  obtain ⟨c0, c1⟩ := hand_count X.P hX.ok hn
  rw [totals_m ω hX hn, totals_old ω (by simp), hand_kept hG hX hn]
  refine ⟨cut_total fun j => ?_, ?_⟩
  · exact c1 ▸ cut_points X.P X.d.task j _ true
  · rw [total_least, through]; exact sum_eq_zero fun j _ => smul_zero _
theorem cut_aim : cut (5976, 2736) (X.handAim ω u .keyMask) = X.handAim ω u .keyMask := by
  simp only [handAim]; split_ifs
  exacts [(cut_totals ω hG hX hn).1, cut_twice _ _]
theorem cut_move : cut (X.P.count X.d.task true) (X.handMove ω u) = X.handAim ω u .keyMask - X.totals ω .keyMask := by
  rw [(hand_count X.P hX.ok hn).2, handMove, cut_sub', cut_aim ω u hG hX hn, (cut_totals ω hG hX hn).1]
variable {ω u} {π T : Table G} (H : X.Handed (X.handMove ω u) π ω.1 T)
include H
theorem out_new {j : Party G} (hj : j ∈ X.d.task.receivers \ G.corrupt) : X.κ.out j (X.holds (T, ω.2) j) .keyMask =
    X.κ.out j (X.holds ω j) .keyMask + vanishing (X.d.task.land true) j • (X.handAim ω u .keyMask - X.totals ω .keyMask) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  have hh : j ∈ X.d.task.honest := mem_sdiff.2 ⟨mem_union_right _ h1, h2⟩
  rw [hand_kept hG hX hn, ← cut_move ω u hG hX hn]
  show X.points (T, ω.2) true j = X.points ω true j + _
  rw [points_crew _ _ hh, points_crew _ _ hh]
  exact H.points j h2 (List.mem_toFinset.1 ((hand_seats hn).ge h1))
theorem totals_turned : X.totals (T, ω.2) .keyMask = X.handAim ω u .keyMask := by
  have hnew : G.f (X.d.task.land true) + 1 ≤ #(X.d.task.receivers \ G.corrupt) := by
    obtain ⟨K, hK, hc⟩ := exists_core_seats hG hX.ok true (.inl rfl)
    rw [hand_seats hn] at hK
    rw [← (seats_land hX.ok true).2, ← hc]; exact card_le_card hK
  have hon : X.d.task.receivers ⊆ G.members (X.d.task.land true) := (hand_seats hn) ▸ (seats_land hX.ok true).1
  rw [totals_m _ hX hn, total_move hG hon hnew fun j hj => out_new hG hX hn H hj, ← totals_m _ hX hn, add_sub_cancel]
theorem aim_back : X.handAim (T, ω.2) (X.handBack ω u) .keyMask = X.totals ω .keyMask := by
  by_cases dm : X.Doomed
  · have := totals_turned hG hX hn H
    simp only [handAim, if_pos dm] at this ⊢
    exact this
  · simp only [handAim, handBack, if_neg dm]
    exact (cut_mixFirst (by simp) (by simp) _ _).trans (cut_totals ω hG hX hn).1
theorem move_back : X.handMove (T, ω.2) (X.handBack ω u) = -X.handMove ω u := by
  rw [handMove, handMove, aim_back hG hX hn H, totals_turned hG hX hn H, neg_sub]
theorem back_back : X.handBack (T, ω.2) (X.handBack ω u) = u := by
  have t3 := totals_turned hG hX hn H
  by_cases dm : X.Doomed
  · simp [handBack, dm]
  · simp only [handAim, if_neg dm] at t3
    simp [handBack, dm, t3, mixFirst_back]
end Scene
end MoulinHelped.Adaptive
