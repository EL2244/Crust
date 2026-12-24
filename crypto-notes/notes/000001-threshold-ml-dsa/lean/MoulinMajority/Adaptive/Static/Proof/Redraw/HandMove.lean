-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.HandMove`.
import MoulinMajority.Adaptive.Static.Proof.AlgShift
import MoulinMajority.Adaptive.Static.Proof.FlowStage
import MoulinMajority.Adaptive.Static.Proof.Redraw.HandBase
import MoulinMajority.Adaptive.Static.Proof.Redraw.HandTurn
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

def mixFirst (n : ℕ × ℕ) (x : Vals) (u : Fin 2960 → Twin) : Fin 2960 → Twin :=
  fun k => (if k.val < n.1 then (x k).1 else (u k).1, if k.val < n.2 then (x k).2 else (u k).2)
theorem cut_mixFirst {n : ℕ × ℕ} (h1 : n.1 ≤ 2960) (h2 : n.2 ≤ 2960) (x : Vals) (u : Fin 2960 → Twin) :
    cut n (nth (mixFirst n x u)) = cut n x := by
  funext i; simp only [cut, nth_eq, mixFirst]
  ext <;> split_ifs <;> first | rfl | omega
theorem mixFirst_back (n : ℕ × ℕ) (x : Vals) (u : Fin 2960 → Twin) : mixFirst n (cut n (nth u)) (mixFirst n x u) = u := by
  funext k; simp only [mixFirst, cut, nth_fin]
  ext <;> split_ifs <;> rfl
theorem cut_twice (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by rw [cut_cut]; simp
theorem cut_sub' (n : ℕ × ℕ) (x y : Vals) : cut n (x - y) = cut n x - cut n y := (cutL n).map_sub x y
theorem cut_skip_cut (v : Vals) : cut (16, 32) (skip (16, 32) (cut (32, 64) v)) = skip (16, 32) (cut (32, 64) v) := by
  funext i; simp only [cut, skip]; ext <;> split_ifs <;> first | rfl | omega
theorem cut_cat_cut (x y : Vals) : cut (32, 64) (cat (16, 32) x (cut (16, 32) y)) = cat (16, 32) x (cut (16, 32) y) := by
  funext i; simp only [cut, cat]; ext <;> split_ifs <;> first | rfl | omega
theorem cat_neg (n : ℕ × ℕ) (x y : Vals) : cat n (-x) (-y) = -cat n x y := by
  simpa using cat_smul n (-1) x y
theorem cut_points (P : Plan) (t : Task G) (j : Party G) (o : PartyState G) (b : Bool) : cut (P.count t b) (P.points t j o b) = P.points t j o b := by
  unfold Plan.points; split_ifs
  · exact cut_twice _ _
  · exact (cutL _).map_zero
theorem aimed_hand {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) (tot aim : OutputShares) (j : Party G) :
    shiftTo t tot aim j .part = (if t.IsLeader j then aim .keyMask - tot .keyMask else 0) ∧ shiftTo t tot aim j .keyMask = vanishing (t.land true) j • (aim .keyMask - tot .keyMask) ∧
      shiftTo t tot aim j .checkCoin = vanishing t.committee j • (aim .checkCoin - tot .checkCoin) ∧ shiftTo t tot aim j .blind = vanishing t.committee j • (aim .blind - tot .blind) ∧
      shiftTo t tot aim j .pad = vanishing t.committee j • (aim .pad - tot .pad) := by
  obtain ⟨S, k, ρ, rfl⟩ := hand_of_new ht hn
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem land_false (t : Task G) : t.land false = t.committee := by cases t <;> rfl

namespace Scene
variable (X : Scene G) (ω : Draw G) (u : Fin 3 → Fin 2960 → Twin)
def handMove (b : Bool) : Vals := if b then X.handAim ω u .keyMask - X.totals ω .keyMask else
  cat (16, 32) (X.handAim ω u .checkCoin - X.totals ω .checkCoin) (X.handAim ω u .blind - X.totals ω .blind)
def handBack : Fin 3 → Fin 2960 → Twin := ![mixFirst (16, 32) (X.totals ω .checkCoin) (u 0), mixFirst (16, 32) (X.totals ω .blind) (u 1),
  if X.Doomed then u 2 else mixFirst (2960, 1312) (X.totals ω .keyMask) (u 2)]
theorem handMove_doomed (h : X.Doomed) : X.handMove ω u true = 0 := by simp [handMove, handAim, h]
variable {X} (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers ≠ ∅)
include hG hX hn
theorem hand_kept : X.κ = X.P.handKept X.d.task := by
  have h := mem_sdiff.1 (leads_mem hG hX.ok hX.leads).1
  exact (stage_kept ((member_done hX.fits.plain).1 (hX.ends _ (mem_sdiff.2 ⟨mem_union_left _ h.1, h.2⟩)).1)).2 hn
omit hG hX hn in
theorem totals_old {x : Output} (hx : x ≠ .keyMask) :
    X.totals ω x = secretOf X.d.task.parties (G.f X.d.task.committee) (fun j => X.κ.out j (X.holds ω j)) x := if_neg fun h => hx h.1
omit hG in
theorem totals_m : X.totals ω .keyMask = secretOf X.d.task.receivers (G.f (X.d.task.land true)) (fun j => X.κ.out j (X.holds ω j)) .keyMask := by
  rw [← (seats_land hX.ok true).2]; exact if_pos ⟨rfl, hn⟩
theorem cut_totals : cut (16, 32) (X.totals ω .checkCoin) = X.totals ω .checkCoin ∧ cut (16, 32) (X.totals ω .blind) = X.totals ω .blind ∧
    cut (2960, 1312) (X.totals ω .keyMask) = X.totals ω .keyMask ∧ X.totals ω .pad = 0 := by
  obtain ⟨c0, c1⟩ := hand_count X.P hX.ok hn
  rw [totals_old ω (by simp), totals_old ω (by simp), totals_m ω hX hn, totals_old ω (by simp),
    hand_kept hG hX hn]
  refine ⟨cut_total fun j => cut_twice _ _, cut_total fun j => ?_, cut_total fun j => ?_, ?_⟩
  · show cut _ (skip _ _) = skip _ _
    rw [← cut_points, c0, cut_skip_cut]
  · exact c1 ▸ cut_points X.P X.d.task j _ true
  · rw [total_least, through]; exact sum_eq_zero fun j _ => smul_zero _
theorem cut_aim : cut (16, 32) (X.handAim ω u .checkCoin) = X.handAim ω u .checkCoin ∧ cut (16, 32) (X.handAim ω u .blind) = X.handAim ω u .blind ∧
    cut (2960, 1312) (X.handAim ω u .keyMask) = X.handAim ω u .keyMask := by
  refine ⟨cut_twice _ _, cut_twice _ _, ?_⟩
  simp only [handAim]; split_ifs
  exacts [(cut_totals ω hG hX hn).2.2.1, cut_twice _ _]
theorem cut_move : cut (X.P.count X.d.task true) (X.handMove ω u true) = X.handAim ω u .keyMask - X.totals ω .keyMask := by
  rw [(hand_count X.P hX.ok hn).2, handMove, if_pos rfl, cut_sub', (cut_aim ω u hG hX hn).2.2, (cut_totals ω hG hX hn).2.2.1]
variable {ω u} {π T : Table G} (H : X.Handed (X.handMove ω u) π ω.1 T)
include H
theorem out_old {j : Party G} (hj : j ∈ X.d.task.parties \ G.corrupt) :
    X.κ.out j (X.holds (T, ω.2) j) .checkCoin = X.κ.out j (X.holds ω j) .checkCoin + vanishing X.d.task.committee j • (X.handAim ω u .checkCoin - X.totals ω .checkCoin) ∧
    X.κ.out j (X.holds (T, ω.2) j) .blind =
      X.κ.out j (X.holds ω j) .blind + vanishing X.d.task.committee j • (X.handAim ω u .blind - X.totals ω .blind) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  have hh : j ∈ X.d.task.honest := mem_sdiff.2 ⟨mem_union_left _ h1, h2⟩
  have e : X.points (T, ω.2) false j = X.points ω false j + vanishing X.d.task.committee j • cut (32, 64) (X.handMove ω u false) := by
    rw [points_crew _ _ hh, points_crew _ _ hh, ← (hand_count X.P hX.ok hn).1, ← land_false]
    exact H.points j h2 false (List.mem_toFinset.1 ((hand_dealers hX.ok hn).ge h1))
  obtain ⟨a1, a2, -⟩ := cut_aim ω u hG hX hn
  obtain ⟨t1, t2, -⟩ := cut_totals ω hG hX hn
  have b2 : cut (16, 32) (X.handAim ω u .blind - X.totals ω .blind) = X.handAim ω u .blind - X.totals ω .blind := by rw [cut_sub', a2, t2]
  rw [handMove, if_neg (by simp), ← b2, cut_cat_cut, b2] at e
  rw [hand_kept hG hX hn]
  constructor
  · show cut _ (X.points (T, ω.2) false j) = cut _ (X.points ω false j) + _
    rw [e, cut_add', cut_smul', cut_cat, cut_sub', a1, t1]
  · show skip _ (X.points (T, ω.2) false j) = skip _ (X.points ω false j) + _
    rw [e, ← skipL_apply, map_add, map_smul, skipL_apply, skipL_apply, skip_cat]
theorem out_new {j : Party G} (hj : j ∈ X.d.task.receivers \ G.corrupt) : X.κ.out j (X.holds (T, ω.2) j) .keyMask =
    X.κ.out j (X.holds ω j) .keyMask + vanishing (X.d.task.land true) j • (X.handAim ω u .keyMask - X.totals ω .keyMask) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  have hh : j ∈ X.d.task.honest := mem_sdiff.2 ⟨mem_union_right _ h1, h2⟩
  rw [hand_kept hG hX hn, ← cut_move ω u hG hX hn]
  show X.points (T, ω.2) true j = X.points ω true j + _
  rw [points_crew _ _ hh, points_crew _ _ hh]
  exact H.points j h2 true (List.mem_toFinset.1 ((hand_seats hn).ge h1))
theorem totals_turned : X.totals (T, ω.2) .checkCoin = X.handAim ω u .checkCoin ∧ X.totals (T, ω.2) .blind = X.handAim ω u .blind ∧
    X.totals (T, ω.2) .keyMask = X.handAim ω u .keyMask := by
  have hnew : G.f (X.d.task.land true) + 1 ≤ #(X.d.task.receivers \ G.corrupt) := by
    obtain ⟨K, hK, hc⟩ := exists_core_seats hG hX.ok true
    rw [hand_seats hn] at hK
    rw [← (seats_land hX.ok true).2, ← hc]; exact card_le_card hK
  have hon : X.d.task.receivers ⊆ G.members (X.d.task.land true) := (hand_seats hn) ▸ (seats_land hX.ok true).1
  refine ⟨?_, ?_, ?_⟩
  · rw [totals_old _ (by simp), total_move hG hX.ok.1 (old_honest hG hX.ok) fun j hj => (out_old hG hX hn H hj).1,
      ← totals_old _ (by simp), add_sub_cancel]
  · rw [totals_old _ (by simp), total_move hG hX.ok.1 (old_honest hG hX.ok) fun j hj => (out_old hG hX hn H hj).2,
      ← totals_old _ (by simp), add_sub_cancel]
  · rw [totals_m _ hX hn, total_move hG hon hnew fun j hj => out_new hG hX hn H hj, ← totals_m _ hX hn, add_sub_cancel]
theorem aim_back : X.handAim (T, ω.2) (X.handBack ω u) .checkCoin = X.totals ω .checkCoin ∧
    X.handAim (T, ω.2) (X.handBack ω u) .blind = X.totals ω .blind ∧ X.handAim (T, ω.2) (X.handBack ω u) .keyMask = X.totals ω .keyMask := by
  obtain ⟨t1, t2, t3, -⟩ := cut_totals ω hG hX hn
  refine ⟨(cut_mixFirst (by simp) (by simp) _ _).trans t1, (cut_mixFirst (by simp) (by simp) _ _).trans t2, ?_⟩
  by_cases dm : X.Doomed
  · have := (totals_turned hG hX hn H).2.2
    simp only [handAim, if_pos dm] at this ⊢
    exact this
  · simp only [handAim, handBack, if_neg dm]
    exact (cut_mixFirst (by simp) (by simp) _ _).trans t3
theorem move_back : X.handMove (T, ω.2) (X.handBack ω u) = -X.handMove ω u := by
  obtain ⟨a1, a2, a3⟩ := aim_back hG hX hn H
  obtain ⟨t1, t2, t3⟩ := totals_turned hG hX hn H
  funext b
  simp only [handMove, a1, a2, a3, t1, t2, t3, Pi.neg_apply]
  split_ifs
  · exact (neg_sub _ _).symm
  · rw [← cat_neg, neg_sub, neg_sub]
theorem back_back : X.handBack (T, ω.2) (X.handBack ω u) = u := by
  obtain ⟨t1, t2, t3⟩ := totals_turned hG hX hn H
  funext i
  fin_cases i
  · show mixFirst (16, 32) (X.totals (T, ω.2) .checkCoin) _ = u 0
    rw [t1]; exact mixFirst_back (16, 32) _ (u 0)
  · show mixFirst (16, 32) (X.totals (T, ω.2) .blind) _ = u 1
    rw [t2]; exact mixFirst_back (16, 32) _ (u 1)
  · by_cases dm : X.Doomed
    · simp [handBack, dm]
    · simp only [handAim, if_neg dm] at t3
      simp [handBack, dm, t3, mixFirst_back]
end Scene
end MoulinMajority.Adaptive
