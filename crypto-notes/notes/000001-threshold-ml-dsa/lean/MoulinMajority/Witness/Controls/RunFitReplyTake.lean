import MoulinMajority.Witness.Controls.RunFitInv
import MoulinMajority.Witness.Controls.RunFitReplyAlike
import MoulinMajority.Witness.Controls.RunFitReplyEntry
import MoulinMajority.Witness.Controls.RunFitSteps
import MoulinMajority.Witness.Controls.RunFitTake
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem stage_self (n : ℕ) (c : Fin 4) : stage n c.val (seatOf c) = n := by
  simp [stage, seatOf]

theorem run_of_mem {T : Table G3} {n c : ℕ} {w : World G3} (h : Inv4 T n c w) {b : PrepRun G3} (hb : b ∈ w.runs) :
    ∃ j : Party G3, w.runs[j.val]? = some b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have h4 : i < 4 := by rw [← h.len]; exact hi
  exact ⟨⟨i, by simp [G3]; exact h4⟩, by simp [hi]⟩

theorem named_none {T : Table G3} {n c : ℕ} {w : World G3} (h : Inv4 T n c w) {b : PrepRun G3} (hb : b ∈ w.runs) :
    b.own.1.named = fun _ => none := by
  obtain ⟨j, hj⟩ := run_of_mem h hb
  obtain ⟨a, ha, -, -, hown, -⟩ := h.runs j
  rw [hj] at ha; cases ha
  rw [hown]; rfl

theorem take_c (T : Table G3) {n : ℕ} (c : Fin 4) {w : World G3} (h : Inv4 T n c.val w) {a : PrepRun G3}
    (ha : w.runs[c.val]? = some a) {s : Outgoing G3 (PartyState G3)} {k} (hflow : walkFlows T n (seatOf c) = .send s k)
    (hw : a.wait = some k) (hl : a.log.head? = some (s, s.body (ownAt T n (seatOf c)))) (hs : a.party = seatOf c)
    (hdg : a.transcript = ⟨t3, pastOf T n⟩) :
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) (common3 (decide (n = 0)) (bodies T n))
      (priv3 (seatOf c) (bodies T n)) =
      some (.inr (k (common3 (decide (n = 0)) (bodies T n)) (common3 (decide (n = 0)) (bodies T n)).list)) := by
  have hmem : a ∈ w.runs := List.mem_of_getElem? ha
  refine take_go a w.tags _ _ _ hw hl (echo_same' T hflow hflow).2 rfl ?_ ?_ ?_
  · intro j hj
    rcases hj.2 with hn | ⟨b, hb, hnb⟩
    · exact hn (by rw [named_none h hmem])
    · exact hnb (by rw [named_none h (List.mem_of_find?_eq_some hb)])
  · intro _
    show (bodies T n a.party).entry a.party = _
    rw [hs, bodies, hflow]; rfl
  · intro j hj
    have hal := alike_walk T n (seatOf c) j
    rw [hflow] at hal
    rcases hfj : walkFlows T n j with _ | _ | ⟨sj, kj⟩ | ⟨x, _⟩
    · rw [hfj] at hal; simp [Alike] at hal
    · rw [hfj] at hal; simp [Alike] at hal
    swap
    · exact x.elim
    rw [hfj] at hal
    have hech : s.echo = sj.echo := hal.1
    have hjm : j ∈ sj.echo := hech ▸ (Finset.mem_erase.1 hj).2
    have hst : n ≤ stage n c.val j := by unfold stage; split_ifs <;> omega
    refine ⟨_, h.tags j n hst sj kj hfj hjm, rfl, hdg.symm, ?_⟩
    show (sj.body (ownAt T n j)).entry a.party = (bodies T n j).entry j
    rw [bodies, hfj, entry_flat T hfj (ownAt T n j) a.party j]; rfl
end MoulinMajority.Ablation.Game.Fit
